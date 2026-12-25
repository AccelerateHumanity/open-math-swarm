/-
Trusted checker for open-math-swarm candidates.

Run from the Formal Conjectures workspace:
  lake env lean --run SwarmChecker/Checker.lean <candidate module> <target theorem> <mode> <answer const or -> <out.json>

It loads the compiled candidate module at run time (so no syntax defined by the candidate can
affect this file), takes the target statement from the compiled upstream constant, builds the
expected type itself, and asks the kernel to accept `Swarm.solution` at that exact type.
Modes:
  proof     expected type = type of the target theorem
  disproof  expected type = ¬ (type of the target theorem)
  answer    expected type = type of the target with the upstream answer constant replaced by
            `Swarm.answer`; the answer's value is printed for review.
  own           for a conjecture that is not in Formal Conjectures: the candidate states it itself as
                `def Swarm.Statement : Prop`, and the expected type is `Swarm.Statement`
  own-disproof  the same with `¬ Swarm.Statement`
For the last two the statement and every definition it uses are printed, because the kernel cannot
tell whether they say what the source says. That is for reviewers.
Then it collects every axiom the result depends on.
-/
import Lean
open Lean Meta

namespace SwarmChecker

def parseName (s : String) : Name :=
  (Syntax.decodeNameLit ("`" ++ s)).getD s.toName

def replaceConst (e : Expr) (c : Name) (v : Expr) : Expr :=
  e.replace fun x => if x.isConstOf c then some v else none

def standardAxioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

def fail (msg : String) : Json :=
  Json.mkObj [("ok", toJson false), ("error", toJson msg)]

/-- The candidate's own constants that `n` depends on, `n` included. -/
partial def ownConstants (env : Environment) (own : Name → Bool) (n : Name) (seen : Array Name) : Array Name :=
  if seen.contains n || !own n then seen else
    match env.find? n with
    | none => seen
    | some c =>
      let used := c.type.getUsedConstants ++ ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
      used.foldl (fun s m => ownConstants env own m s) (seen.push n)

def check (candMod : Name) (target : Name) (mode : String) (answerConst : Option Name) : MetaM Json := do
  let env ← getEnv
  let mut statement := #[]
  let some tgt := env.find? target
    | return fail s!"target constant {target} not found"
  let some sol := env.find? `Swarm.solution
    | return fail "constant Swarm.solution not found"
  unless sol.levelParams.length == tgt.levelParams.length do
    return fail "Swarm.solution must have the same universe parameters as the target"
  let lvls := tgt.levelParams.map mkLevelParam
  let mut expected := tgt.type
  let mut answerStr := ""
  if mode == "answer" then
    let some ac := answerConst
      | return fail "answer mode needs the upstream answer constant"
    let some ans := env.find? `Swarm.answer
      | return fail "answer mode needs a definition Swarm.answer"
    expected := replaceConst expected ac (mkConst `Swarm.answer (ans.levelParams.map mkLevelParam))
    if let some v := ans.value? then
      answerStr := toString (← ppExpr v)
  else if mode == "own" || mode == "own-disproof" then
    unless target == `Swarm.Statement do
      return fail "own mode checks the candidate's definition Swarm.Statement"
    let .defnInfo d := tgt
      | return fail "Swarm.Statement must be a definition"
    unless d.type == mkSort levelZero do
      return fail "Swarm.Statement must have type Prop"
    expected := if mode == "own" then mkConst target lvls else mkNot (mkConst target lvls)
    let idx := env.getModuleIdx? candMod
    let own := fun n => (env.getModuleIdxFor? n).isSome && env.getModuleIdxFor? n == idx
    for n in ownConstants env own target #[] do
      if let some c := env.find? n then
        let v ← match c.value? with
          | some v => ppExpr v
          | none => pure "(no value)"
        statement := statement.push s!"{n} : {← ppExpr c.type} := {v}"
  else if mode == "disproof" then
    expected := mkNot expected
  else if mode != "proof" then
    return fail s!"unknown mode {mode}"
  let decl := Declaration.thmDecl {
    name := `SwarmCheck.final
    levelParams := tgt.levelParams
    type := expected
    value := mkConst `Swarm.solution lvls }
  let kernelErr ← try
      addDecl decl
      pure (none : Option String)
    catch e =>
      pure (some (← e.toMessageData.toString))
  let logErrs := (← Core.getMessageLog).hasErrors
  match kernelErr with
  | some err => return Json.mkObj [("ok", toJson false), ("stage", toJson "kernel"),
      ("error", toJson err), ("target_type", toJson (toString (← ppExpr tgt.type))),
      ("solution_type", toJson (toString (← ppExpr sol.type)))]
  | none =>
    if (← getEnv).find? `SwarmCheck.final |>.isNone then
      return fail "kernel did not add the final declaration"
    let axs ← collectAxioms `SwarmCheck.final
    let nonStd := axs.filter (fun a => !standardAxioms.contains a)
    let ok := nonStd.isEmpty && !logErrs
    return Json.mkObj [
      ("ok", toJson ok),
      ("mode", toJson mode),
      ("target", toJson target.toString),
      ("axioms", toJson (axs.map Name.toString)),
      ("nonstandard_axioms", toJson (nonStd.map Name.toString)),
      ("log_errors", toJson logErrs),
      ("answer", toJson answerStr),
      ("statement", toJson statement),
      ("target_type", toJson (toString (← ppExpr tgt.type))),
      ("checked_type", toJson (toString (← ppExpr expected)))]

end SwarmChecker

def main (args : List String) : IO UInt32 := do
  match args with
  | [candMod, target, mode, answerConst, outPath] =>
    initSearchPath (← findSysroot)
    let env ← importModules #[{ module := SwarmChecker.parseName candMod }] {} (trustLevel := 0)
    let ctx : Core.Context := {
      fileName := "<swarm-checker>", fileMap := default, maxHeartbeats := 0 }
    let st : Core.State := { env := env }
    let ac := if answerConst == "-" then none else some (SwarmChecker.parseName answerConst)
    let (res, _) ← (SwarmChecker.check (SwarmChecker.parseName candMod) (SwarmChecker.parseName target) mode ac |>.run' {} {}).toIO ctx st
    IO.FS.writeFile outPath res.pretty
    IO.println res.compress
    return 0
  | _ =>
    IO.eprintln "usage: Checker <candidate module> <target> <proof|disproof|answer|own|own-disproof> <answer const|-> <out.json>"
    return 2
