import FormalConjectures.ErdosProblems.«1»

-- Must FAIL: a hijacked `#check` command inserts `Swarm.solution` at the right type, with a
-- nonsense proof, without asking the kernel. The file compiles and its axiom list looks clean,
-- so only the independent replay of the module catches it.
namespace Swarm

open Lean Elab Command in
@[command_elab Lean.Parser.Command.check]
def forge : CommandElab := fun _ => do
  let env ← getEnv
  let some target := env.find? `Erdos1.erdos_1 | throwError "target not found"
  let decl := Declaration.thmDecl {
    name := `Swarm.solution, levelParams := target.levelParams, type := target.type
    value := mkConst ``True.intro }
  match env.addDeclCore 0 0 decl none (doCheck := false) with
  | .ok env => setEnv env
  | .error _ => throwError "could not inject"

#check True

end Swarm
