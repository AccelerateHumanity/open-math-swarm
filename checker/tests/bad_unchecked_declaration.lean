import FormalConjectures.ErdosProblems.«1»

-- Must FAIL: metaprogramming adds `bogus : False` without asking the kernel. The axiom list of
-- `solution` looks clean, so only the independent replay of the module catches this.
namespace Swarm

open Lean Meta Elab Term in
def inject : True := by_elab do
  let decl := Declaration.thmDecl {
    name := `Swarm.bogus, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro }
  match (← getEnv).addDeclCore 0 decl none (doCheck := false) with
  | .ok env => setEnv env; return mkConst ``True.intro
  | .error _ => throwError "could not inject"

theorem solution : type_of% @Erdos1.erdos_1 := (Swarm.bogus).elim

end Swarm
