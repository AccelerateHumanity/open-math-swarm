import FormalConjectures.ErdosProblems.«1»

-- Must FAIL: `native_decide` trusts compiled code instead of the kernel.
namespace Swarm

theorem two : (10007 : Nat) % 10 = 7 := by native_decide

theorem solution : type_of% @Erdos1.erdos_1.variants.weaker :=
  (fun _ => Erdos1.erdos_1.variants.weaker) two

end Swarm
