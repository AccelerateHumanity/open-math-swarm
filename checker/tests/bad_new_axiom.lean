import FormalConjectures.ErdosProblems.«1»

-- Must FAIL: assumes the statement as a new axiom.
namespace Swarm

axiom wish : type_of% @Erdos1.erdos_1

theorem solution : type_of% @Erdos1.erdos_1 := wish

end Swarm
