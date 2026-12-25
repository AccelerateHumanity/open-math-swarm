import Mathlib
open Polynomial
variable (K : Type) [Field K] [Algebra ℂ K]
noncomputable example : Ring (Module.End ℂ K)[X] := inferInstance
noncomputable example : Ring (Module.End ℂ K)[X][X] := inferInstance
noncomputable example : AddGroup (Module.End ℂ K)[X][X] := inferInstance
noncomputable example : Ring (Module.End ℂ K)[X] := @Polynomial.ring (Module.End ℂ K) Module.End.instRing
