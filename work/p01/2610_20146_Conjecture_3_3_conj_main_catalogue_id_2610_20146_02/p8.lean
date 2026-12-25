theorem solution : Statement := by
  intro V _ _ _ W _ α hW hess hα A hA hst
  exact reduction W α hα hW hess (normConst W) A (geometric_input W α hα A hA hst)
    (rho_surjective W α hα A hA hst)
