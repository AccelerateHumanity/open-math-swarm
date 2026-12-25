# (draft) Proof of 2314 ~ 3124 and 2431 ~ 3241 for Destop

Both follow from one statement: give each value v of pi a type, M (right-to-left maximum), D (descent top, not M),
U (neither). For every word w in {M,D,U}^n the number of 2314-avoiders with type word w equals the number of 3124-avoiders.
Inserting the values 1,2,...,n into "slots" gives a transfer system for each pattern (trans.py). In both systems the operators
(first letter acts first) satisfy the same relations, state by state:
UM = U+D+M,  UDM = UD+DD+DM+M,  UDD = DUD+UD-DU,
and these, with the two trivial initial conditions, determine every count. Full proof to be written here; Lean in progress.
