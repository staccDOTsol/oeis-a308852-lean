> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# OEIS A308852 (Lean 4.37.1)

Standalone, zero-import Lean `4.37.1` formalization targeting `google-deepmind/formal-conjectures#12859` (OEIS A308852: numbers that are simultaneously tetrahedral `m*(m+1)*(m+2)/6` and factorial `n!`).

Author: [@staccoverflow](https://x.com/staccoverflow)

## Contents

- `OEISA308852.lean` (`218` lines, `10,386` bytes, SHA256 `ca2035cd5c7ffaa0228f7fa887acf8f5d74418587e7b9b2eb580bb6f99e3da4b`)
  - Zero imports (no Mathlib, no Std)
  - Zero `sorry`, zero `native_decide`, zero errors, zero warnings under `-DautoImplicit=false`

## Proved Theorems

1. `OeisA308852.six_dvd_triple`: `6 ∣ m * (m + 1) * (m + 2)` for all `m : Nat`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
2. `OeisA308852.tet_eq_fac_iff`: `tetrahedral m = fac n <-> m * (m + 1) * (m + 2) = 6 * fac n`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
3. `OeisA308852.cubic_bracket`: For all `m >= 1`, `m ^ 3 < m * (m + 1) * (m + 2) < (m + 1) ^ 3`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
4. `OeisA308852.no_sol_between_cubes`: If `m ^ 3 < 6 * fac n < (m + 1) ^ 3` and `m * (m + 1) * (m + 2) != 6 * fac n`, then `∀ k : Nat, tetrahedral k != fac n`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
5. `OeisA308852.two_adic_odd_m`: For all `n >= 4`, if `tetrahedral m = fac n` and `m % 2 = 1`, then `16 ∣ m + 1`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
6. `OeisA308852.known_witnesses_ok`: `tetrahedral 1 = fac 0`, `tetrahedral 1 = fac 1`, `tetrahedral 8 = fac 5`, and `fac 5 = 120`.
   Axioms: none (`0` axioms).
7. `OeisA308852.all_n_le_12_classified`: Complete unconditional classification for all `n <= 12`: `(∃ m : Nat, tetrahedral m = fac n) <-> n = 0 ∨ n = 1 ∨ n = 5`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.

## Docstring Note

The `.lean` file is kept byte-for-byte identical to the audited build. The title comment at line 5 mentions `3-Adic Rigidity for n >= 6`, which is not formalized as a theorem in this file (only `two_adic_odd_m` for `n >= 4` is formalized).

## Honest Scope

This formalization proves exact divisibility by `6`, the exact cubic bracket `m^3 < 6 * n! < (m + 1)^3`, 2-adic rigidity for `n >= 4` (`m` odd implies `16 ∣ m + 1`), exact witnesses at `n = 0, 1, 5`, and complete exclusion of all other `n <= 12` (across all `m : Nat`; an offline Python check found no hit for `5 < n < 50`). Whether only finitely many solutions exist for all `n` remains open.

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false OEISA308852.lean
shasum -a 256 -c SHA256SUMS.txt
```
