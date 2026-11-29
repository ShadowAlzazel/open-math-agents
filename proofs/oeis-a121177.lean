import OMAStatements.S_oeis_a121177
import Mathlib

/-!
# Proof of Weidmann's closed form for A121177

`a n = m (2 n)`, and for `n ≥ 1`: `(-1)^(2n) = 1`, `(2n)/2 = n` and `5^(n-1) = 5^n / 5`, so
`a n = (1/2) * 5^(n-1) - 1/2 = (5^n - 5)/10`.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a121177.main := by
  intro n hn
  simp only [OMA.S_oeis_a121177.a, OMA.S_oeis_a121177.m]
  have h1 : (2 * n / 2 : ℕ) = n := by omega
  have h2 : ((-1 : ℚ)) ^ (2 * n) = 1 := by rw [pow_mul]; norm_num
  rw [h1, h2, zpow_sub₀ (by norm_num : (5 : ℚ) ≠ 0), zpow_natCast, zpow_one]
  ring
