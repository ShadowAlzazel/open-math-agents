import OMAStatements.S_oeis_a250128
import Mathlib

/-!
# Proof of the A250128 recurrence (Colin Barker's conjecture)

Write `G m` for `geometricSum (history m)` and `f` for `firstRow`. Unfolding the definitions once,
`history (m + 1) = a (m + 1) :: history m`, so

* `a (n + 3) = f (n + 3) + 3 * (a (n + 1) + 3 * G n)`,
* `a (n + 4) = f (n + 4) + 3 * (a (n + 2) + 3 * (a (n + 1) + 2 * G n))`,
* `f (n + 4) = 2 * f (n + 3)`.

Eliminating `G n` and `f (n + 3)` gives `a (n + 4) = 2 a (n + 3) + 3 a (n + 2) + 3 a (n + 1)`.
The case `n = 0` is a finite computation.
-/

namespace A250128Proof

open OMA.S_oeis_a250128

theorem history_succ (m : Nat) : history (m + 1) = a (m + 1) :: history m := rfl

theorem a_succ (m : Nat) :
    a (m + 1) = firstRow (m + 1) + 3 * weightedRows (history m).tail := rfl

theorem step (n : Nat) : a (n + 4) = 2 * a (n + 3) + 3 * a (n + 2) + 3 * a (n + 1) := by
  have h4 : a (n + 4) = firstRow (n + 4) +
      3 * (a (n + 2) + 3 * (a (n + 1) + 2 * geometricSum (history n))) := by
    rw [a_succ, history_succ (n + 2), List.tail_cons, history_succ (n + 1), history_succ n]
    rfl
  have h3 : a (n + 3) = firstRow (n + 3) + 3 * (a (n + 1) + 3 * geometricSum (history n)) := by
    rw [a_succ, history_succ (n + 1), List.tail_cons, history_succ n]
    rfl
  have hf : firstRow (n + 4) = 2 * firstRow (n + 3) := rfl
  omega

end A250128Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a250128.main := by
  intro n
  cases n with
  | zero => decide
  | succ n => exact A250128Proof.step n
