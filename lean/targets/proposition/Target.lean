import Mathlib

def wishpool_target_prop : Prop :=
  ∀ A : PowerSeries ℤ,
    PowerSeries.constantCoeff A = 1 →
    A = (1 - PowerSeries.X) ^ 3 * A.subst (PowerSeries.X ^ 2) →
    ∀ n : ℕ,
      Int.ModEq 3 (PowerSeries.coeff (3 * n) A)
        (Int.ofNat (1 + (Nat.digits 2 n).count 1 % 2))
