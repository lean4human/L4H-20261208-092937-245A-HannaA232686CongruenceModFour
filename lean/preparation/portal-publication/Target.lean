import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Data.Nat.Factorial.Basic

/-- The normalized formal differential equation from OEIS A232686. -/
def hannaA232686Series (A : PowerSeries ℚ) : Prop :=
  PowerSeries.constantCoeff A = 1 ∧
    PowerSeries.derivative (R := ℚ) A =
      (A.subst (PowerSeries.X * PowerSeries.derivative (R := ℚ) A)) ^ 2

/-- OEIS A232686, the conjecture modulo four from index four onward. -/
def wishpool_target_prop : Prop :=
  (∃! A : PowerSeries ℚ, hannaA232686Series A) ∧
    ∀ A : PowerSeries ℚ, hannaA232686Series A →
      ∃ a : ℕ → ℤ,
        (∀ n : ℕ, (n.factorial : ℚ) * PowerSeries.coeff n A = (a n : ℚ)) ∧
        (∀ n : ℕ, 4 ≤ n → (4 : ℤ) ∣ a n)
