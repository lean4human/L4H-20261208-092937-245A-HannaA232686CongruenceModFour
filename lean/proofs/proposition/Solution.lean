-- trureturing-ref: 319003fd4fb142c40fd66dcc33ac1295944461b1
import Target
import D5.S1.Recurrence.Residue.HannaA232686Congruences

open PowerSeries
open D5.S1.Recurrence.Invariants.UnitReversionSquareParity
open D5.S1.Recurrence.Invariants.CompositionalIterateCongruence (agree_subst)
open D5.S1.Recurrence.Invariants.PowerSeriesNormalizedContraction (exists_unique_fixed)
open D5.S1.Recurrence.Residue.HannaEGFMachinery (sourceRhs)

/-- Integrate the right-hand side and set the degree-zero coefficient to one. -/
private noncomputable def hannaA232686Step (A : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun
    | 0 => 1
    | n + 1 => PowerSeries.coeff n (sourceRhs A 1 2 false) / (n + 1 : ℚ)

private theorem hannaA232686_fixed_iff (A : PowerSeries ℚ) :
    hannaA232686Series A ↔ A = hannaA232686Step A := by
  have hRhs :
      sourceRhs A 1 2 false = (A.subst (X * PowerSeries.derivative (R := ℚ) A)) ^ 2 := by
    simp [sourceRhs]
  constructor
  · rintro ⟨h0, hDerivative⟩
    ext n
    cases n with
    | zero =>
        simpa [hannaA232686Step, coeff_zero_eq_constantCoeff] using h0
    | succ n =>
        have hCoeff := congrArg (PowerSeries.coeff n) (hDerivative.trans hRhs.symm)
        rw [coeff_derivative] at hCoeff
        simpa [hannaA232686Step, Nat.succ_eq_add_one] using
          (eq_div_iff (by positivity : (n + 1 : ℚ) ≠ 0)).mpr hCoeff
  · intro hFixed
    refine ⟨?_, ?_⟩
    · simpa [hannaA232686Step] using congrArg PowerSeries.constantCoeff hFixed
    · rw [← hRhs]
      ext n
      rw [coeff_derivative]
      have hCoeff := congrArg (PowerSeries.coeff (n + 1)) hFixed
      simp only [hannaA232686Step, coeff_mk] at hCoeff
      rw [hCoeff, div_mul_cancel₀ _ (by positivity : (n + 1 : ℚ) ≠ 0)]

private theorem hannaA232686_normalized_exists_unique :
    ∃! A : PowerSeries ℚ, hannaA232686Series A := by
  obtain ⟨A, _, hFixed, hUnique⟩ :=
    exists_unique_fixed hannaA232686Step
      (by intro f _; simp [hannaA232686Step]) (by
        intro d f g _ _ _ h
        have hDerivative : Agree (d - 1) (PowerSeries.derivative (R := ℚ) f)
            (PowerSeries.derivative (R := ℚ) g) := by
          intro n hn
          rw [coeff_derivative, coeff_derivative, h (n + 1) (by omega)]
        have hInner : Agree d (X * PowerSeries.derivative (R := ℚ) f)
            (X * PowerSeries.derivative (R := ℚ) g) := by
          apply agree_mono (agree_X hDerivative)
          omega
        have hRhs : Agree d (sourceRhs f 1 2 false) (sourceRhs g 1 2 false) := by
          simpa [sourceRhs] using agree_pow
            (agree_subst (by simp) (by simp) h hInner) 2
        intro n hn
        cases n with
        | zero => simp [hannaA232686Step]
        | succ n =>
            simp only [hannaA232686Step, coeff_mk, hRhs n (by omega)])
  exact ⟨A, (hannaA232686_fixed_iff A).mpr hFixed,
    fun B hB => hUnique B hB.1 ((hannaA232686_fixed_iff B).mp hB)⟩

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨hannaA232686_normalized_exists_unique, ?_⟩
  intro A hA
  obtain ⟨a, hCoeff, _, hModFour⟩ :=
    D5.S1.Recurrence.Residue.HannaA232686Congruences.result A hA
  exact ⟨a, hCoeff, hModFour⟩
