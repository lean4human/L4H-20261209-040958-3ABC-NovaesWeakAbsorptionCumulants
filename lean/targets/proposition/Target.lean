import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Exp

open MeasureTheory
open scoped BigOperators

/-- The squared Vandermonde of a vector of rates or auxiliary variables. -/
noncomputable def NovaesWeakCumulants.vandermondeSq {M : ℕ} (x : Fin M → ℝ) : ℝ :=
  ∏ i, ∏ j, if i < j then (x i - x j) ^ 2 else 1

/-- Grabsch's unitary-class weight in dwell-time units, with inverse rates
`γ + x i` and the auxiliary variables rescaled to the unit cube. -/
noncomputable def NovaesWeakCumulants.weight (M : ℕ) (γ : ℝ)
    (p : (Fin M → ℝ) × (Fin M → ℝ)) : ℝ := by
  classical
  exact
    if (∀ i, 0 ≤ p.1 i) ∧ (∀ j, 0 ≤ p.2 j ∧ p.2 j ≤ 1) then
      Real.exp (-(M : ℝ) * ((∑ i, p.1 i) + γ * (∑ j, p.2 j))) *
        vandermondeSq p.1 * vandermondeSq p.2 *
        (∏ i, ∏ j, (p.1 i + γ * (1 - p.2 j)))
    else 0

/-- The normalized trace of the time-delay matrix. -/
noncomputable def NovaesWeakCumulants.delay (M : ℕ) (γ : ℝ) (x : Fin M → ℝ) : ℝ :=
  (M : ℝ)⁻¹ * ∑ i, (γ + x i)⁻¹

/-- The raw moment of the normalized trace. At zero the auxiliary factor
cancels, leaving the no-absorption Laguerre rate law. -/
noncomputable def NovaesWeakCumulants.moment (M n : ℕ) (γ : ℝ) : ℝ :=
  (∫ p : (Fin M → ℝ) × (Fin M → ℝ), weight M γ p * delay M γ p.1 ^ n) /
    (∫ p : (Fin M → ℝ) × (Fin M → ℝ), weight M γ p)

/-- Cumulants from the finite moment recurrence, with the zeroth moment
implicitly one. This also applies when only finitely many moments exist. -/
noncomputable def NovaesWeakCumulants.fromMoments (m : ℕ → ℝ) (n : ℕ) : ℝ :=
  match n with
  | 0 => 0
  | k + 1 =>
    m (k + 1) - ∑ j : Fin k, (k.choose j.val : ℝ) *
      fromMoments m (j.val + 1) * m (k - j.val)
termination_by n
decreasing_by exact Nat.succ_lt_succ j.isLt

/-- The nth cumulant of the Wigner time delay. -/
noncomputable def NovaesWeakCumulants.cumulant (M n : ℕ) (γ : ℝ) : ℝ :=
  fromMoments (fun r => moment M r γ) n

/-- Novaes, arXiv:2305.18235v1, Eq. (41), for every fixed pair whose
two cumulants at zero exist. -/
def wishpool_target_prop : Prop :=
  ∀ M n : ℕ, 1 ≤ n → n < M →
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧
      ∀ γ : ℝ, 0 < γ → γ < δ →
        |NovaesWeakCumulants.cumulant M n γ -
            (NovaesWeakCumulants.cumulant M n 0 -
              (M : ℝ) ^ 2 / 2 * NovaesWeakCumulants.cumulant M (n + 1) 0 * γ)| ≤ C * γ ^ 2
