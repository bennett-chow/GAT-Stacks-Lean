/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Compactness.SigmaCompact

/-! # Removing three spatial cutoffs in the regular-slice heat pairing

The shell constant can depend on the outer metric ball. Compact tests are
first exhausted at a fixed inner and outer radius. The inner radius then
tends to zero before the outer radius tends to infinity. All integrals are
on a single earlier slice and the measure is allowed to move with the pole.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RicciFlow.VolumeDichotomy

variable {Z : Type*} [MeasurableSpace Z]

private theorem unitCutoff_integrable {μ : Measure Z} {w c : Z → ℝ}
    (hw : Integrable w μ) (hc : Measurable c) (unit : ∀ z, c z ∈ Icc 0 1) :
    Integrable (fun z => c z * w z) μ :=
  hw.bdd_mul hc.aestronglyMeasurable (.of_forall fun z => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (unit z).1] using (unit z).2)

private theorem unitCutoff_integral_tendsto {μ : Measure Z} {w : Z → ℝ}
    (hw : Integrable w μ) (c : ℕ → Z → ℝ) (hc : ∀ n, Measurable (c n))
    (unit : ∀ n z, c n z ∈ Icc 0 1) (cover : ∀ᵐ z ∂μ, ∀ᶠ n in atTop, c n z = 1) :
    Tendsto (fun n => ∫ z, c n z * w z ∂μ) atTop (𝓝 (∫ z, w z ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun z => ‖w z‖)
    (fun n => ((hc n).aestronglyMeasurable.mul hw.aestronglyMeasurable)) hw.norm
  · intro n
    exact .of_forall fun z => by
      change ‖c n z * w z‖ ≤ ‖w z‖
      rw [norm_mul, Real.norm_eq_abs (c n z), abs_of_nonneg (unit n z).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (unit n z).2
  · filter_upwards [cover] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [hz] with n hn
    change w z = c n z * w z
    rw [hn, one_mul]

/-- Compact variations on an exhaustion determine the actual endpoint
integrals. An arbitrarily large shell constant on each fixed outer ball is
permitted. The same compact test works on the whole pole interval. -/
theorem closedLine_slice_pairing_equal_of_exhausted_shell_variation
    [TopologicalSpace Z] (K : CompactExhaustion Z) {a b : ℝ} (hab : a ≤ b)
    (μ : ℝ → Measure Z) (w : ℝ → Z → ℝ)
    (hw : ∀ q ∈ Icc a b, Integrable (w q) (μ q))
    (outer inner : ℕ → Z → ℝ)
    (hout : ∀ R, Measurable (outer R) ∧ ∀ z, outer R z ∈ Icc 0 1)
    (hin : ∀ j, Measurable (inner j) ∧ ∀ z, inner j z ∈ Icc 0 1)
    (outerCover : ∀ q ∈ Icc a b, ∀ᵐ z ∂μ q, ∀ᶠ R in atTop, outer R z = 1)
    (innerCover : ∀ q ∈ Icc a b, ∀ᵐ z ∂μ q, ∀ᶠ j in atTop, inner j z = 1)
    (shell : ℕ → ℕ → ℝ) (shellSmall : ∀ R, Tendsto (shell R) atTop (𝓝 0))
    (outerCost : ℕ → ℝ) (outerSmall : Tendsto outerCost atTop (𝓝 0)) (M : ℝ)
    (variation : ∀ R, ∀ᶠ j in atTop, ∀ n : ℕ, ∃ ψ : Z → ℝ,
      Measurable ψ ∧ (∀ z, ψ z ∈ Icc 0 1) ∧ (∀ z ∈ K n, ψ z = 1) ∧
      ∀ q ∈ Icc a b, ∃ d : ℝ, HasDerivAt
        (fun p => ∫ z, ψ z * (inner j z * (outer R z * w p z)) ∂μ p) d q ∧
        |d| ≤ shell R j + outerCost R + M * (1 / ((n : ℝ) + 1))) :
    (∫ z, w a z ∂μ a) = ∫ z, w b z ∂μ b := by
  let A (R : ℕ) (q : ℝ) := ∫ z, outer R z * w q z ∂μ q
  let B (R j : ℕ) (q : ℝ) := ∫ z, inner j z * (outer R z * w q z) ∂μ q
  have outerInt (R : ℕ) (q : ℝ) (hq : q ∈ Icc a b) :=
    unitCutoff_integrable (hw q hq) (hout R).1 (hout R).2
  have innerLim (R : ℕ) (q : ℝ) (hq : q ∈ Icc a b) :
      Tendsto (fun j => B R j q) atTop (𝓝 (A R q)) :=
    unitCutoff_integral_tendsto (outerInt R q hq) inner (fun j => (hin j).1)
      (fun j => (hin j).2) (innerCover q hq)
  have ha := left_mem_Icc.mpr hab
  have hb := right_mem_Icc.mpr hab
  have compare (R : ℕ) : |A R b - A R a| ≤ outerCost R * (b-a) := by
    have bounds : ∀ᶠ j in atTop, |B R j b - B R j a| ≤ (shell R j + outerCost R) * (b-a) := by
      filter_upwards [variation R] with j hj
      choose ψ meas unit one derivBound using hj
      let C (n : ℕ) (q : ℝ) := ∫ z, ψ n z * (inner j z * (outer R z * w q z)) ∂μ q
      have recover (q : ℝ) (hq : q ∈ Icc a b) : Tendsto (fun n => C n q) atTop (𝓝 (B R j q)) := by
        apply unitCutoff_integral_tendsto
          (unitCutoff_integrable (outerInt R q hq) (hin j).1 (hin j).2)
          ψ meas unit
        refine .of_forall fun z => ?_
        obtain ⟨i, hi⟩ := K.exists_mem z
        exact (eventually_ge_atTop i).mono fun n hn => one n z (K.subset hn hi)
      have segment (n : ℕ) : |C n b - C n a| ≤
          (shell R j + outerCost R + M * (1 / ((n : ℝ) + 1))) * (b-a) := by
        have bound (q : ℝ) (hq : q ∈ Icc a b) : HasDerivAt (C n) (deriv (C n) q) q ∧
            ‖deriv (C n) q‖ ≤ shell R j + outerCost R + M * (1 / ((n : ℝ) + 1)) := by
          obtain ⟨d, hd, hdc⟩ := derivBound n q hq
          change HasDerivAt (C n) d q at hd
          rw [hd.deriv, Real.norm_eq_abs]
          exact ⟨hd, hdc⟩
        exact norm_image_sub_le_of_norm_deriv_le_segment'
          (fun q hq => (bound q hq).1.hasDerivWithinAt)
          (fun q hq => (bound q (Ico_subset_Icc_self hq)).2) b hb
      have cost : Tendsto (fun n : ℕ =>
          (shell R j + outerCost R + M * (1 / ((n : ℝ) + 1))) * (b-a)) atTop
          (𝓝 ((shell R j + outerCost R) * (b-a))) := by
        simpa using ((tendsto_const_nhds (x := shell R j + outerCost R)).add
          (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul M)).mul_const (b-a)
      exact le_of_tendsto_of_tendsto ((recover b hb).sub (recover a ha)).abs cost
        (.of_forall segment)
    have cost : Tendsto (fun j => (shell R j + outerCost R) * (b-a)) atTop
        (𝓝 (outerCost R * (b-a))) := by
      simpa using ((shellSmall R).add_const (outerCost R)).mul_const (b-a)
    exact le_of_tendsto_of_tendsto ((innerLim R b hb).sub (innerLim R a ha)).abs cost bounds
  have recover (q : ℝ) (hq : q ∈ Icc a b) : Tendsto (fun R => A R q) atTop (𝓝 (∫ z, w q z ∂μ q)) :=
    unitCutoff_integral_tendsto (hw q hq) outer (fun R => (hout R).1) (fun R => (hout R).2)
      (outerCover q hq)
  have cost : Tendsto (fun R => outerCost R * (b-a)) atTop (𝓝 0) := by
    simpa using outerSmall.mul_const (b-a)
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_tendsto_of_tendsto
    ((recover b hb).sub (recover a ha)).abs cost (.of_forall compare)))).symm

end RicciFlow.VolumeDichotomy
