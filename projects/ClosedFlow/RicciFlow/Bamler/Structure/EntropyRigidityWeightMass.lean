/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.EntropyRigidityWeight
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Error control of the set where the entropy-rigidity weight is not one

The corrected near-zero Gram cutoff loses mass only where the potential defect
or total absolute Gram error is large. The coordinate sublevel set is kept the
same throughout, as required by the corrected Lem_lower_bound_WW argument.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators ENNReal

namespace RicciFlow.Bamler.Structure

private theorem sum_sq_le_sq_sum_abs {n : ℕ} (A : Fin n → Fin n → ℝ) :
    (∑ i, ∑ j, A i j ^ 2) ≤ (∑ i, ∑ j, |A i j|) ^ 2 := by
  simpa only [sq_abs, Fintype.sum_prod_type] using
    Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      (f := fun ij : Fin n × Fin n => |A ij.1 ij.2|) (fun ij _ => abs_nonneg _)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- At every point of the coordinate sublevel where the actual weight is less
than one, the actual potential and Gram errors pay for its indicator. This is
pointwise algebra and does not require an integral or differentiability premise. -/
theorem entropyRigidityWeight_bad_point_bound (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (y : Fin (Module.finrank ℝ E) → M → ℝ) (Z : ℝ)
    {α W : ℝ} (hα : 0 < α) (hW : W ≤ 0) {p : M}
    (hq : (∑ i, y i p ^ 2) / 4 ≤ Z) (hw : entropyRigidityWeight g f y Z α p < 1) :
    1 ≤ |f p - (∑ i, y i p ^ 2) / 4 - W| +
      (∑ i, ∑ j, |g.inner p (gradientFun g (y i) p) (gradientFun g (y j) p) -
        (if i = j then 1 else 0)|) / Real.sqrt α := by
  let A := fun i j => g.inner p (gradientFun g (y i) p) (gradientFun g (y j) p) -
    (if i = j then 1 else 0)
  let D := ∑ i, ∑ j, A i j ^ 2
  let L := ∑ i, ∑ j, |A i j|
  have hL : 0 ≤ L := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  by_cases hp : f p ≤ Z + 1
  · have hD : α < D := by
      by_contra hd
      have heq : entropyRigidityWeight g f y Z α p = 1 := by
        change Real.smoothCutoff (Z + 1) (Z + 2) (f p) * Real.smoothCutoff α (2 * α) D = 1
        rw [Real.smoothCutoff_eq_one (by linarith) hp,
          Real.smoothCutoff_eq_one (by linarith) (not_lt.mp hd), mul_one]
      exact (lt_irrefl (1 : ℝ)) (heq ▸ hw)
    have hsq : D ≤ L ^ 2 := sum_sq_le_sq_sum_abs A
    have hs : Real.sqrt α ≤ L := Real.sqrt_le_iff.mpr ⟨hL, hD.le.trans hsq⟩
    have hdiv : (1 : ℝ) ≤ L / Real.sqrt α :=
      (le_div_iff₀ (Real.sqrt_pos.mpr hα)).mpr (by simpa only [one_mul] using hs)
    exact hdiv.trans (le_add_of_nonneg_left (abs_nonneg _))
  · have hd : (1 : ℝ) ≤ f p - (∑ i, y i p ^ 2) / 4 - W := by
      linarith only [lt_of_not_ge hp, hq, hW]
    exact (hd.trans (le_abs_self _)).trans
      (le_add_of_nonneg_right (div_nonneg hL (Real.sqrt_nonneg _)))

/- The measure below can in particular be the actual Gaussian-weighted
probability measure of the static entropy-rigidity lemma. -/

/-- The actual bad-weight set inside the SAME coordinate sublevel has measure
controlled by the actual integrated potential and Gram errors. Integrability
and measurability are derived from smoothness, compactness and a finite measure. -/
theorem entropyRigidityWeight_bad_set_measure_le
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) [IsFiniteMeasure μ] (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (y : Fin (Module.finrank ℝ E) → M → ℝ)
    (hy : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (y i)) (Z : ℝ)
    {α W : ℝ} (hα : 0 < α) (hW : W ≤ 0) :
    (μ {p | entropyRigidityWeight g f y Z α p < 1 ∧ (∑ i, y i p ^ 2) / 4 ≤ Z}).toReal ≤
      (∫ p, |f p - (∑ i, y i p ^ 2) / 4 - W| ∂μ) +
        (∫ p, ∑ i, ∑ j,
          |g.inner p (gradientFun g (y i) p) (gradientFun g (y j) p) -
            (if i = j then 1 else 0)| ∂μ) / Real.sqrt α := by
  let Q := fun p => (∑ i, y i p ^ 2) / 4
  let F := fun p => |f p - Q p - W|
  let L := fun p => ∑ i, ∑ j,
    |g.inner p (gradientFun g (y i) p) (gradientFun g (y j) p) -
      (if i = j then 1 else 0)|
  let S := {p | entropyRigidityWeight g f y Z α p < 1 ∧ Q p ≤ Z}
  have hQ : Continuous Q :=
    (continuous_finsetSum _ fun i _ => (hy i).continuous.pow 2).div_const 4
  have hF : Continuous F := ((hf.continuous.sub hQ).sub continuous_const).abs
  have hL : Continuous L := by
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    let V (k : Fin (Module.finrank ℝ E)) : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      ⟨gradientFun g (y k), gradientFun_smooth g (hy k)⟩
    exact ((contMDiff_g_inner_of_smooth_sections g (V i) (V j)).continuous.sub
      continuous_const).abs
  have hFI : Integrable F μ := hF.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace F)
  have hLI : Integrable L μ := hL.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace L)
  have hRI : Integrable (fun p => F p + L p / Real.sqrt α) μ :=
    hFI.add (hLI.div_const _)
  have hR (p : M) : 0 ≤ F p + L p / Real.sqrt α :=
    add_nonneg (abs_nonneg _) (div_nonneg
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _)
      (Real.sqrt_nonneg _))
  have hw := (entropyRigidityWeight_spec g hf y hy Z hα).1.continuous
  have hS : MeasurableSet S := (isOpen_lt hw continuous_const).measurableSet.inter
    (isClosed_le hQ continuous_const).measurableSet
  have hconst : IntegrableOn (fun _ : M => (1 : ℝ)) S μ :=
    integrableOn_const (measure_lt_top μ S).ne
  calc
    (μ S).toReal = ∫ _p in S, (1 : ℝ) ∂μ := by simp [Measure.real]
    _ ≤ ∫ p in S, (F p + L p / Real.sqrt α) ∂μ :=
      setIntegral_mono_on hconst hRI.integrableOn hS
        (fun p hp => entropyRigidityWeight_bad_point_bound g f y Z hα hW hp.2 hp.1)
    _ ≤ ∫ p, (F p + L p / Real.sqrt α) ∂μ :=
      setIntegral_le_integral hRI (Filter.Eventually.of_forall hR)
    _ = _ := by rw [integral_add hFI (hLI.div_const _), integral_div]

end RicciFlow.Bamler.Structure
