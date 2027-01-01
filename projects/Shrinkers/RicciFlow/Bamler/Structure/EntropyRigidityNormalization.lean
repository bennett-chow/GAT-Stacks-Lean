/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.WeightedMeasureScaling
import RicciFlow.Geometry.Operator.Gradient.PairingScaling
import RicciFlow.Geometry.Operator.Hessian.Scaling
import DifferentialGeometry.Geometry.Operator.NormGradSqScaling
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! # Bounded-time normalization of the original static entropy inputs

The good time in `Prop_eps_regularity_np2` lies in the closed interval `[1,2]`.
The rescaling paragraph of `Lem_lower_bound_WW` in Bamler III,
arXiv:2009.03243v2, therefore preserves the combined error and gives the safe
common bound `2*A` for the actual normalized energy, moments and potential.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Integral.Measure
  DifferentialGeometry.PDE.RicciFlow.Entropy DifferentialGeometry.Geometry.Operator
  DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open scoped BigOperators Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Normalize the original metric and coordinate family at a time in `[1,2]`.
The canonical probability and complete error budget are preserved, while `2*A`
bounds the normalized energy, moments and negative potential. -/
theorem entropyRigidityInputs_normalize_of_mem_Icc [CompactSpace M] [I.Boundaryless] :
  ∀ (g : SmoothRiemannianMetric I M) {f : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ f →
  ∀ (y : Fin (Module.finrank ℝ E) → M → ℝ), (∀ i, ContMDiff I 𝓘(ℝ) ∞ (y i)) →
  ∀ {τ A δ W : ℝ} (hτ : τ ∈ Icc (1 : ℝ) 2),
  let ν := perelmanWeightedMeasure (riemannianVolumeMeasure I M g) (Module.finrank ℝ E) τ f
  IsProbabilityMeasure ν → (∀ p, -A ≤ f p) →
  (∫ p, normGradSqFun g f p ∂ν) ≤ A →
  (∀ i, (∫ p, y i p ^ 2 ∂ν) ≤ A) →
  (∫ p, Real.sqrt τ * (∑ i, Real.sqrt (normSq0S g p 2 (hessTensorAt g (y i) p))) +
    (∑ i, ∑ j, |g.inner p (gradientFun g (y i) p) (gradientFun g (y j) p) -
      (if i = j then 1 else 0)|) + |f p - (∑ i, y i p ^ 2) / (4 * τ) - W| ∂ν) ≤ δ →
  let g' := scaleMetric τ⁻¹ (inv_pos.mpr (zero_lt_one.trans_le hτ.1)) g
  let y' := fun i p => Real.sqrt τ⁻¹ * y i p
  let ν' := perelmanWeightedMeasure (riemannianVolumeMeasure I M g') (Module.finrank ℝ E) 1 f
  IsProbabilityMeasure ν' ∧ (∀ i, ContMDiff I 𝓘(ℝ) ∞ (y' i)) ∧
    (∀ p, -(2 * A) ≤ f p) ∧ (∫ p, normGradSqFun g' f p ∂ν') ≤ 2 * A ∧
    (∀ i, (∫ p, y' i p ^ 2 ∂ν') ≤ 2 * A) ∧
    (∫ p, (∑ i, Real.sqrt (normSq0S g' p 2 (hessTensorAt g' (y' i) p))) +
      (∑ i, ∑ j, |g'.inner p (gradientFun g' (y' i) p) (gradientFun g' (y' j) p) -
        (if i = j then 1 else 0)|) + |f p - (∑ i, y' i p ^ 2) / 4 - W| ∂ν') ≤ δ := by
  intro g f hf y hy τ A δ W hτ ν hprob hfA henergy hmom herr
  have hτpos : 0 < τ := zero_lt_one.trans_le hτ.1
  have hc : 0 < τ⁻¹ := inv_pos.mpr hτpos
  let g' := scaleMetric τ⁻¹ hc g
  let y' := fun i p => Real.sqrt τ⁻¹ * y i p
  let ν' := perelmanWeightedMeasure (riemannianVolumeMeasure I M g')
    (Module.finrank ℝ E) 1 f
  have hmeasure : ν' = ν := by
    have hh := perelmanWeightedMeasure_scaleMetric g hc hτpos f
    simpa only [inv_mul_cancel₀ hτpos.ne'] using hh
  let : IsProbabilityMeasure ν := hprob
  have hEI : Integrable (normGradSqFun g f) ν :=
    (normGradSqFun_continuous g hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hA : 0 ≤ A := (integral_nonneg (normGradSqFun_nonneg g f)).trans henergy
  have hgrad (i : Fin (Module.finrank ℝ E)) (p : M) :
      gradientFun g (y' i) p = Real.sqrt τ⁻¹ • gradientFun g (y i) p :=
    gradientFun_const_smul _ _ ((hy i).mdifferentiableAt (by simp))
  have hG (i j : Fin (Module.finrank ℝ E)) (p : M) :
      g'.inner p (gradientFun g' (y' i) p) (gradientFun g' (y' j) p) =
        g.inner p (gradientFun g (y i) p) (gradientFun g (y j) p) := by
    change (scaleMetric τ⁻¹ hc g).inner p
      (gradientFun (scaleMetric τ⁻¹ hc g) (y' i) p)
      (gradientFun (scaleMetric τ⁻¹ hc g) (y' j) p) = _
    rw [gradient_pairing_scaleMetric, hgrad i p, hgrad j p]
    simp only [map_smul, smul_apply, smul_eq_mul, inv_inv]
    rw [← mul_assoc (Real.sqrt τ⁻¹), ← pow_two, Real.sq_sqrt hc.le,
      ← mul_assoc, mul_inv_cancel₀ hτpos.ne', one_mul]
  have hH (i : Fin (Module.finrank ℝ E)) (p : M) :
      Real.sqrt (normSq0S g' p 2 (hessTensorAt g' (y' i) p)) =
        Real.sqrt τ * Real.sqrt (normSq0S g p 2 (hessTensorAt g (y i) p)) := by
    change Real.sqrt (normSq0S (scaleMetric τ⁻¹ hc g) p 2
      (hessTensorAt (scaleMetric τ⁻¹ hc g) (fun q => Real.sqrt τ⁻¹ * y i q) p)) = _
    rw [normSq_hessTensorAt_scaleMetric_sqrt g (y i) p hc, inv_inv,
      Real.sqrt_mul hτpos.le]
  have hySq (i : Fin (Module.finrank ℝ E)) (p : M) :
      y' i p ^ 2 = τ⁻¹ * y i p ^ 2 := by
    dsimp only [y']
    rw [mul_pow, Real.sq_sqrt hc.le]
  have hQ (p : M) : (∑ i, y' i p ^ 2) / 4 = (∑ i, y i p ^ 2) / (4 * τ) := by
    simp only [hySq, ← Finset.mul_sum]
    field_simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change IsProbabilityMeasure ν'
    rw [hmeasure]
    exact hprob
  · intro i
    exact contMDiff_const.mul (hy i)
  · intro p
    linarith [hfA p]
  · change (∫ p, normGradSqFun g' f p ∂ν') ≤ 2 * A
    rw [hmeasure]
    simp only [g', normGradSqFun_scaleMetric, inv_inv]
    have hh := integral_mono (hEI.const_mul τ) (hEI.const_mul 2)
      (fun p => mul_le_mul_of_nonneg_right hτ.2 (normGradSqFun_nonneg g f p))
    rw [integral_const_mul, integral_const_mul] at hh
    rw [integral_const_mul]
    exact hh.trans (mul_le_mul_of_nonneg_left henergy (by norm_num))
  · intro i
    change (∫ p, y' i p ^ 2 ∂ν') ≤ 2 * A
    rw [hmeasure]
    simp only [hySq, integral_const_mul]
    have hi : τ⁻¹ ≤ 1 := (inv_le_one₀ hτpos).mpr hτ.1
    calc
      τ⁻¹ * (∫ p, y i p ^ 2 ∂ν) ≤ τ⁻¹ * A := mul_le_mul_of_nonneg_left (hmom i) hc.le
      _ ≤ 1 * A := mul_le_mul_of_nonneg_right hi hA
      _ ≤ 2 * A := by linarith
  · change (∫ p, (∑ i, Real.sqrt (normSq0S g' p 2 (hessTensorAt g' (y' i) p))) +
        (∑ i, ∑ j, |g'.inner p (gradientFun g' (y' i) p) (gradientFun g' (y' j) p) -
          (if i = j then 1 else 0)|) + |f p - (∑ i, y' i p ^ 2) / 4 - W| ∂ν') ≤ δ
    rw [hmeasure]
    simpa only [hH, hG, hQ, ← Finset.mul_sum] using herr

end RicciFlow.Bamler.Structure
