/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Models
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! # Parabolic dilation in a fixed spacetime chart

The inverse spatial magnification is h. A time derivative carries h², and a
space derivative carries h. The metric component need only be smooth on a
fixed open neighborhood of the original spacetime mark. -/

noncomputable section

namespace RicciFlow.ParabolicTangent

open Bundle Set Filter Topology
open scoped ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The linear coordinate change for inverse length magnification h. -/
def dilation (h : ℝ) : (E × ℝ) →L[ℝ] E × ℝ :=
  h • ((ContinuousLinearMap.inl ℝ E ℝ).comp (ContinuousLinearMap.fst ℝ E ℝ)) +
    h ^ 2 • ((ContinuousLinearMap.inr ℝ E ℝ).comp (ContinuousLinearMap.snd ℝ E ℝ))

@[simp] private theorem dilation_apply (h : ℝ) (x : E × ℝ) :
    dilation h x = (h • x.1, h ^ 2 * x.2) := by
  simp [dilation, smul_eq_mul]

private theorem dilation_continuous : Continuous (dilation (E := E)) := by
  unfold dilation
  fun_prop

private theorem dilation_jet {U : Set (E × ℝ)} (hU : IsOpen U) {f : E × ℝ → V}
    (hf : ContDiffOn ℝ ∞ f U) (k : ℕ) (h : ℝ) {x : E × ℝ} (hx : dilation h x ∈ U) :
    iteratedFDeriv ℝ k (f ∘ dilation h) x =
      (iteratedFDeriv ℝ k f (dilation h x)).compContinuousLinearMap (fun _ => dilation h) := by
  have hpre := hU.preimage (dilation (E := E) h).continuous
  have hjet := (dilation h).iteratedFDerivWithin_comp_right hf hU.uniqueDiffOn
    hpre.uniqueDiffOn hx (i := k) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen k hpre hx,
    iteratedFDerivWithin_of_isOpen k hU hx] at hjet
  exact hjet

/-- Evaluate a mixed derivative in prescribed pure space or time directions.
The product has one h for each spatial slot and one h² for each temporal slot. -/
theorem mixed_derivative_scaling {U : Set (E × ℝ)} (hU : IsOpen U) {f : E × ℝ → V}
    (hf : ContDiffOn ℝ ∞ f U) (h : ℝ) {x : E × ℝ} (hx : dilation h x ∈ U)
    {k : ℕ} (temporal : Fin k → Bool) (v : Fin k → E) (s : Fin k → ℝ) :
    let directions : Fin k → E × ℝ := fun i =>
      if temporal i then (0, s i) else (v i, 0)
    iteratedFDeriv ℝ k (f ∘ dilation h) x directions =
      (∏ i, if temporal i then h ^ 2 else h) •
        iteratedFDeriv ℝ k f (dilation h x) directions := by
  dsimp only
  rw [dilation_jet hU hf k h hx, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  rw [← ContinuousMultilinearMap.map_smul_univ]
  congr 1
  funext i
  cases temporal i <;> simp [smul_eq_mul]
-- End of mixed_derivative_scaling

/-- Every order of the full spacetime derivative converges uniformly on each
compact set to the corresponding derivative of the constant-at-the-mark function. -/
theorem smooth_tangent_on_compacts {U : Set (E × ℝ)} (hU : IsOpen U) (hmark : 0 ∈ U)
    {f : E × ℝ → V} (hf : ContDiffOn ℝ ∞ f U) (k : ℕ) {K : Set (E × ℝ)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun h => iteratedFDeriv ℝ k (f ∘ dilation h))
      (iteratedFDeriv ℝ k (fun _ : E × ℝ => f 0)) (𝓝 (0 : ℝ)) K := by
  let z := fun q : ℝ × (E × ℝ) => dilation q.1 q.2
  have hz : Continuous z := (dilation_continuous.comp continuous_fst).clm_apply continuous_snd
  let J := fun (h : ℝ) => iteratedFDeriv ℝ k (f ∘ dilation h)
  have hJ : ContinuousOn (fun q : ℝ × (E × ℝ) => J q.1 q.2) (z ⁻¹' U) := by
    have hdf : ContinuousOn (iteratedFDeriv ℝ k f) U :=
      (hf.continuousOn_iteratedFDerivWithin (m := k) (by exact_mod_cast le_top)
        hU.uniqueDiffOn).congr (iteratedFDerivWithin_of_isOpen k hU).symm
    let C := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
      ℝ (fun _ : Fin k => E × ℝ) (fun _ : Fin k => E × ℝ) V
    have hC : Continuous (fun q : ℝ × (E × ℝ) => C (fun _ => dilation q.1)) :=
      C.cont.comp (continuous_pi fun _ => dilation_continuous.comp continuous_fst)
    apply (hC.continuousOn.clm_apply (hdf.comp hz.continuousOn (mapsTo_preimage _ _))).congr
    intro q hq
    exact dilation_jet hU hf k q.1 hq
  have hp (x : E × ℝ) : (0, x) ∈ z ⁻¹' U := by
    change dilation 0 x ∈ U
    change ((0 : E), (0 : ℝ)) ∈ U at hmark
    simpa [dilation_apply] using hmark
  have h0 : J 0 = iteratedFDeriv ℝ k (fun _ : E × ℝ => f 0) := by
    have hconst : f ∘ dilation 0 = fun _ : E × ℝ => f 0 := by
      funext x
      change f (dilation 0 x) = f (0, 0)
      simp
    exact congrArg (iteratedFDeriv ℝ k) hconst
  rw [← h0, tendstoUniformlyOn_iff_tendsto]
  apply Filter.tendsto_def.mpr
  intro entourage hentourage
  apply Filter.prod_mono_right (𝓝 (0 : ℝ)) principal_le_nhdsSet
  apply hK.mem_prod_nhdsSet_of_forall
  intro x _
  have hj := (hJ (0, x) (hp x)).continuousAt ((hU.preimage hz).mem_nhds (hp x))
  have hj0 : ContinuousAt (J 0) x :=
    hj.comp (continuous_const.prodMk continuous_id).continuousAt
  have hpair := ((hj0.comp continuous_snd.continuousAt).prodMk hj).tendsto.mono_right
    (nhds_le_uniformity (J 0 x))
  rw [nhds_prod_eq] at hpair
  exact hpair.eventually hentourage
-- End of smooth_tangent_on_compacts

open scoped Manifold

/-- Lean's reference round shrinker has sphere radius two. Multiplication by
A - s gives the radius-squared 4(A - s) and the scalar 3/(2(A - s)). -/
theorem rescaled_round_scalar {A s : ℝ} (h : s < A)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    metricScalarAt (I := 𝓡 3)
      (scaleMetric (A - s) (sub_pos.mpr h) roundThreeSphereShrinkerMetric) x =
        3 / (2 * (A - s)) := by
  rw [metricScalarAt_scaleMetric, roundThreeSphereShrinkerMetric_scalarCurvature]
  field_simp
-- End of rescaled_round_scalar

/-- If the remaining time in rescaled units tends to zero, the scalar curvature
of the actual rescaled metrics at the marked sphere point diverges. -/
theorem round_mark_scalar_tendsto_top {A : ℕ → ℝ} (hA : ∀ i, 0 < A i)
    (hzero : Tendsto A atTop (𝓝 0)) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Tendsto (fun i => metricScalarAt (I := 𝓡 3)
      (scaleMetric (A i) (hA i) roundThreeSphereShrinkerMetric) x) atTop atTop := by
  have hright : Tendsto A atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hzero, Eventually.of_forall hA⟩
  have htop : Tendsto (fun i => (3 / 2 : ℝ) * (A i)⁻¹) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 3 / 2)).2
      hright.inv_tendsto_nhdsGT_zero
  apply htop.congr
  intro i
  rw [metricScalarAt_scaleMetric, roundThreeSphereShrinkerMetric_scalarCurvature, mul_comm]
-- End of round_mark_scalar_tendsto_top

end RicciFlow.ParabolicTangent
