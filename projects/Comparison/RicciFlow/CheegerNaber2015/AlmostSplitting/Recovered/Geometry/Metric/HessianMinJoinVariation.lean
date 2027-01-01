/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Comparison.HessianGeodesicVariation

/-! Actual distance-squared Hessian control along minimizing segments. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Tensor0SBundle
open Geometry.Riemannian Geometry.Riemannian.Geodesic Geometry.Riemannian.Exponential
open Geometry.Riemannian.VolumeComparison
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [ConnectedSpace M]

/-- Any two scalar directional derivatives along the canonical minimizing
segment differ by at most its actual length squared times the integrated
invariant Hessian norm. No global smoothness of the scalar function is required. -/
theorem enorm_deriv_minJoin_sub_le_lintegral_hessian
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (x y : M)
    (hpath : MapsTo (minJoin g hEnorm x y) (Icc (0 : ℝ) 1) U)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖deriv (f ∘ minJoin g hEnorm x y) t - deriv (f ∘ minJoin g hEnorm x y) s‖ₑ ≤
      (riemannianEDist I x y) ^ 2 * ∫⁻ a in Icc (0 : ℝ) 1,
        ENNReal.ofReal (Real.sqrt (normSq0S g (minJoin g hEnorm x y a) 2
          (hessTensorAt g f (minJoin g hEnorm x y a)))) := by
  have hord {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
      (hab : a ≤ b) :
      ‖deriv (f ∘ minJoin g hEnorm x y) b - deriv (f ∘ minJoin g hEnorm x y) a‖ₑ ≤
        (riemannianEDist I x y) ^ 2 * ∫⁻ z in Icc (0 : ℝ) 1,
          ENNReal.ofReal (Real.sqrt (normSq0S g (minJoin g hEnorm x y z) 2
            (hessTensorAt g f (minJoin g hEnorm x y z)))) := by
    have hvar := enorm_deriv_comp_geodesic_sub_le_lintegral_hessian_speedSq g hU hf
      (intrinsicGeodesic_continuous g hEnorm x (minimizingVec g hEnorm x y))
      (intrinsicGeodesic_isGeodesic g hEnorm x (minimizingVec g hEnorm x y)) hab
      (fun z hz => hpath ⟨ha.1.trans hz.1, hz.2.trans hb.2⟩)
    apply hvar.trans
    calc
      _ = (riemannianEDist I x y) ^ 2 * ∫⁻ z in Icc a b,
          ENNReal.ofReal (Real.sqrt (normSq0S g (minJoin g hEnorm x y z) 2
            (hessTensorAt g f (minJoin g hEnorm x y z)))) := by
        rw [← lintegral_const_mul' _ _
          (ENNReal.pow_ne_top (riemannianEDist_ne_top (I := I) x y))]
        apply setLIntegral_congr_fun measurableSet_Icc
        intro z _
        dsimp only
        have hspeed := intrinsicGeodesic_speedSq_eq g hEnorm x (minimizingVec g hEnorm x y) z
        have hsq := congrArg (fun q : ℝ => q ^ 2) (minimizingVec_len g hEnorm x y)
        rw [Real.sq_sqrt (metric_inner_self_nonneg g _ _)] at hsq
        rw [hspeed, hsq, ENNReal.ofReal_mul (Real.sqrt_nonneg _),
          ENNReal.ofReal_pow ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (riemannianEDist_ne_top (I := I) x y), mul_comm]
        rfl
      _ ≤ _ := mul_le_mul' le_rfl (lintegral_mono_set (Icc_subset_Icc ha.1 hb.2))
  rcases le_total s t with hst | hts
  · exact hord hs ht hst
  · rw [enorm_sub_rev]
    exact hord ht hs hts
end DifferentialGeometry
