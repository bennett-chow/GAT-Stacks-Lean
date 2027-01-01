/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.RadialODE
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.RadialFirstVariation
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.MinJoinDistanceFTC

/-! Quantitative radial contraction of actual distances with an integrated cone-law error. -/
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
  [MetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [ConnectedSpace M]



/-- Exact radial parameter on the original canonical minimizing geodesic. -/
theorem dist_center_minJoin_eq (g : SmoothRiemannianMetric I M) (hg : IsMetricNorm g)
    (o x : M) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    dist o (minJoin g hg o x s) = s * dist o x := by
  have hl := lipschitzWith_minJoin g hg o x
  have h₀ := hl.dist_le_mul 0 s
  have h₁ := hl.dist_le_mul s 1
  simp only [minJoin_zero, coe_nndist, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hs.1] at h₀
  simp only [minJoin_one, coe_nndist, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2),
    neg_sub] at h₁
  linarith [dist_triangle o (minJoin g hg o x s) x]

/-- Squared distances to any fixed test point obey the integrated quadratic cone law
up to the Hessian, gradient, and height errors of the smooth radial approximation. -/
theorem enorm_minJoin_quadratic_distance_error_le (g : SmoothRiemannianMetric I M)
    (hg : IsMetricNorm g) {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (o x y : M) (hox : o ≠ x)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (hpath : ∀ s ∈ Icc a 1, MapsTo (minJoin g hg y (minJoin g hg o x s)) (Icc 0 1) U) :
    let σ := minJoin g hg o x
    let F := fun z : M => dist o z ^ 2
    let W := fun z => gradFun g f z - gradFun g F z
    let T := fun z => hessTensorAt g f z - (2 : ℝ) • metricTensor0S g z
    ‖dist y (σ a) ^ 2 - (a * dist y x ^ 2 + (a^2-a)*dist o x ^ 2 +
      (1-a)*dist o y ^ 2)‖ₑ ≤ ENNReal.ofReal a⁻¹ * ∫⁻ s in Icc a 1,
        (riemannianEDist I y (σ s)) ^ 2 * (∫⁻ u in Icc (0 : ℝ) 1,
          ENNReal.ofReal (Real.sqrt (normSq0S g (minJoin g hg y (σ s) u) 2
            (T (minJoin g hg y (σ s) u))))) +
        ENNReal.ofReal (dist y (σ s) * Real.sqrt (g.inner (σ s) (W (σ s)) (W (σ s)))) +
        ‖f (σ s) - F (σ s)‖ₑ + ‖f y - F y‖ₑ := by
  intro σ F W T
  let d := fun s => dist y (σ s)
  have hA : AbsolutelyContinuousOnInterval d a 1 :=
    ((LipschitzWith.dist_right y).comp (lipschitzWith_minJoin g hg o x)).lipschitzOnWith
      |>.absolutelyContinuousOnInterval
  have H := enorm_quadratic_dilation_error_le ha ha' hA (dist o x ^ 2) (dist o y ^ 2)
  have hone : d 1 = dist y x := congrArg (dist y) (minJoin_one g hg o x)
  rw [hone] at H
  apply H.trans
  apply mul_le_mul' le_rfl
  apply lintegral_mono_ae
  have hI : ∀ᵐ s : ℝ ∂(volume.restrict (Icc a 1)), s < 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (volume.ae_ne 1)]
      with s hs hn
    exact lt_of_le_of_ne hs.2 hn
  filter_upwards [ae_restrict_mem measurableSet_Icc, hI, ae_restrict_of_ae hA.ae_differentiableAt]
    with s hs hs1 hds
  have hsd : DifferentiableAt ℝ d s := hds (by rwa [uIcc_of_le ha'])
  have hsm : s ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_le hs.1, hs1⟩
  have hdist (p q : M) : (riemannianEDist I p q).toReal = dist p q := by
    rw [← IsRiemannianManifold.out (I := I), edist_dist, ENNReal.toReal_ofReal dist_nonneg]
  have hgr := gradFun_sqDist_minJoin g hg o x hox hsm
  dsimp only at hgr
  simp only [hdist] at hgr
  change gradFun g F (σ s) = (2 * s) • mfderiv 𝓘(ℝ, ℝ) I σ s 1 at hgr
  have hσ : ContMDiff 𝓘(ℝ, ℝ) I ∞ σ :=
    intrinsicGeodesic_contMDiff g hg o (minimizingVec g hg o x)
  have hv := enorm_distance_deriv_sub_quadratic_le g hg hU hf
    (x := y) (σ := σ) (t := s) ((hσ.of_le (by simp)).contMDiffAt)
    (by simpa only [hdist] using hsd) (hpath s hs) (2*s)
  dsimp only at hv
  simp only [hdist] at hv
  rw [← hgr] at hv
  have hswap : g.inner (σ s) (gradFun g F (σ s) - gradFun g f (σ s))
      (gradFun g F (σ s) - gradFun g f (σ s)) = g.inner (σ s) (W (σ s)) (W (σ s)) := by
    simp only [W, map_sub, sub_apply]
    ring
  rw [hswap] at hv
  have hbase : F (σ s) = s^2 * dist o x ^ 2 := by
    dsimp only [F, σ]
    rw [dist_center_minJoin_eq g hg o x ⟨hsm.1.le, hs.2⟩, mul_pow]
  let P := 2*s*(d s * deriv d s)
  have hid : P - (d s ^ 2 + s^2 * dist o x ^ 2 - dist o y ^ 2) =
      (P - (f (σ s) - f y + d s ^ 2) + (f (σ s) - F (σ s))) - (f y - F y) := by
    rw [hbase]
    dsimp only [F]
    ring
  change ‖P - _‖ₑ ≤ _
  rw [hid]
  exact enorm_sub_le.trans (add_le_add_left
    ((enorm_add_le _ _).trans (add_le_add_left hv _)) _)

end DifferentialGeometry
