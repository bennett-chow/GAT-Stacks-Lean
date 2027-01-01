/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.BusemannSupportCurvature
import DifferentialGeometry.Geometry.Comparison.Busemann.Support.SmoothDistanceLaplacian

/-! # Strict comparison at the endpoint of a long surface geodesic

A fixed neighborhood of the endpoint contributes a definite positive
curvature term to the second variation, even as the other endpoint escapes
to infinity. Applied to a coray this gives a smooth lower support of strictly
positive Laplacian for the Busemann function.
-/
noncomputable section
open Bundle Filter Manifold Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.HopfRinow
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Variation DifferentialGeometry.Geometry.Topology
open scoped Manifold ContDiff ENNReal NNReal Topology
namespace RicciFlow.VolumeDichotomy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- On a nonnegatively curved surface, strictly positive curvature at `p`
makes the Laplacian at `p` of every sufficiently distant smooth distance
function strictly negative. The radius can depend on `p`. -/
theorem surface_laplacian_dist_neg_of_far
    (g : SmoothRiemannianMetric I M) (hm : IsMetricNorm g)
    (hdim : Module.finrank ℝ E = 2) (hnonneg : ∀ x, 0 ≤ metricScalarAt g x)
    (p : M) (hp : 0 < metricScalarAt g p) :
    ∃ R : ℝ, 0 < R ∧ ∀ q : M, R < dist q p →
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (dist q) p →
      laplacian (LeviCivita g) g (dist q) p < 0 := by
  let κ := metricScalarAt g p / 4
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hnear : ∀ᶠ y in 𝓝 p, 2 * κ < metricScalarAt g y :=
    (metricScalar_smooth g).continuous.continuousAt.eventually
      (Ioi_mem_nhds (by dsimp [κ]; linarith : 2 * κ < metricScalarAt g p))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  let a := r / 2
  have ha : 0 < a := half_pos hr
  let R := 4 * a + 2 * (4 / (κ * a))
  refine ⟨R, by dsimp [R]; positivity, ?_⟩
  intro q hfar hd
  have hdist (y z : M) : (riemannianEDist I y z).toReal = dist y z := by
    rw [← IsRiemannianManifold.out (I := I), edist_dist, ENNReal.toReal_ofReal dist_nonneg]
  have hfin : riemannianEDist I q p ≠ ⊤ := by
    rw [← IsRiemannianManifold.out (I := I)]
    exact edist_ne_top _ _
  obtain ⟨v, hexp, hlen⟩ := minExp_of_ne_top (I := I) g hm q p hfin
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨tail⟩ := exists_calabiTail g hm v hexp (hlen.trans (hdist q p))
    (hR.trans hfar) (hdist q p).symm
  let L := tail.terminalLength
  let u := L⁻¹ • tail.endpointVector
  let γ := intrinsicGeodesic g hm tail.splitPoint u
  have hL : 0 < L := tail.terminalLength_pos
  have hlen' : dist q p / 2 ≤ L := tail.half_le_terminalLength
  have hκa : 0 < κ * a := mul_pos hκ ha
  have haL : 2 * a ≤ L := by dsimp [R] at hfar; linarith [div_pos (by norm_num : (0 : ℝ) < 4) hκa]
  have hlong : 4 / (κ * a) < L := by dsimp [R] at hfar; linarith
  have hprod : 4 < κ * a * L := by
    simpa only [mul_comm L] using (div_lt_iff₀ hκa).mp hlong
  have hend : γ L = p := tail.intrinsicGeodesic_normalized_tangent_ell
  have hunit : g.inner tail.splitPoint u u = 1 := tail.inner_normalized_tangent
  have hspeed (t : ℝ) :
      g.inner (γ t) (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t) = 1 :=
    (intrinsicGeodesic_speedSq_eq g hm tail.splitPoint u t).trans hunit
  have hRic (t : ℝ) : ricciTensor g (γ t) (curveVelocity (I := I) γ t)
      (curveVelocity (I := I) γ t) = metricScalarAt g (γ t) / 2 := by
    rw [ricciTensor_eq_half_metricScalarAt_mul_inner_of_finrank_eq_two g hdim, hspeed, mul_one]
  have hsrc : tangentSpaceModelContinuousLinearEquiv (I := I) tail.splitPoint (L • u) ∈
      tail.branch.hom.source := by
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
    exact tail.source_mem
  have hbound := branchRadius_laplacian_neg_of_terminal_ricci_pos g hm hdim tail.splitPoint u
    hL ha haL hκ.le hunit tail.branch hsrc
    (fun _ hη hstart hstop => tail.arcLength_normalized_tangent_le (hdist q p).symm
      hη hstart (hstop.trans hend))
    (fun t _ => (hRic t).symm ▸ div_nonneg (hnonneg _) (by norm_num)) (by
      intro t ht
      rw [hRic]
      have hdt := (lipschitzWith_one_intrinsicGeodesic g hm tail.splitPoint u hunit).dist_le_mul t L
      change dist (γ t) (γ L) ≤ _ at hdt
      rw [hend, NNReal.coe_one, one_mul, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2)] at hdt
      have hmem : γ t ∈ Metric.ball p r := by
        change dist (γ t) p < r
        dsimp [a] at ht
        linarith [ht.1]
      linarith [show 2 * κ < metricScalarAt g (γ t) from hball hmem]) hprod
  change laplacian (LeviCivita g) g (branchRadius g tail.branch) (γ L) < 0 at hbound
  rw [hend] at hbound
  have hge (x : M) (w : TangentSpace I x) : 0 ≤ ricciTensor g x w w := by
    rw [ricciTensor_eq_half_metricScalarAt_mul_inner_of_finrank_eq_two g hdim]
    exact mul_nonneg (div_nonneg (hnonneg _) (by norm_num)) (gInner_self_nonneg g x w)
  obtain ⟨hsmooth, heq, hupper, _, _, _, _⟩ := calabi_support_of_tail g hm 0 le_rfl tail
    (by intro _; dsimp only; intro _ _; simpa using hge _ _)
  have hcomp := laplacian_le_of_smooth_upper_support g hd hsmooth heq.symm
    (by simpa only [hdist] using hupper)
  have huPos : 0 < g.inner tail.splitPoint tail.endpointVector tail.endpointVector := by
    apply Real.sqrt_pos.mp
    rw [tail.endpointVector_norm]
    exact hL
  obtain ⟨U, hU, hpU, hbr⟩ := branchRadius_open (I := I) tail.branch tail.source_mem huPos
  rw [tail.exp_eq] at hpU
  have hdiff : ∀ᶠ y in 𝓝 p, MDifferentiableAt I 𝓘(ℝ, ℝ) (branchRadius g tail.branch) y := by
    filter_upwards [hU.mem_nhds hpU] with y hy
    exact ((hbr y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  rw [laplacian_add_const (I := I) _ g tail.initialLength hdiff
    (gradientFun_mdiffOn (I := I) g hU hbr hpU)] at hcomp
  exact hcomp.trans_lt hbound

/-- Each ray Busemann function has a smooth lower support of positive
Laplacian at every point of positive scalar curvature on the surface. -/
theorem exists_busemann_support_laplacian_pos
    (g : SmoothRiemannianMetric I M) (hm : IsMetricNorm g)
    (hdim : Module.finrank ℝ E = 2) (hnonneg : ∀ x, 0 ≤ metricScalarAt g x)
    (c : ℝ≥0 → M) (hc : Isometry c) (p : M) (hp : 0 < metricScalarAt g p) :
    ∃ φ : M → ℝ, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ContMDiffOn I 𝓘(ℝ, ℝ) ∞ φ U ∧
      (∀ x, φ x ≤ busemann c x) ∧ φ p = busemann c p ∧ 0 < laplacian (LeviCivita g) g φ p := by
  obtain ⟨R, hR, hfar⟩ := surface_laplacian_dist_neg_of_far g hm hdim hnonneg p hp
  obtain ⟨u, hu, hi, _, h⟩ := exists_smooth_intrinsic_coray_support g hm c hc p
  let s := R + 1
  have hs : 0 < s := by dsimp [s]; linarith
  let q := intrinsicGeodesic g hm p u s
  obtain ⟨U, hU, hmem, hsm, hle, he⟩ := h s hs
  refine ⟨_, U, hU, hmem, hsm, hle, he, ?_⟩
  have hd : dist q p = s := by
    have hx := hi.dist_eq (⟨s, hs.le⟩ : ℝ≥0) 0
    change dist (intrinsicGeodesic g hm p u s) (intrinsicGeodesic g hm p u 0) = |s - 0| at hx
    simpa only [q, intrinsicGeodesic_zero, sub_zero, abs_of_pos hs] using hx
  have hreg := contMDiffAt_dist_from_intrinsic_ray g hm p u hu hi s hs
  have hfun : dist q = fun y => dist y q := funext (dist_comm q)
  have hneg := hfar q (by rw [hd]; dsimp [s]; linarith) (by rw [hfun]; exact hreg)
  rw [hfun] at hneg
  rw [laplacian_sub_of_contMDiffAt (I := I) _ g contMDiffAt_const hreg, laplacian_const]
  linarith

end RicciFlow.VolumeDichotomy
