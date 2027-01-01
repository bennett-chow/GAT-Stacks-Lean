/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Comparison.ConvexBoundarySupport
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian
import DifferentialGeometry.Geometry.Comparison.Hessian.AlongGeodesic
import DifferentialGeometry.Geometry.Curvature.ConformalCircle
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Geodesics at the boundary of a totally convex set -/
set_option autoImplicit false
noncomputable section
open Set InnerProductSpace Bundle Manifold Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Topology
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Calculus
namespace RicciFlow.VolumeDichotomy

private theorem strict_max_of_second_derivative_neg
    {F : ℝ → ℝ} (hF : Differentiable ℝ F)
    (hzero : deriv F 0 = 0) (hsecond : deriv (deriv F) 0 < 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), t ≠ 0 → F t < F 0 := by
  have hs := eventually_nhdsWithin_sign_eq_of_deriv_neg hsecond hzero
  obtain ⟨ε, hε, hsign⟩ := Metric.eventually_nhds_iff.mp hs
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht hne
  have htε : |t| < ε := by simpa [Real.dist_eq] using ht
  rcases lt_or_gt_of_ne hne with htneg | htpos
  · obtain ⟨s, hs, heq⟩ := exists_deriv_eq_slope F htneg hF.continuous.continuousOn
      hF.differentiableOn
    have hsε : dist s 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_neg hs.2]
      have htε' : -t < ε := by rwa [abs_of_neg htneg] at htε
      linarith [hs.1]
    have hspos : 0 < deriv F s := by
      have h := hsign hsε
      rw [zero_sub, sign_pos (neg_pos.mpr hs.2)] at h
      exact sign_eq_one_iff.mp h
    have hdiff : 0 < F 0 - F t :=
      (div_pos_iff_of_pos_right (by linarith : 0 < 0 - t)).mp (heq ▸ hspos)
    linarith
  · obtain ⟨s, hs, heq⟩ := exists_deriv_eq_slope F htpos hF.continuous.continuousOn
      hF.differentiableOn
    have hsε : dist s 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
      have htε' : t < ε := by rwa [abs_of_pos htpos] at htε
      linarith [hs.2]
    have hsneg : deriv F s < 0 := by
      have h := hsign hsε
      rw [zero_sub, sign_neg (neg_lt_zero.mpr hs.1)] at h
      exact sign_eq_neg_one_iff.mp h
    have hdiff : F t - F 0 < 0 := by
      have he := (eq_div_iff (by linarith : t - 0 ≠ 0)).mp heq
      have hm := mul_neg_of_neg_of_pos hsneg (by linarith : 0 < t - 0)
      linarith
    linarith

section CompatibleCompleteMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

private theorem maximal_slice_eq_interior
    {g : SmoothRiemannianMetric I M} (hmetric : IsMetricNorm g)
    {C : Set M} (hC : IsTotallyConvex g C) (hne : (interior C).Nonempty) :
    maxSliceLocus I C = interior C := by
  have hdim : maxSliceDim I C = Module.finrank ℝ E :=
    le_antisymm (maxSliceDim_le (I := I) C)
      (le_maxSliceDim (I := I)
        ⟨interior C, hne, interior_subset, IsEmbeddedSlice.of_isOpen isOpen_interior⟩)
  apply Subset.antisymm
  · have hs := isEmbeddedSlice_maxSliceLocus hmetric hC
    rw [hdim] at hs
    exact hs.isOpen.subset_interior_iff.mpr maxSliceLocus_subset
  · intro x hx
    refine ⟨interior C, hx, interior_subset, ?_⟩
    rw [hdim]
    exact IsEmbeddedSlice.of_isOpen isOpen_interior

/-- A geodesic through the boundary of a totally convex set cannot lie in
its interior on both punctured sides of the boundary point. -/
theorem intrinsicGeodesic_not_enter_interior_both_sides
    (g : SmoothRiemannianMetric I M) (hmetric : IsMetricNorm g)
    {C : Set M} (hC : IsTotallyConvex g C) (hCclosed : IsClosed C)
    {x : M} (hx : x ∈ frontier C)
    (v : TangentSpace I x) :
    ¬ (∀ᶠ t in 𝓝 (0 : ℝ), t ≠ 0 →
      intrinsicGeodesic g hmetric x v t ∈ interior C) := by
  intro henter
  have hforward : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      intrinsicGeodesic g hmetric x v t ∈ interior C := by
    filter_upwards [henter.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht htpos
    exact ht (ne_of_gt htpos)
  obtain ⟨t, ht⟩ := hforward.exists
  have heq := maximal_slice_eq_interior hmetric hC ⟨_, ht⟩
  have hback : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      intrinsicGeodesic g hmetric x v (-t) ∈ maxSliceLocus I C := by
    have hneg : Tendsto (fun t : ℝ => -t) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa only [neg_zero] using continuous_neg.tendsto (0 : ℝ)
    have hn := hneg.eventually henter
    filter_upwards [hn.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht htpos
    rw [heq]
    exact ht (neg_ne_zero.mpr (ne_of_gt htpos))
  have hxC : x ∈ C := hCclosed.closure_subset hx.1
  have hxrel : x ∈ relBoundary I C := ⟨hxC, by rw [heq]; exact hx.2⟩
  have hnot := eventually_not_mem_maxSliceLocus_of_back hmetric hC hxrel hback
  obtain ⟨s, hs, hsn⟩ := (hforward.and hnot).exists
  exact hsn (heq.symm ▸ hs)

/-- At the boundary of a closed totally convex smooth sublevel, the actual
covariant Hessian of its defining function is nonnegative on tangent vectors.
The proof uses complete intrinsic geodesics and their second derivatives. -/
theorem covariantHessian_nonneg_tangent_of_totallyConvex_sublevel
    (g : SmoothRiemannianMetric I M) (hmetric : IsMetricNorm g)
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) {c : ℝ}
    (hconvex : IsTotallyConvex g {p | ψ p ≤ c})
    {x : M} (hx : x ∈ frontier {p | ψ p ≤ c}) (hlevel : ψ x = c)
    (v : TangentSpace I x) (htangent : mvfderiv (I := I) ψ x v = 0) :
    0 ≤ abstractHessian g ψ x v v := by
  by_contra hn
  have hnegative : abstractHessian g ψ x v v < 0 := lt_of_not_ge hn
  let η := intrinsicGeodesic g hmetric x v
  have hη : ContMDiff 𝓘(ℝ, ℝ) I ∞ η := intrinsicGeodesic_contMDiff g hmetric x v
  have hgeo : IsGeodesic g η := intrinsicGeodesic_isGeodesic g hmetric x v
  have hηzero : η 0 = x := intrinsicGeodesic_zero g hmetric x v
  have hv : (mfderiv 𝓘(ℝ, ℝ) I η 0 (1 : ℝ) : E) = (v : E) :=
    intrinsicGeodesic_mfderiv_zero g hmetric x v
  have hd := deriv_comp_mfderiv_along I ψ η 0
    (hψ.contMDiffAt.mdifferentiableAt (by simp))
    (hη.contMDiffAt.mdifferentiableAt (by simp))
  change deriv (fun t => ψ (η t)) 0 =
    mvfderiv (I := I) ψ (η 0) (mfderiv 𝓘(ℝ, ℝ) I η 0 (1 : ℝ) : E) at hd
  rw [hv] at hd
  erw [hηzero] at hd
  rw [htangent] at hd
  have hd2 := deriv2_comp_geo_on g isOpen_univ hψ.contMDiffOn hη hgeo
    (t := 0) (mem_univ (η 0))
  change deriv (deriv (ψ ∘ η)) 0 = hessFun g ψ (η 0)
    (mfderiv 𝓘(ℝ, ℝ) I η 0 (1 : ℝ) : E)
    (mfderiv 𝓘(ℝ, ℝ) I η 0 (1 : ℝ) : E) at hd2
  rw [hv] at hd2
  erw [hηzero] at hd2
  rw [hessFun_eq_abstract g hψ] at hd2
  have hsecond : deriv (deriv (ψ ∘ η)) 0 < 0 := hd2.trans_lt hnegative
  have hF : Differentiable ℝ (ψ ∘ η) :=
    (hψ.comp hη).contDiff.differentiable (by simp)
  have hstrict := strict_max_of_second_derivative_neg hF hd hsecond
  have hopen : IsOpen {p : M | ψ p < c} := isOpen_lt hψ.continuous continuous_const
  have hsub : {p : M | ψ p < c} ⊆ interior {p : M | ψ p ≤ c} :=
    hopen.subset_interior_iff.mpr (by
      intro p hp
      exact (le_of_lt hp : ψ p ≤ c))
  apply intrinsicGeodesic_not_enter_interior_both_sides g hmetric hconvex
    (isClosed_le hψ.continuous continuous_const) hx v
  filter_upwards [hstrict] with t ht hne
  apply hsub
  have h := ht hne
  change ψ (η t) < c
  simpa only [Function.comp_apply, hηzero, hlevel] using h

end CompatibleCompleteMetric

attribute [local instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- The norm-square Hessian on the Euclidean unit-circle tangent, in the
actual conformal metric and scalar normalization. -/
theorem conformal_normSq_tangent_hessian
    {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) {z : ℂ} (hz : ‖z‖ = 1) :
    abstractHessian (conformalEuclideanMetric f hf) (fun w : ℂ => ‖w‖ ^ 2)
      z (Complex.I * z) (Complex.I * z) = 2 * (1 + fderiv ℝ f z z) := by
  let v : ℂ := Complex.I * z
  let ρ : ℂ → ℝ := fun w => ‖w‖ ^ 2
  have hρ : ContDiff ℝ ∞ ρ := contDiff_norm_sq ℝ
  have hθ : MDiffAtCotangent (mvfderiv (I := 𝓘(ℝ, ℂ)) ρ) z :=
    ((cotangentCov_mvfderiv_smooth hρ.contMDiff) z).mdifferentiableAt (by simp)
  have hYmd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (fun w => (⟨w, v⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ)) z := by
    rw [mdifferentiableAt_totalSpace]
    refine ⟨mdifferentiableAt_id, ?_⟩
    convert! (differentiableAt_const v).mdifferentiableAt with w
    simp
  have hp := cotangentCov_dualPairing (LeviCivita (conformalEuclideanMetric f hf))
    hθ hYmd v
  have hp' : fderiv ℝ (fun w => fderiv ℝ ρ w v) z v =
      abstractHessian (conformalEuclideanMetric f hf) ρ z v v +
        fderiv ℝ ρ z (LeviCivita (conformalEuclideanMetric f hf) (fun _ => v) z v) := by
    simpa only [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
      NormedSpace.fromTangentSpace, ContinuousLinearEquiv.refl_apply] using! hp
  have hlinear : (fun w => fderiv ℝ ρ w v) =
      (fun w => ((2 : ℝ) • innerSL ℝ v : ℂ →L[ℝ] ℝ) w) := by
    funext w
    simp [ρ, real_inner_comm, two_smul]
  have hleft : fderiv ℝ (fun w => fderiv ℝ ρ w v) z v = 2 * inner ℝ v v := by
    rw [hlinear]
    change (fderiv ℝ ((2 : ℝ) • innerSL ℝ v : ℂ →L[ℝ] ℝ) z) v = _
    rw [ContinuousLinearMap.fderiv]
    rfl
  rw [hleft] at hp'
  have hnorm : inner ℝ v v = 1 := by
    rw [real_inner_self_eq_norm_sq]
    simp [v, hz]
  have horth : inner ℝ z v = 0 := by
    simp [v, Complex.inner, Complex.mul_re, Complex.mul_im, mul_comm]
  have hcorrection : inner ℝ z (conformalEuclideanCorrection f z v v) =
      -fderiv ℝ f z z := by
    unfold conformalEuclideanCorrection
    simp only [inner_sub_right, inner_add_right, real_inner_smul_right,
      horth, hnorm, inner_gradient_right]
    simp
  have hconn : (LeviCivita (conformalEuclideanMetric f hf) (fun _ => v) z v : ℂ) =
      conformalEuclideanCorrection f z v v := by
    erw [leviCivita_conformalEuclidean hf (differentiableAt_const v)]
    simp
    rfl
  rw [hconn] at hp'
  have hdρ : fderiv ℝ ρ z (conformalEuclideanCorrection f z v v) =
      -2 * fderiv ℝ f z z := by
    simp only [ρ, fderiv_norm_sq_apply, two_smul]
    change inner ℝ z (conformalEuclideanCorrection f z v v) +
      inner ℝ z (conformalEuclideanCorrection f z v v) = _
    rw [hcorrection]
    ring
  erw [hnorm, hdρ] at hp'
  change abstractHessian (conformalEuclideanMetric f hf) ρ z v v = _
  linarith

/-- Only the single tangent Hessian value of the fixed norm-square
function is needed for the signed curvature of a conformal unit circle. -/
theorem conformalCircleGeodesicCurvature_nonneg_of_normSq_tangent_hessian
    {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) {z : ℂ} (hz : ‖z‖ = 1)
    (hH : 0 ≤ abstractHessian (conformalEuclideanMetric f hf)
      (fun w : ℂ => ‖w‖ ^ 2) z (Complex.I * z) (Complex.I * z)) :
    0 ≤ conformalCircleGeodesicCurvature f hf z := by
  rw [conformal_normSq_tangent_hessian hf hz] at hH
  rw [conformalCircleGeodesicCurvature_eq hf hz]
  exact mul_nonneg (Real.exp_pos _).le (by linarith)

end RicciFlow.VolumeDichotomy
