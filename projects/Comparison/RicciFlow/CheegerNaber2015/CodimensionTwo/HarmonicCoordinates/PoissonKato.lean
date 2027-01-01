import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.RegularizedSqrt
import RicciFlow.CheegerNaber2015.RegularityScale.Interior.BochnerEstimate
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.LocalBochnerSubsolution

/-! The local Kato inequality for the gradient of an inhomogeneous Poisson solution. -/

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Geometry.Riemannian.VolumeComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem normGradSqFun_germ (g : SmoothRiemannianMetric I M) {u f : M → ℝ}
    {x : M} (h : u =ᶠ[𝓝 x] f) : normGradSqFun g u =ᶠ[𝓝 x] normGradSqFun g f := by
  filter_upwards [h.eventuallyEq_nhds] with y hy
  have he : gradFun g u y = gradFun g f y := by
    simp only [gradFun_def]; rw [hy.mfderiv_eq]; rfl
  simp only [normGradSqFun_def, he]

omit [SigmaCompactSpace M] in
private theorem regularized_gradient_poisson [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) {u F : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) {x : M}
    (hF : (laplacian (LeviCivita g) g u) =ᶠ[𝓝 x] F)
    {K B s : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B) (hs : 0 < s)
    (hRic : ∀ v, -K * g.inner x v v ≤ ricciTensor g x v v)
    (hgradF : Real.sqrt (normGradSqFun g F x) ≤ B) :
    let q := fun y => Real.sqrt (s ^ 2 + normGradSqFun g u y);
    (-(K + B / s) * q x ≤ laplacian (LeviCivita g) g q x) := by
  intro q
  let e := normGradSqFun g u
  let A := normSq0S g x 2 (hessTensorAt g u x)
  have hA : 0 ≤ A := normSq0S_nonneg g x 2 _
  have hE : 0 ≤ e x := normGradSqFun_nonneg g u x
  have hgrad := sqrt_inner_gradFun_pairing_le_of_contMDiffOn g isOpen_univ (mem_univ x)
    hu.contMDiffOn hu.contMDiffOn
  change Real.sqrt (normGradSqFun g e x) ≤
    Real.sqrt A * Real.sqrt (e x) + Real.sqrt A * Real.sqrt (e x) at hgrad
  have hds : normGradSqFun g e x ≤ 4 * A * e x := by
    have hh := mul_self_le_mul_self (Real.sqrt_nonneg _) hgrad
    rw [← pow_two, Real.sq_sqrt (normGradSqFun_nonneg g e x)] at hh
    calc
      _ ≤ _ := hh
      _ = 4 * (Real.sqrt A) ^ 2 * (Real.sqrt (e x)) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hA, Real.sq_sqrt hE]
  have hg : gradFun g (ΔG g ⟨u, hu⟩) x = gradFun g F x := by
    have he : (ΔG g ⟨u, hu⟩) =ᶠ[𝓝 x] F := by
      filter_upwards [hF] with y hy
      rwa [← laplacian_levi_eq g hu]
    simp only [gradFun_def]; rw [he.mfderiv_eq]; rfl
  have hinner := g.abs_metric_inner_le_sqrt_metric_quadratic x (gradFun g u x) (gradFun g F x)
  change |g.inner x _ _| ≤ Real.sqrt (e x) * Real.sqrt (normGradSqFun g F x) at hinner
  have hB' := (abs_le.mp (hinner.trans (mul_le_mul_of_nonneg_left hgradF (Real.sqrt_nonneg _)))).1
  have hbo := bochner_pointwise_concrete_metric g hu x
  rw [hg, ← hessTensorAt_normSq_eq_chartHessFrobeniusSq g hu x,
    ← laplacian_levi_eq g (normGradSqFun_contMDiff g hu)] at hbo
  have hcurv := hRic (gradFun g u x)
  change -K * e x ≤ _ at hcurv
  have hΔ : 2 * A - 2 * (K * Real.sqrt (e x) + B) * Real.sqrt (e x) ≤
      laplacian (LeviCivita g) g e x := by
    change laplacian (LeviCivita g) g e x = 2 * A + 2 * _ + 2 * _ at hbo
    nlinarith only [hbo, hcurv, hB', congrArg (fun z : ℝ => K * z) (Real.sq_sqrt hE)]
  have haux := laplacian_sqrt_pos_add_ge_of_sqrt_energy_bound g (normGradSqFun_contMDiff g hu)
    (normGradSqFun_nonneg g u) hA (add_nonneg (mul_nonneg hK (Real.sqrt_nonneg _)) hB)
    (sq_pos_of_pos hs) hΔ hds
  have heq : Real.sqrt (e x) ≤ q x := Real.sqrt_le_sqrt (by dsimp [e]; linarith [sq_nonneg s])
  have hs' : s ≤ q x := by
    change s ≤ Real.sqrt (s ^ 2 + e x)
    exact (Real.le_sqrt_of_sq_le (by linarith))
  have h1 := mul_le_mul_of_nonneg_left heq hK
  have h2 := mul_le_mul_of_nonneg_left hs' (div_nonneg hB hs.le)
  rw [div_mul_cancel₀ B hs.ne'] at h2
  apply le_trans _ haux
  change -(K + B / s) * q x ≤ -(K * Real.sqrt (e x) + B)
  linarith

omit [SigmaCompactSpace M] in
/-- A smooth Poisson solution on an open set satisfies the regularized gradient
inequality with the Ricci lower bound and the gradient bound for its actual forcing.
Critical points of the solution are included. -/
theorem laplacian_regularized_gradient_ge_of_local_poisson [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) {U : Set M} (hU : IsOpen U) {u F : M → ℝ}
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U)
    (hF : ∀ x ∈ U, laplacian (LeviCivita g) g u x = F x)
    {K B s : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B) (hs : 0 < s)
    (hRic : ricciBoundedBelowOn g U (-K)) (hgradF : ∀ x ∈ U, Real.sqrt (normGradSqFun g F x) ≤ B)
    {x : M} (hx : x ∈ U) :
    let q := fun y => Real.sqrt (s ^ 2 + normGradSqFun g u y);
    (-(K + B / s) * q x ≤ laplacian (LeviCivita g) g q x) := by
  obtain ⟨f, hf, hfu⟩ := exists_smooth_germ hU hx hu
  have hforce : (laplacian (LeviCivita g) g f) =ᶠ[𝓝 x] F := by
    filter_upwards [hfu.eventuallyEq_nhds, hU.mem_nhds hx] with y hy hyU
    rw [laplacian_congr_of_eventuallyEq (LeviCivita g) g hf.contMDiffAt
      (hu.contMDiffAt (hU.mem_nhds hyU)) hy, hF y hyU]
  have hh := regularized_gradient_poisson g hf hforce hK hB hs (hRic x hx) (hgradF x hx)
  have he := normGradSqFun_germ g hfu
  have hq : (fun y => Real.sqrt (s ^ 2 + normGradSqFun g f y)) =ᶠ[𝓝 x]
      (fun y => Real.sqrt (s ^ 2 + normGradSqFun g u y)) := by
    filter_upwards [he] with y hy
    rw [hy]
  have hsm := (contMDiff_sqrt_pos_add (normGradSqFun g f) (normGradSqFun_contMDiff g hf)
    (normGradSqFun_nonneg g f) (sq_pos_of_pos hs)).contMDiffAt (x := x)
  have hlap := laplacian_congr_of_eventuallyEq (LeviCivita g) g hsm
    (hsm.congr_of_eventuallyEq hq.symm) hq
  dsimp only at hh ⊢
  rw [hq.eq_of_nhds, hlap] at hh
  exact hh

end DifferentialGeometry
