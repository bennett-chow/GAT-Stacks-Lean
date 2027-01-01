import Continuation.DiracNormalLaplacian.ParallelCenter
import Continuation.DiracLaplacianProduct.Product
import Continuation.DiracLocalOperator.Locality
import Continuation.DiracCurvatureContraction.NativeScalar

/-! The original scalar-weighted radial transport under the actual Dirac heat operator. -/
noncomputable section
open Bundle Filter Set IndexTheory.Index TauCeti.Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (s : TangentSpinLift I M)
private local instance spinorNorm (x : M) : NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
private local instance spinorSpace (x : M) : NormedSpace ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℝ S)
private local instance spinorBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
private local instance spinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance spinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
private local instance smoothConnection :
    CovariantDerivative.ContMDiffCovariantDerivative s.spinConnection ∞ :=
  s.spinConnection_contMDiff

/-- The original scalar-weighted radial transport has the actual scalar Laplacian as
its center raw connection Laplacian. A coefficient with that same germ has the same value. -/
theorem spinor_weighted_parallel_germ_laplacian_center :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (p : M) {U : Set (TangentSpace I p)}, IsNormalDomain I M p U →
    ∀ {W : Set M}, IsOpen W → p ∈ W →
    ∀ R : ∀ y, s.spinorCore.Fiber p →L[ℂ] s.spinorCore.Fiber y,
      R p = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber p) →
      (∀ u : s.spinorCore.Fiber p, ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
        (fun y => (⟨y, R y u⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) W) →
      (∀ y ∈ W, ∀ u : s.spinorCore.Fiber p,
        s.spinConnection (fun z => R z u) y (mgradient I (normalPhase p U) y) = 0) →
    ∀ w : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) 2 w p →
    ∀ B : ∀ y, s.spinorCore.Fiber p →L[ℂ] s.spinorCore.Fiber y,
      (∀ᶠ y in 𝓝 p, B y = w y • R y) →
      ∀ u : s.spinorCore.Fiber p,
        rawBundleConnLap s.metric s.spinConnection (fun y => B y u) p =
          laplaceBeltrami I w p • u := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro p U hU W hW hpW R hR₀ hR hpar w hw B hB u
  obtain ⟨hfirst, hlap⟩ := s.spinor_radial_transport_center_derivative_laplacian
    p hU hW hpW R hR₀ hR hpar
  have hRu : ContMDiffAt I (I.prod 𝓘(ℝ, S)) 2
      (fun y => (⟨y, R y u⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) p :=
    ((hR u).contMDiffAt (hW.mem_nhds hpW)).of_le (by simp)
  have heq : ∀ᶠ y in 𝓝 p, w y • R y u = B y u := by
    filter_upwards [hB] with y hy
    rw [hy]
    rfl
  rw [← SpinSpinCCompatibility.originalRawConnectionLaplacian_congr_of_eventuallyEq s
    (fun y => w y • R y u) (fun y => B y u) p (hw.smul_section hRu) heq]
  rw [rawBundleConnLap_smul s.metric s.spinConnection hw hRu,
    hlap u, hfirst u, zero_apply, smul_zero, smul_zero, zero_add, zero_add, hR₀]
  rfl

/-- For the original operator `rawBundleConnLap - spinCurvatureEndomorphism`, the center
source of the same weighted parallel germ is scalar with the original curvature sign. -/
theorem spinor_weighted_parallel_germ_source_center :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (p : M) {U : Set (TangentSpace I p)}, IsNormalDomain I M p U →
    ∀ {W : Set M}, IsOpen W → p ∈ W →
    ∀ R : ∀ y, s.spinorCore.Fiber p →L[ℂ] s.spinorCore.Fiber y,
      R p = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber p) →
      (∀ u : s.spinorCore.Fiber p, ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
        (fun y => (⟨y, R y u⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) W) →
      (∀ y ∈ W, ∀ u : s.spinorCore.Fiber p,
        s.spinConnection (fun z => R z u) y (mgradient I (normalPhase p U) y) = 0) →
    ∀ w : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) 2 w p →
    ∀ B : ∀ y, s.spinorCore.Fiber p →L[ℂ] s.spinorCore.Fiber y,
      (∀ᶠ y in 𝓝 p, B y = w y • R y) →
      ∀ u : s.spinorCore.Fiber p,
        rawBundleConnLap s.metric s.spinConnection (fun y => B y u) p -
          s.spinCurvatureEndomorphism p (B p u) =
            (laplaceBeltrami I w p - s.metric.scalarCurvature p / 4 * w p) • u := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro p U hU W hW hpW R hR₀ hR hpar w hw B hB u
  rw [s.spinor_weighted_parallel_germ_laplacian_center p hU hW hpW R hR₀ hR hpar w hw B hB u,
    s.spinCurvatureEndomorphism_eq_scalarCurvature p, hB.self_of_nhds, hR₀]
  change laplaceBeltrami I w p • u - (s.metric.scalarCurvature p / 4) • (w p • u) = _
  rw [smul_smul, sub_smul]

end Smoothability.TangentSpinLift
