import Continuation.DiracFirstCoefficient.WeightedSource
import Continuation.DiracHigherAmplitude.IntrinsicIntegral

/-! The first actual radial coefficient for a density-weighted parallel germ. -/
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
private local instance spinorComplexSpace (x : M) : NormedSpace ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℂ S)
private local instance spinorTower (x : M) : IsScalarTower ℝ ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsScalarTower ℝ ℂ S)
private local instance spinorBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
private local instance spinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance spinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

/-- The original first radial integral is scalar at the center when its source is the
actual heat operator on the same normalized density-weighted parallel germ. -/
theorem spinorRadialTransportIntegral_zero_diag_of_density_parallel_germ :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (p : M) {U : Set (TangentSpace I p)}, IsNormalDomain I M p U →
    ∀ {W : Set M}, IsOpen W → p ∈ W →
    ∀ R : ∀ y, s.spinorCore.Fiber p →L[ℂ] s.spinorCore.Fiber y,
      R p = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber p) →
      (∀ u : s.spinorCore.Fiber p, ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
        (fun y => (⟨y, R y u⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) W) →
      (∀ y ∈ W, ∀ u : s.spinorCore.Fiber p,
        s.spinConnection (fun z => R z u) y (mgradient I (normalPhase p U) y) = 0) →
    ∀ J : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) 2 J p → J p = 1 →
    ∀ B F : ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2,
      (∀ᶠ y in 𝓝 p, B (p, y) = (Real.sqrt (J y))⁻¹ • R y) →
      (∀ u : s.spinorCore.Fiber p, F (p, p) u =
        rawBundleConnLap s.metric s.spinConnection (fun y => B (p, y) u) p -
          s.spinCurvatureEndomorphism p (B (p, p) u)) →
    ∀ ρ : ℝ, IsNormalDomain I M p (Metric.ball 0 (8 * ρ)) →
      SpinSpinCCompatibility.spinorRadialTransportIntegral s ρ 0 B F (p, p) =
        (laplaceBeltrami I (fun y => (Real.sqrt (J y))⁻¹) p -
          s.metric.scalarCurvature p / 4) • ContinuousLinearMap.id ℂ (s.spinorCore.Fiber p) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro p U hU W hW hpW R hR₀ hR hpar J hJ hJ₀ B F hB hF ρ hn
  have hpos : 0 < J p := by rw [hJ₀]; norm_num
  have hw : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun y => (Real.sqrt (J y))⁻¹) p :=
    ((Real.contDiffAt_sqrt hpos.ne').contMDiffAt.comp p hJ).inv₀
      (Real.sqrt_pos.mpr hpos).ne'
  have hB₀ : B (p, p) = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber p) := by
    rw [hB.self_of_nhds, hJ₀, Real.sqrt_one, inv_one, one_smul, hR₀]
  rw [SpinSpinCCompatibility.spinorRadialTransportIntegral_diag s ρ 0 B F p hB₀ hn]
  simp only [Nat.zero_add, Nat.cast_one, inv_one, one_smul]
  apply ContinuousLinearMap.ext
  intro u
  rw [hF u, s.spinor_weighted_parallel_germ_source_center p hU hW hpW R hR₀ hR hpar
    (fun y => (Real.sqrt (J y))⁻¹) hw (fun y => B (p, y)) hB u]
  rw [hJ₀, Real.sqrt_one, inv_one, mul_one]
  rfl

end Smoothability.TangentSpinLift
