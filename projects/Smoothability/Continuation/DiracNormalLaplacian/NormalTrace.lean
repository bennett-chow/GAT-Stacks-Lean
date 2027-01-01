import Continuation.DiracRawConnection.RawBundleConnectionLaplacian
import Continuation.DiracNormalLaplacian.NormalDerivative
import Continuation.SpinCCompatibility.LeviCivitaCompatibility
import Continuation.SpinCCompatibility.Donor.ConnectionEnergy4
import Smoothability.Topology.TangentSpinorHessian

/-! The original raw Laplacian computed in genuine normal coordinates. -/
noncomputable section
open Bundle Filter Set IndexTheory.Index TauCeti.Manifold
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace Smoothability.SpinSpinCCompatibility
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ
private instance modelFinrankNeZero : NeZero (Module.finrank ℝ E4) := ⟨by simp⟩
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] (s : TangentSpinLift I M)
private local instance spinorAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
private local instance spinorSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
private local instance spinorBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
private local instance spinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance spinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

private local instance smoothConnection :
    CovariantDerivative.ContMDiffCovariantDerivative s.spinConnection ∞ :=
  s.spinConnection_contMDiff

/-- The actual corrected raw Laplacian can be computed along the original normal-coordinate
fields at their center. Only the original section's C² germ is required. -/
theorem spinor_rawLaplacian_eq_normal_trace :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (p : M) {U : Set (TangentSpace I p)}, IsNormalDomain I M p U →
    ∀ σ : ∀ y, s.spinorCore.Fiber y,
      ContMDiffAt I (I.prod 𝓘(ℝ, S)) 2
        (fun y => (⟨y, σ y⟩ : TotalSpace S s.spinorCore.Fiber)) p →
      rawBundleConnLap s.metric s.spinConnection σ p =
        ∑ i : Fin (Module.finrank ℝ E4),
          s.spinConnection (fun y => s.spinConnection σ y
            (normalCoordinateField I M p U (smoothOrthoFrame s.metric p i p) y)) p
              (smoothOrthoFrame s.metric p i p) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro p U hU σ hσ
  have hA : MDifferentiableAt I (I.prod 𝓘(ℝ, E4 →L[ℝ] S))
      (fun y => (⟨y, s.spinConnection σ y⟩ : TotalSpace (E4 →L[ℝ] S)
        (fun y => TangentSpace I y →L[ℝ] s.spinorCore.Fiber y))) p :=
    (s.spinConnection_contMDiff.contMDiffAt (m := 1) hσ (by norm_num)).mdifferentiableAt
      one_ne_zero
  rw [rawBundleConnLap_def]
  apply Finset.sum_congr rfl
  intro i _
  let X := smoothOrthoFrame s.metric p i
  let w := X p
  let Z := normalCoordinateField I M p U w
  have hX : MDifferentiableAt I I.tangent (T% X) p :=
    ((smoothOrthoFrame_smooth s.metric p i) p).mdifferentiableAt (by simp)
  have hZ : MDifferentiableAt I I.tangent (T% Z) p :=
    hU.mdifferentiableAt_normalCoordinateField w hU.self_mem_image
  have hZ₀ : Z p = w := hU.normalCoordinateField_self w
  have hZpar : s.tangentMetricConnection Z p = 0 := by
    rw [originalLeviCivita_eq_donor s Z p hZ,
      LeviCivita_eq_current_on_differentiable s.metric Z p hZ]
    exact hU.leviCivitaConnection_normalCoordinateField_self w
  have hfirst := s.spinConnectionHomAt_apply (s.spinConnection σ) p hA X hX w
  have hsecond := s.spinConnectionHomAt_apply (s.spinConnection σ) p hA Z hZ w
  rw [hZ₀, hZpar, zero_apply, map_zero, sub_zero] at hsecond
  rw [originalLeviCivita_eq_donor s X p hX] at hfirst
  exact hfirst.symm.trans hsecond

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- The actual raw connection Laplacian is the normal-coordinate trace of the genuine
changed-frame derivative at the center. Both frame and inverse are retained literally. -/
theorem spinor_rawLaplacian_eq_gauge_normal_trace :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (p : M) {U : Set (TangentSpace I p)}, IsNormalDomain I M p U →
    ∀ (e : Trivialization S (TotalSpace.proj : TotalSpace S s.spinorCore.Fiber → M))
      [MemTrivializationAtlas e], p ∈ e.baseSet →
    ∀ σ : ∀ y, s.spinorCore.Fiber y,
      ContMDiffAt I (I.prod 𝓘(ℝ, S)) 2
        (fun y => (⟨y, σ y⟩ : TotalSpace S s.spinorCore.Fiber)) p →
    ∀ P : TangentSpace I p → G ≃L[ℝ] S,
      ContDiffAt ℝ 1 (fun y => (P y).toContinuousLinearMap) 0 →
    let f := riemannianExp I M p
    let A := gaugeTransformConnectionForm (chartConnectionForm s.spinConnection e f) P
    let u := fun v => (P v).symm (e.continuousLinearMapAt ℝ (f v) (σ (f v)))
    (P 0).symm (e.continuousLinearMapAt ℝ p
      (rawBundleConnLap s.metric s.spinConnection σ p)) =
        ∑ i : Fin (Module.finrank ℝ E4),
          connectionFormCovDeriv A (connectionFormCovDeriv A u (smoothOrthoFrame s.metric p i p))
            (smoothOrthoFrame s.metric p i p) 0 := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro p U hU e _ he σ hσ P hP
  rw [spinor_rawLaplacian_eq_normal_trace s p hU σ hσ, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact normalChartGauge_covariantDerivative_twice s.spinConnection e p hU he hσ P hP
    (smoothOrthoFrame s.metric p i p) (smoothOrthoFrame s.metric p i p)

end Smoothability.SpinSpinCCompatibility
