import Continuation.SignatureLeadingJets.FrameTrace
import Continuation.DeterminantCurvature.Chart.ConnectionRegularity

/-! # Local regularity of the connection Laplacian -/
noncomputable section
open Bundle CovariantDerivative Filter Set
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)

/-- A smooth connection Laplacian preserves smoothness on an open set. The
statement uses the actual connection operator and imposes no finite-dimensional
fiber or compactness hypothesis. -/
theorem contMDiffOn_rawBundleConnLap
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (hcov : ContMDiffCovariantDerivative cov ∞)
    {U : Set M} (hU : IsOpen U) {σ : ∀ x, V x}
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% σ) U) :
    ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% (rawBundleConnLap g cov σ)) U := by
  classical
  by_cases hdim : Module.finrank ℝ E = 0
  · have hz (y : M) : rawBundleConnLap g cov σ y = 0 := by
      simp [rawBundleConnLap, hdim]
    have hzero : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
        (fun y => (⟨y, (0 : V y)⟩ : TotalSpace F V)) U :=
      contMDiffOn_zeroSection (F := F) ℝ V
    simpa only [hz] using hzero
  let : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
  have hD : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
      (fun y => (⟨y, cov σ y⟩ : TotalSpace (E →L[ℝ] F)
        (fun y => TangentSpace I y →L[ℝ] V y))) U := hcov.contMDiffOn hU (by simpa using hσ)
  intro x hx
  let e := fun i : Fin (Module.finrank ℝ E) => smoothOrthoFrame g x i
  have he (i) : ContMDiff I I.tangent ∞ (T% (e i)) := smoothOrthoFrame_smooth g x i
  have hfirst (i) : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (T% (fun y => cov σ y (e i y))) U := hD.clm_bundle_apply (he i).contMDiffOn
  have hsecond (i) : ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞
      (T% (fun y => cov (fun z => cov σ z (e i z)) y (e i y))) x :=
    ((hcov.contMDiffOn hU (by simpa using hfirst i)).contMDiffAt
      (hU.mem_nhds hx)).clm_bundle_apply (he i x)
  have hbase (i) : ContMDiffAt I I.tangent ∞
      (T% (fun y => LeviCivita g (e i) y (e i y))) x :=
    (((show ContMDiffCovariantDerivative (LeviCivita g) ∞ from inferInstance).contMDiffOn
      hU (by simpa using (he i).contMDiffOn)).contMDiffAt
        (hU.mem_nhds hx)).clm_bundle_apply (he i x)
  have hsum : ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞
      (T% (fun y => ∑ i, (cov (fun z => cov σ z (e i z)) y (e i y) -
        cov σ y (LeviCivita g (e i) y (e i y))))) x :=
    ContMDiffAt.sum_section fun i _ => (hsecond i).sub_section
      ((hD.contMDiffAt (hU.mem_nhds hx)).clm_bundle_apply (hbase i))
  apply ContMDiffAt.contMDiffWithinAt
  apply hsum.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hx, smoothOrthoFrameNeighborhood_mem_nhds (I := I) x]
    with y hy hyframe
  congr 1
  exact rawBundleConnLap_eq_sum_covariantDerivative_of_orthonormal g cov
    ((hD.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)) e
    (fun i j => smoothOrthoFrame_orthonormal g x hyframe i j)
    (fun i => (he i y).mdifferentiableAt (by simp))

end DifferentialGeometry.Geometry.Connection
