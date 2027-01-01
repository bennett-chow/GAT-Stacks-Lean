import Continuation.SignatureEndpointTransport.All
import Continuation.SignatureAlongCurve.Star

/-! The actual Hodge star commutes with the original chosen endpoint transport. -/
noncomputable section
open Bundle Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

/-- The canonical metric star intertwines the original induced endpoint transport. -/
theorem metricHodgeStarTwoFormEndomorphism_parallelTransport
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ) I (2 : ℕ∞) γ)
    {L : ℝ} (hL : 0 < L) (a : TangentSpace I (γ 0) [⋀^Fin 2]→L[ℝ] ℝ) :
    metricHodgeStarTwoFormEndomorphism g o (γ L)
        ((parallelTransportLinearEquivOnIcc g γ hγ hL).toContinuousLinearEquiv
          |>.continuousAlternatingMapCongrLeft a) =
      ((parallelTransportLinearEquivOnIcc g γ hγ hL).toContinuousLinearEquiv
        |>.continuousAlternatingMapCongrLeft (metricHodgeStarTwoFormEndomorphism g o (γ 0) a)) := by
  have h₀ : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hlast : L ∈ Icc (0 : ℝ) L := ⟨hL.le, le_rfl⟩
  have hγ₁ : ContMDiff 𝓘(ℝ) I 1 γ := hγ.of_le (by norm_num)
  obtain ⟨T, hi, hd, hp⟩ :=
    (LeviCivita g).exists_differentiable_parallel_transport_on_Icc_of_local
      (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally g) h₀ hγ₁.contMDiffOn
  have heq : T L = (parallelTransportLinearEquivOnIcc g γ hγ hL).toContinuousLinearEquiv := by
    ext v
    have h := (LeviCivita g).parallel_section_eq_on_Icc_of_local
      (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally g) h₀ hγ₁.contMDiffOn
      (fun t ht =>
        (parallelTransportSectionOnIcc_mdifferentiableAt g γ hγ hL v ht).mdifferentiableWithinAt)
      (hd v) (fun t ht => parallelTransportSectionOnIcc_native_parallel g γ hγ hL v ht)
      (hp v) (by rw [parallelTransportSectionOnIcc_initial, hi])
    exact (h L hlast).symm
  have h := metricHodgeStarTwoFormEndomorphism_parallel_family g o T
    (convex_Icc 0 L) h₀ hlast hd hp hi a
  rw [heq] at h
  exact h

end IndexTheory
