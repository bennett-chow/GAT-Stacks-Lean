import IndexTheory.Geometry.MetricHodgeStarEndomorphism
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Alternating
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Hom

/-! # Hodge star and actual two-form parallel transport -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian.Variation
open scoped Manifold ContDiff

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

/-- The canonical metric star intertwines the induced two-form parallel transport
along every twice continuously differentiable curve. -/
theorem metricHodgeStarTwoFormEndomorphism_parallelTransport
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ)
    {L : ℝ} (hL : 0 < L) (a : TangentSpace I (γ 0) [⋀^Fin 2]→L[ℝ] ℝ) :
    metricHodgeStarTwoFormEndomorphism g o (γ L)
        ((parallelTransportLinearEquivOnIcc g γ hγ hL).toContinuousLinearEquiv.continuousAlternatingMapCongrLeft a) =
      (parallelTransportLinearEquivOnIcc g γ hγ hL).toContinuousLinearEquiv.continuousAlternatingMapCongrLeft (metricHodgeStarTwoFormEndomorphism g o (γ 0) a) := by
  let S := metricHodgeStarTwoFormEndomorphism g o
  let D := (LeviCivita g).alternating 2
  obtain ⟨A, hA0, hA, hp, hAL⟩ := exists_parallel_alternating_transport_on_Icc g γ hγ 2 hL a
  have hS := S.contMDiff.mdifferentiable (by simp)
  have hγd := hγ.mdifferentiable (by norm_num)
  have hB : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun t => (⟨γ t, S (γ t) (A t)⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)))
      (Set.Icc (0 : ℝ) L) := by
    intro t ht
    exact ((hS (γ t)).comp_mdifferentiableWithinAt t
      (hγd t).mdifferentiableWithinAt).clm_bundle_apply (hA t ht)
  have hBp (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) L) :
      D.derivAlongWithin γ (fun s => S (γ s) (A s)) (Set.Icc (0 : ℝ) L) t = 0 := by
    rw [CovariantDerivative.derivAlongWithin_clm_section_apply_of_parallel D D S
      (hS (γ t)) (congrFun (metricHodgeStarTwoFormEndomorphism_covariantDerivative g o) (γ t))
      (hγd t).mdifferentiableWithinAt (hA t ht), hp t ht, map_zero]
  have h := parallel_alternating_section_endpoint_eq g γ hγ 2 hL
    (fun t => S (γ t) (A t)) hB hBp
  simpa only [hA0, hAL] using h

end IndexTheory
