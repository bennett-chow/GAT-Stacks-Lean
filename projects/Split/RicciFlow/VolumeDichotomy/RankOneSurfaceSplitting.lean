/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Curvature.DimensionThree.CompleteTrichotomy

/-! # Actual complete surface-cover splitting from rank one

The rank-one branch needs a parallel kernel and nonnegative curvature, but no
reaction-null hypothesis. The surface and global product are constructed by
the pinned parallel-line splitting theorem.
-/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (DifferentialGeometry.Topology.Morse.MorseModel 3) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] [Nonempty M]

/-- The actual rank-one curvature image gives a genuine complete positive
surface factor on the universal cover. -/
theorem rankOne_hasCurvatureSurfaceProductSplitting
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hpositive : ∀ x, ∀ a : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
      0 ≤ (twoFormMetricData g x).inner
        (curvatureOperatorEndomorphismAt g x (metricAlgebraicCurvatureTensorAt g x) a) a)
    (hrank : ∀ x, Module.finrank ℝ
      (curvatureOperatorImageAt g x (metricAlgebraicCurvatureTensorAt g x)) = 1)
    (hkernel : IsParallelContinuousAlternatingSubmoduleFamily g
      (fun x => curvatureOperatorKernelAt g x (metricAlgebraicCurvatureTensorAt g x))) :
    HasCurvatureSurfaceProductSplitting g := by
  let _ : LocallyPathConnectedSpace H :=
    I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  let _ : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
  let _ : DifferentialGeometry.Geometry.Riemannian.Topology.SemilocallySimplyConnectedSpace M :=
    DifferentialGeometry.Geometry.Riemannian.Topology.manifold_semilocallySimplyConnectedSpace
      (I := I)
  let _ : Inhabited M := ⟨Classical.choice (inferInstance : Nonempty M)⟩
  have hE : Module.finrank ℝ (DifferentialGeometry.Topology.Morse.MorseModel 3) = 3 := by
    simp [DifferentialGeometry.Topology.Morse.MorseModel]
  obtain ⟨S, hSrank, hSfiber, hSparallel⟩ :=
    exists_smooth_parallel_curvatureOperatorImageLine
      (I := I) hE g (metricRm04 (I := I) g)
      (fun x => metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) g x) hrank hkernel
  obtain ⟨N, topologyN, hcs, hmanifold, ht2, hσ, h,
      hconnected, hsimplyConnected, hhcomplete, F, hF, hmetric⟩ :=
    exists_global_product_diffeomorph_of_parallel_line
      (I := I) (M := M) (m := 2) g hg S hSrank hSparallel
  let _ : TopologicalSpace N := topologyN
  let _ : ChartedSpace
      (DifferentialGeometry.Topology.Morse.MorseModel 2) N := hcs
  let _ : IsManifold
      (𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2))
      (↑(⊤ : ℕ∞) : WithTop ℕ∞) N := hmanifold
  let _ : T2Space N := ht2
  let _ : SigmaCompactSpace N := hσ
  have hS' := liftTangentSubbundle_isParallel_of_rank_eq_one
    (I := I) (M := M) g S hSrank hSparallel
  let P : GlobalSurfaceProductSplitting (I := I) (M := M) g := {
    N := N
    metricN := h
    connectedN := hconnected
    simplyConnectedN := hsimplyConnected
    completeN := hhcomplete
    F := F
    line := liftTangentSubbundle (I := I) (M := M) S
    line_rank := by simpa using hSrank
    line_parallel := hS'
    line_compatibility := hF
    isometry := hmetric
  }
  have hfactor : ∀ y : P.N,
      metricScalarAt
          (I := 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2))
          P.metricN y =
        metricScalarAt (I := I) (liftedMetric (I := I) g) (P.F (y, 0)) := by
    intro y
    have hprod := metricScalarAt_prod_flat P.metricN y (0 : ℝ)
    have hpull := DifferentialGeometry.CheegerGromovCompactness.metricScalar_cross
      (I := (𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2)).prod
        𝓘(ℝ, ℝ))
      (J := I) (g := liftedMetric (I := I) g) (Phi := P.F) (x := (y, 0))
    have heq := P.pullbackMetric_eq_prod g
    have heqscalar := congrArg
        (fun q : SmoothRiemannianMetric
          ((𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2)).prod 𝓘(ℝ, ℝ))
          (P.N × ℝ) => metricScalarAt
            (I := (𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2)).prod
              𝓘(ℝ, ℝ)) q (y, 0)) heq
    rw [hprod] at heqscalar
    exact heqscalar.symm.trans hpull
  refine ⟨S, P, hSrank, ?_, ?_, ?_⟩
  · intro x
    exact hSfiber x
  · intro y
    rw [liftTangentSubbundle_fiber]
  · intro y
    calc
      metricScalarAt
          (I := 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2))
          P.metricN y =
          metricScalarAt (I := I) (liftedMetric (I := I) g) (P.F (y, 0)) :=
        hfactor y
      _ = metricScalarAt (I := I) g (proj (P.F (y, 0))) :=
        DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover.metricScalarAt_lifted
          (I := I) g (P.F (y, 0))
      _ > 0 := metricScalarAt_pos_of_curvatureOperator_rank_one
        (I := I) g (proj (P.F (y, 0)))
        (hpositive (proj (P.F (y, 0)))) (hrank (proj (P.F (y, 0))))

end RicciFlow.VolumeDichotomy
