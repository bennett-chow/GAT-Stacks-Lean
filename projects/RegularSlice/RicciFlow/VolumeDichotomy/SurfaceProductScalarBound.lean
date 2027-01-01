/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Curvature.DimensionThree.SurfaceProductCompactness

/-! # Transfer an actual surface scalar bound to the original three-slice -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Topology
open DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (DifferentialGeometry.Topology.Morse.MorseModel 3) H}
  [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [LocallyPathConnectedSpace M]
  [DifferentialGeometry.Geometry.Riemannian.Topology.SemilocallySimplyConnectedSpace M]
  [Inhabited M]

/-- An upper bound on the actual complete surface factor bounds scalar curvature
on the original slice. Surjectivity of the cover is derived using actual paths. -/
theorem scalar_bounded_of_global_surface_product
    (g : SmoothRiemannianMetric I M) (P : GlobalSurfaceProductSplitting g) (B : ℝ)
    (hbound :
      let _ : TopologicalSpace P.N := P.topologyN
      let _ : ChartedSpace (DifferentialGeometry.Topology.Morse.MorseModel 2) P.N := P.chartedN
      let _ : IsManifold 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2) ∞ P.N :=
        P.manifoldN
      let _ : T2Space P.N := P.t2N
      ∀ y : P.N, metricScalarAt P.metricN y ≤ B) :
    ∀ x, metricScalarAt g x ≤ B := by
  let _ : TopologicalSpace P.N := P.topologyN
  let _ : ChartedSpace (DifferentialGeometry.Topology.Morse.MorseModel 2) P.N := P.chartedN
  let _ : IsManifold 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2) ∞ P.N :=
    P.manifoldN
  let _ : T2Space P.N := P.t2N
  let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  intro x
  have hp : Joined (default : M) x := PathConnectedSpace.joined _ _
  let z : UniversalCover M := ⟨x, _root_.Path.Homotopic.Quotient.mk hp.somePath⟩
  let yt := P.F.symm z
  have he : proj (P.F yt) = x := by
    change proj (P.F (P.F.symm z)) = x
    rw [P.F.apply_symm_apply]
    rfl
  have hprod := DifferentialGeometry.Geometry.Curvature.DimensionThree.metricScalarAt_prod_flat
    P.metricN yt.1 yt.2
  have hpull := DifferentialGeometry.CheegerGromovCompactness.metricScalar_cross
    (g := liftedMetric g) (Phi := P.F) (x := yt)
  have heq := congrArg (fun q : SmoothRiemannianMetric
    (𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2).prod 𝓘(ℝ, ℝ)) (P.N × ℝ) =>
      metricScalarAt q yt) (P.pullbackMetric_eq_prod g)
  have hscalar : metricScalarAt P.metricN yt.1 = metricScalarAt g (proj (P.F yt)) :=
    hprod.symm.trans (heq.symm.trans (hpull.trans (metricScalarAt_lifted g (P.F yt))))
  have hB := hbound yt.1
  have hxscalar : metricScalarAt g (proj (P.F yt)) = metricScalarAt g x :=
    congrArg (fun z : M => metricScalarAt g z) he
  exact hxscalar.symm.trans_le (hscalar.symm.trans_le hB)
end RicciFlow.VolumeDichotomy
