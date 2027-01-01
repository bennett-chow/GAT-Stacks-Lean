/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.NativeEarlierRoundCylinder
import DifferentialGeometry.Geometry.Curvature.ScalarSectional

/-! # One fixed round-cylinder covering for the entire ordinary ancient past -/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Topology
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
local notation "SphereTwo" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
private instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) := ⟨by simp⟩
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (MorseModel 3) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)

/-- A single surjective local isometry realizes the whole ancient cylinder
family on the original manifold, with the original time variable. -/
theorem exists_fixed_local_roundCylinder_of_native_ancient_rankOne
    (q : ℝ → SmoothRiemannianMetric I M) {τ s : ℝ}
    (hq : RicciFlow.Geometry.IsRicciFlowOn q (Iio τ)) (hs : s < τ) (o : M)
    (hc : ∀ t ≤ s, DifferentialGeometry.RiemannianMetricComplete (q t))
    (hcone : ∀ t ≤ s, ∀ x,
      metricAlgebraicCurvatureTensorAt (q t) x ∈ algebraicCurvatureOperatorNonnegativeCone)
    (hrank : ∀ t ≤ s, ∀ x, Module.finrank ℝ (curvatureOperatorImageAt (q t) x
      (metricAlgebraicCurvatureTensorAt (q t) x)) = 1)
    (hslab : ∀ a b : ℝ, b ≤ s → ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x,
      metricScalarAt (q t) x ≤ C)
    {κ : ℝ} (hk : 0 < κ) (hnc : ∀ t ≤ s, SpatialScalarNoncollapse (q t) κ) :
    ∃ T : ℝ, ∃ hT : s < T, ∃ φ : SphereTwo × ℝ → M,
      ∃ hφ : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ,ℝ)) I ∞ φ,
        Function.Surjective φ ∧ ∀ (t : ℝ) (ht : t ≤ s), localPullMetric (q t) φ hφ =
          (scaleMetric (2*(T-t)) (by have := hT; linarith)
            (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))).prod (flatModelMetric ℝ) := by
  let _ : LocallyPathConnectedSpace M := by
    let _ : LocallyPathConnectedSpace H :=
      I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
    exact ChartedSpace.locallyPathConnectedSpace H M
  let _ : SemilocallySimplyConnectedSpace M :=
    manifold_semilocallySimplyConnectedSpace (I := I) (M := M)
  let _ : Inhabited M := ⟨o⟩
  obtain ⟨T,hT,Ψ,hΨ⟩ := roundCylinder_of_native_ancient_rankOne q hq hs o hc hcone hrank
    hslab hk hnc
  let φ : SphereTwo × ℝ → M := fun z => UniversalCover.proj (Ψ z)
  have hφ : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ,ℝ)) I ∞ φ :=
    isLocalDiffeomorph_comp (UniversalCover.proj_localDiffeo (I := I) (M := M))
      Ψ.isLocalDiffeomorph
  refine ⟨T,hT,φ,hφ,?_,fun t ht => ?_⟩
  · let _ : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
    intro y
    let y' : UniversalCover M := ⟨y,⟦PathConnectedSpace.somePath default y⟧⟩
    obtain ⟨z,hz⟩ := Ψ.surjective y'
    exact ⟨z,congrArg UniversalCover.proj hz⟩
  · apply SmoothRiemannianMetric.ext_inner
    intro z v w
    rw [localPullMetric_inner]
    change (q t).inner (UniversalCover.proj (Ψ z))
      (mfderiv _ _ (fun z => UniversalCover.proj (Ψ z)) z v)
      (mfderiv _ _ (fun z => UniversalCover.proj (Ψ z)) z w) = _
    rw [cylinderCover_projection_inner]
    exact congrArg (fun g : SmoothRiemannianMetric ((𝓡 2).prod 𝓘(ℝ,ℝ)) (SphereTwo × ℝ) =>
      g.inner z v w) (hΨ t ht)

end RicciFlow.VolumeDichotomy
