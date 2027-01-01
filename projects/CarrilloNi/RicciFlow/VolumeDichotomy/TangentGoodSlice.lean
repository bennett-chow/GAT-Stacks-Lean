/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentSmoothSlice
import RicciFlow.VolumeDichotomy.LocalMetricIsometry
import RicciFlow.Bamler.MetricFlow.SliceMetricDistance
import RicciFlow.Bamler.MetricFlow.SliceManifoldBridge
import RicciFlow.Bamler.MetricFlow.Intrinsic

/-! Actual complete smooth models of good native time slices. The canonical
slice manifold and metric are glued by the pinned regular-chart atlas. Local
distance preservation globalizes using the actual intrinsic slice metric.
No global smooth slice or completeness witness is assumed by the caller. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness Bamler Bamler.MetricFlow
open scoped Bundle Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- An entirely regular slice of fixed dimension is exactly the native
canonical slice manifold; no representing points are supplied. -/
theorem surjective_toSlice_of_hasLocalDimension
    {I : Set ℝ} (F : MetricFlow.{u} I) {t : ℝ} (ht : t ∈ I) (n : ℕ)
    (hdim : ∀ x : F.Slice ⟨t, ht⟩, F.HasLocalDimension ⟨⟨t, ht⟩,x⟩ n) :
    Function.Surjective (SliceManifold.toSlice (F := F) (n := n) ht) := by
  intro x
  obtain ⟨φ,hφdim,hφtime,hx⟩ := hdim x
  let xr : F.regularPart := ⟨⟨⟨t, ht⟩,x⟩,φ,hφtime,hx⟩
  let q : SliceManifold F t n :=
    ⟨xr,rfl,φ,hφdim,φ.mem_range_toRegularPartChart hφtime hx⟩
  exact ⟨q,rfl⟩

/-- Good actual slices have a canonical global Riemannian realization. The
source manifold and metric are built from genuine regular spacetime charts;
the native complete metric slice then supplies Riemannian completeness. -/
def goodSliceRealization
    {I : Set ℝ} (F : MetricFlow.{u} I) (hI : I.OrdConnected) (hIn : I.Nontrivial)
    {t : ℝ} (ht : t ∈ I) (n : ℕ) (z : F.Slice ⟨t, ht⟩)
    (hdim : ∀ x : F.Slice ⟨t, ht⟩, F.HasLocalDimension ⟨⟨t, ht⟩,x⟩ n)
    (hint : F.IsIntrinsicAt ⟨t, ht⟩) :
    RiemannianSliceRealization (I := 𝓡 n) (F.Slice ⟨t, ht⟩) := by
  let M := SliceManifold F t n
  let : SigmaCompactSpace M := SliceManifold.sigmaCompactSpace hI hIn
  let g := SliceManifold.metric F t n
  let : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x) :=
    ⟨⟨g.inner,g.contMDiff.continuous,fun _ _ _ => rfl⟩⟩
  let : MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
  let : T3Space M := inferInstance
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have hemb :=
    (SliceManifold.isOpenEmbedding_toSlice_of_ordConnected (F := F) (n := n) hI hIn ht).isEmbedding
  let e : M ≃ₜ F.Slice ⟨t, ht⟩ :=
    hemb.toHomeomorphOfSurjective (surjective_toSlice_of_hasLocalDimension F ht n hdim)
  have he : Isometry e := isometry_of_homeomorph_local_edist
    (IsRiemannianManifold.isLengthSpace (𝓡 n)) hint e
    (fun x => by
      change ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ b ∈ U,
        edist (SliceManifold.toSlice ht a) (SliceManifold.toSlice ht b) =
          riemannianEDistOf g a b
      exact SliceManifold.exists_mem_nhds_edist_toSlice_eq ht x)
  let P : PointedRiemannianManifold (𝓡 n) := {
    M := M
    basepoint := e.symm z
    metric := g }
  let R : RiemannianSliceRealization (I := 𝓡 n) (F.Slice ⟨t, ht⟩) := {
    model := P
    identify := e.toEquiv
    edist_eq := he }
  exact R

end RicciFlow.VolumeDichotomy
