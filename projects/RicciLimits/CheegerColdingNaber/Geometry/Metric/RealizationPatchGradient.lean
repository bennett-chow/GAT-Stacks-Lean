/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.LocalLipschitzGradientBound

/-! Actual gradient bounds on regions where a realization uses a local extension. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry
open Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [ConnectedSpace M]

/-- A function may agree with a local ambient extension only on one source
region. This suffices to bound its actual gradient at every interior point of
that region; no global identification with the local extension is needed. -/
theorem normGradSqFun_le_of_realization_patch
    (g : SmoothRiemannianMetric I M) {S : Set M}
    {Z : Type*} [PseudoMetricSpace Z] (e : S → Z)
    (he : ∀ x y : S, edist (e x) (e y) = riemannianEDistOf g (x : M) (y : M))
    {u : M → ℝ} {F : Z → ℝ} {N : Set Z} {L : ℝ≥0}
    (hu : ∀ x : S, e x ∈ N → u x = F (e x))
    (x : S) (hx : S ∈ 𝓝 (x : M))
    (hN : N ∈ 𝓝 (e x)) (hF : LipschitzOnWith L F N) :
    normGradSqFun g u x ≤ (L : ℝ) ^ 2 := by
  classical
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : RegularSpace M := inferInstance
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  have heiso : Isometry e := he
  have hpre : e ⁻¹' N ∈ 𝓝 x := heiso.continuous.continuousAt.preimage_mem_nhds hN
  have himage : Subtype.val '' (e ⁻¹' N) ∈ 𝓝 (x : M) := by
    have hi := Filter.image_mem_map (m := (Subtype.val : S → M)) hpre
    rwa [map_nhds_subtype_coe_eq_nhds x.property hx] at hi
  apply normGradSqFun_le_of_local_intrinsic_lipschitz g himage
  rintro y ⟨y', hy', rfl⟩ z ⟨z', hz', rfl⟩
  rw [hu y' hy', hu z' hz']
  simpa only [he] using hF hy' hz'
end DifferentialGeometry
