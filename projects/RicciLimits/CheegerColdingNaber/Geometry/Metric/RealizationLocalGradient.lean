/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.LocalLipschitzGradientBound

/-! Local ambient Lipschitz constants control actual source gradients. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry
open Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [ConnectedSpace M]

/-- On the interior of an actual isometrically realized source domain, any
ambient local Lipschitz constant bounds the actual source gradient. The source
function may be nonsmooth, and no derivative identity is assumed. -/
theorem normGradSqFun_le_of_realization_local_lipschitz
    (g : SmoothRiemannianMetric I M) {S : Set M}
    {Z : Type*} [PseudoMetricSpace Z] (e : S → Z)
    (he : ∀ x y : S, edist (e x) (e y) = riemannianEDistOf g (x : M) (y : M))
    {u : M → ℝ} {F : Z → ℝ} (hu : ∀ x : S, u x = F (e x))
    (x : S) (hx : S ∈ 𝓝 (x : M)) {N : Set Z} {L : ℝ≥0}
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
  rw [hu y', hu z']
  simpa only [he] using hF hy' hz'
end DifferentialGeometry
