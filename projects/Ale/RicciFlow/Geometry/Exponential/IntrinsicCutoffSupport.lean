/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicCutoffChart
import RicciFlow.Topology.IsLocalHomeomorph.InverseBranchSupport

/-! # Canonical support matching for retained exponential cutoff charts

The nonzero entries are identified with the literal nonzero weighted fiber.
Two local charts therefore match their supports by actual inverse images,
with no assumptions about distinct projected-frame values.
-/

noncomputable section
open Bundle Set Function Filter TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

namespace IntrinsicCutoffChart
variable {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm (I := I) g}
  {p q : M} {R ρ : ℝ} (C : IntrinsicCutoffChart g hEnorm p R ρ q)

/-- Canonical identification of nonzero normalized branch weights with the
actual weighted exponential fiber. It retains the literal inverse image. -/
def supportEquiv {x : M} (hx : x ∈ C.domain) :
    {i : C.branches // C.weight i x ≠ 0} ≃
      {z : Metric.ball (0 : E) R // intrinsicFramedExp g hEnorm p z = x ∧
        Real.radialSmoothCutoff ρ (z : E) /
          fiberSum (intrinsicFramedExp g hEnorm p) (Real.radialSmoothCutoff ρ) x ≠ 0} := by
  apply OpenPartialHomeomorph.inverseBranchSupportEquiv
    (fun z : Metric.ball (0 : E) R => intrinsicFramedExp g hEnorm p z)
    (fun z : Metric.ball (0 : E) R => Real.radialSmoothCutoff ρ (z : E) /
      fiberSum (intrinsicFramedExp g hEnorm p) (Real.radialSmoothCutoff ρ) x)
    (fun i : C.branches => C.inverseChart i) x
    (fun i => (C.branch_data i i.property).1)
    (fun i => (C.branch_data i i.property).2.1 hx)
  · intro i j hij
    exact C.disjoint_sources i.property j.property (fun h => hij (Subtype.ext h))
  · intro z hz hzx
    have hraw : Real.radialSmoothCutoff ρ (z : E) ≠ 0 := by
      intro hh
      apply hz
      rw [hh, zero_div]
    obtain ⟨i, hi, hzsrc⟩ := C.capture_support z hraw (hzx ▸ hx)
    exact ⟨⟨i, hi⟩, hzsrc⟩

/-- The canonical support identification preserves the actual inverse branch point. -/
theorem supportEquiv_apply {x : M} (hx : x ∈ C.domain)
    (i : {i : C.branches // C.weight i x ≠ 0}) :
    (C.supportEquiv hx i : Metric.ball (0 : E) R) = (C.inverseChart i.val).symm x := rfl

end IntrinsicCutoffChart
end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
