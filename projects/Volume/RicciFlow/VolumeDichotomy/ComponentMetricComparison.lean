/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ConnectedComparison
import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype
import DifferentialGeometry.Bundle.PartialMfderiv.Composition

/-! # The actual comparison metric after selecting the closed pole component

The codomain restriction keeps the point and tangent map in the ambient source.
Thus the pulled-back metric is unchanged and the operator/integral transport
lemmas apply to the connected source component's actual kernel.
-/
noncomputable section
open Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H M] [ChartedSpace H N] [IsManifold I ∞ M] [IsManifold I ∞ N]

omit [IsManifold I ∞ M] [IsManifold I ∞ N] in
/-- The actual component comparison derivative is the original derivative,
under the canonical open-submanifold tangent identification. -/
theorem componentComparisonMap_mfderiv
    (Φ : PartialDiffeomorph I I M N ∞) (U : TopologicalSpace.Opens N) (hU : Nonempty U)
    {x : M} (hx : x ∈ Φ.source) (hxU : Φ x ∈ U) :
    mfderiv I I (componentComparisonMap Φ U hU) x = mfderiv I I Φ x := by
  have hcx : x ∈ (componentComparisonMap Φ U hU).source :=
    (mem_componentComparisonMap_source Φ U hU x).mpr ⟨hx, hxU⟩
  have hΦ := (Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds hx)).continuousAt
  have he : (fun y => (componentComparisonMap Φ U hU y : N)) =ᶠ[𝓝 x] (Φ : M → N) := by
    filter_upwards [hΦ.preimage_mem_nhds (U.isOpen.mem_nhds hxU)] with y hy
    exact componentComparisonMap_coe Φ U hU hy
  have hd := he.mfderiv_eq (I := I) (I' := I)
  have hincl : ContMDiffAt I I ∞ (Subtype.val : U → N) (componentComparisonMap Φ U hU x) :=
    (contMDiff_subtype_val (I := I) (U := U) (n := ∞)).contMDiffAt
  change mfderiv I I ((Subtype.val : U → N) ∘ componentComparisonMap Φ U hU) x = _ at hd
  rw [mfderiv_comp x (hincl.mdifferentiableAt (by decide))
    ((componentComparisonMap Φ U hU).mdifferentiableAt (by decide) hcx)] at hd
  have hpoint := componentComparisonMap_coe Φ U hU hxU
  rw [hpoint] at hd
  simp only [tangentSpaceCast] at hd
  have hid : mfderiv I I (Subtype.val : U → N) (componentComparisonMap Φ U hU x) =
      ContinuousLinearMap.id ℝ E := by
    ext v
    exact mfderiv_subtype_val_apply U (componentComparisonMap Φ U hU x) v
  rw [hid] at hd
  ext v
  exact congrArg (fun L => L v) hd

omit [IsManifold I ∞ M] in
/-- The genuine restricted metric gives the same comparison inner product.
No new source connectedness hypothesis is imposed on the ambient flow. -/
theorem componentComparisonMap_metric_inner [FiniteDimensional ℝ E]
    (Φ : PartialDiffeomorph I I M N ∞) (U : TopologicalSpace.Opens N) (hU : Nonempty U)
    [T2Space N] (g : SmoothRiemannianMetric I N)
    {x : M} (hx : x ∈ Φ.source) (hxU : Φ x ∈ U) (v w : TangentSpace I x) :
    (g.restrictOpen U).inner (componentComparisonMap Φ U hU x)
      (mfderiv I I (componentComparisonMap Φ U hU) x v)
      (mfderiv I I (componentComparisonMap Φ U hU) x w) =
    g.inner (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w) := by
  rw [SmoothRiemannianMetric.restrictOpen_inner,
    componentComparisonMap_mfderiv Φ U hU hx hxU, componentComparisonMap_coe Φ U hU hxU]
  rfl

end RicciFlow.VolumeDichotomy
