import Continuation.SpinCCompatibility.TangentFormsCompatibility

/-! # Smoothness of the actual metric coframe sections -/

noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology
open IndexTheory.Index

namespace Smoothability.SpinSpinCCompatibility
local notation "V" => EuclideanSpace ℝ (Fin 4)

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

/-- Inverse coframe coordinates expand in the original actual frame columns. -/
theorem metricCoframe_symm_sum (a x : M) (hx : x ∈ c.cover a) (u : V) :
    ((metricCoframe c a x).toContinuousLinearEquiv s.metric).symm u =
      ∑ i, u i • c.frameColumn a i x := by
  have h := (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr u
  simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at h
  conv_lhs => rw [← h]
  simp only [map_sum, map_smul, metricCoframe_symm_single c a x hx]

/-- The total coframe's inverse is smooth on the original principal section domain. -/
theorem contMDiffOn_metricCoframe_symm (a : M) (u : V) :
    ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((metricCoframe c a y).toContinuousLinearEquiv s.metric).symm u⟩ :
        TangentBundle I M)) (c.cover a) := by
  have h : ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ∑ i, u i • c.frameColumn a i y⟩ : TangentBundle I M))
      (c.cover a) := by
    apply ContMDiffOn.sum_section
    intro i _
    exact contMDiffOn_const.smul_section (c.contMDiffOn_frameColumn a i)
  apply h.congr
  intro x hx
  congr 1
  exact metricCoframe_symm_sum c a x hx u

/-- The donor's local inverse-frame regularity hypothesis is supplied by the actual Spin cover. -/
theorem contMDiffAt_metricCoframe_symm (a x : M) (hx : x ∈ c.cover a) (u : V) :
    ContMDiffAt I I.tangent ∞
      (fun y => (⟨y, ((metricCoframe c a y).toContinuousLinearEquiv s.metric).symm u⟩ :
        TangentBundle I M)) x :=
  (contMDiffOn_metricCoframe_symm c a u).contMDiffAt ((c.cover a).isOpen.mem_nhds hx)

end Smoothability.SpinSpinCCompatibility
