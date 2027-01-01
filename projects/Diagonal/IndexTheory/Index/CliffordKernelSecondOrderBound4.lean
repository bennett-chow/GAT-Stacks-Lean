import IndexTheory.Index.FirstOrderRemainderBound
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.Spin4.CliffordKernelSecondOrderBound4
open BundleCliffordCompatibility4 CliffordSecondOrderReduction4 FirstOrderGraphMollification
open FirstOrderRemainderBound
open scoped BigOperators ContDiff Topology
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [Fintype ι]

/-- The scalar second-order inequality is derived from the actual positive first-order
kernel equation. The constant and compact ball precede every C2 solution. -/
theorem positive_kernel_bound
    (c : ι → E → E4) (v : ι → E)
    (b : E → positiveSpinors →L[ℝ] negativeSpinors)
    (B : E → negativeSpinors →L[ℝ] positiveSpinors)
    {Ω : Set E} (hΩ : IsOpen Ω) {x : E} (hx : x ∈ Ω)
    (hc : ∀ j, ContDiffOn ℝ 1 (c j) Ω) (hb : ContDiffOn ℝ 1 b Ω)
    (hB : ContinuousAt B x) :
    ∃ C ≥ 0, ∃ r > 0, IsCompact (Metric.closedBall x r) ∧
      Metric.closedBall x r ⊆ Ω ∧
      ∀ u : E → positiveSpinors, ContDiffOn ℝ 2 u Ω →
        (∀ y ∈ Ω, firstOrder (fun j z => positiveCliffordAction (c j z)) b v u y = 0) →
        ∀ y ∈ Metric.closedBall x r,
          ‖∑ i, ∑ j, inner ℝ (c i y) (c j y) •
            fderiv ℝ (fun z => fderiv ℝ u z (v j)) y (v i)‖ ≤
              C * (‖fderiv ℝ u y‖ + ‖u y‖) := by
  obtain ⟨C, hC, r, hr, hcompact, hsub, hbound⟩ := exists_closedBall_bound
    (fun i y => negativeCliffordAction (c i y)) B
    (fun j y => positiveCliffordAction (c j y)) b v
    (fun i => (negativeCliffordAction.contDiff.contDiffAt.comp x
      ((hc i).contDiffAt (hΩ.mem_nhds hx))).continuousAt) hB
    (fun j => positiveCliffordAction.contDiff.contDiffAt.comp x
      ((hc j).contDiffAt (hΩ.mem_nhds hx)))
    (hb.contDiffAt (hΩ.mem_nhds hx)) hΩ hx
  refine ⟨C, hC, r, hr, hcompact, hsub, ?_⟩
  intro u hu hker y hy
  have hyΩ := hsub hy
  have hzero : ∀ᶠ z in 𝓝 y,
      firstOrder (fun j t => positiveCliffordAction (c j t)) b v u z = 0 :=
    Filter.Eventually.mono (hΩ.mem_nhds hyΩ) (fun z hz => hker z hz)
  rw [positive_kernel_reduction c v b B
    (fun j => (hc j).contDiffAt (hΩ.mem_nhds hyΩ))
    (hb.contDiffAt (hΩ.mem_nhds hyΩ))
    (hu.contDiffAt (hΩ.mem_nhds hyΩ)) hzero]
  exact hbound y hy u

/-- The scalar second-order inequality is derived from the actual negative first-order
kernel equation. The constant and compact ball precede every C2 solution. -/
theorem negative_kernel_bound
    (c : ι → E → E4) (v : ι → E)
    (b : E → negativeSpinors →L[ℝ] positiveSpinors)
    (B : E → positiveSpinors →L[ℝ] negativeSpinors)
    {Ω : Set E} (hΩ : IsOpen Ω) {x : E} (hx : x ∈ Ω)
    (hc : ∀ j, ContDiffOn ℝ 1 (c j) Ω) (hb : ContDiffOn ℝ 1 b Ω)
    (hB : ContinuousAt B x) :
    ∃ C ≥ 0, ∃ r > 0, IsCompact (Metric.closedBall x r) ∧
      Metric.closedBall x r ⊆ Ω ∧
      ∀ u : E → negativeSpinors, ContDiffOn ℝ 2 u Ω →
        (∀ y ∈ Ω, firstOrder (fun j z => negativeCliffordAction (c j z)) b v u y = 0) →
        ∀ y ∈ Metric.closedBall x r,
          ‖∑ i, ∑ j, inner ℝ (c i y) (c j y) •
            fderiv ℝ (fun z => fderiv ℝ u z (v j)) y (v i)‖ ≤
              C * (‖fderiv ℝ u y‖ + ‖u y‖) := by
  obtain ⟨C, hC, r, hr, hcompact, hsub, hbound⟩ := exists_closedBall_bound
    (fun i y => positiveCliffordAction (c i y)) B
    (fun j y => negativeCliffordAction (c j y)) b v
    (fun i => (positiveCliffordAction.contDiff.contDiffAt.comp x
      ((hc i).contDiffAt (hΩ.mem_nhds hx))).continuousAt) hB
    (fun j => negativeCliffordAction.contDiff.contDiffAt.comp x
      ((hc j).contDiffAt (hΩ.mem_nhds hx)))
    (hb.contDiffAt (hΩ.mem_nhds hx)) hΩ hx
  refine ⟨C, hC, r, hr, hcompact, hsub, ?_⟩
  intro u hu hker y hy
  have hyΩ := hsub hy
  have hzero : ∀ᶠ z in 𝓝 y,
      firstOrder (fun j t => negativeCliffordAction (c j t)) b v u z = 0 :=
    Filter.Eventually.mono (hΩ.mem_nhds hyΩ) (fun z hz => hker z hz)
  rw [negative_kernel_reduction c v b B
    (fun j => (hc j).contDiffAt (hΩ.mem_nhds hyΩ))
    (hb.contDiffAt (hΩ.mem_nhds hyΩ))
    (hu.contDiffAt (hΩ.mem_nhds hyΩ)) hzero]
  exact hbound y hy u

end IndexTheory.Index.Spin4.CliffordKernelSecondOrderBound4
