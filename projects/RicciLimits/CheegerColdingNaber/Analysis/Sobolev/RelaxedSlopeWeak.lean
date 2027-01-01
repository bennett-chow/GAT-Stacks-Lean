/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.RelaxedSlope
import Mathlib.Analysis.LocallyConvex.WeakSpace

/-! The relaxed slope graph is also closed in the canonical weak topology. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- Strong and weak closure of the convex actual slope-majorant graph agree. -/
theorem isRelaxedSlope_iff_mem_weakClosure (μ : Measure X) (f g : Lp ℝ 2 μ) :
    IsRelaxedSlope μ f g ↔
      toWeakSpace ℝ (Lp ℝ 2 μ × Lp ℝ 2 μ) (f, g) ∈
        closure (toWeakSpace ℝ (Lp ℝ 2 μ × Lp ℝ 2 μ) '' lipschitzSlopeGraph μ) := by
  rw [← (convex_lipschitzSlopeGraph μ).toWeakSpace_closure ℝ]
  exact ((toWeakSpace ℝ (Lp ℝ 2 μ × Lp ℝ 2 μ)).injective.mem_set_image).symm

/-- The relaxed graph is weakly closed, with both coordinates kept canonical. -/
theorem isClosed_toWeakSpace_relaxedSlope_graph (μ : Measure X) :
    IsClosed (toWeakSpace ℝ (Lp ℝ 2 μ × Lp ℝ 2 μ) ''
      {p : Lp ℝ 2 μ × Lp ℝ 2 μ | IsRelaxedSlope μ p.1 p.2}) := by
  change IsClosed (toWeakSpace ℝ (Lp ℝ 2 μ × Lp ℝ 2 μ) '' closure (lipschitzSlopeGraph μ))
  rw [(convex_lipschitzSlopeGraph μ).toWeakSpace_closure ℝ]
  exact isClosed_closure

/-- A weak limit of relaxed slope pairs remains a relaxed slope pair. -/
theorem isRelaxedSlope_of_tendsto_weak {μ : Measure X}
    {A : Type*} {l : Filter A} [NeBot l]
    {u v : A → Lp ℝ 2 μ} {f g : Lp ℝ 2 μ}
    (hlim : Tendsto (fun a => toWeakSpace ℝ (Lp ℝ 2 μ × Lp ℝ 2 μ) (u a, v a)) l
      (𝓝 (toWeakSpace ℝ (Lp ℝ 2 μ × Lp ℝ 2 μ) (f, g))))
    (huv : ∀ᶠ a in l, IsRelaxedSlope μ (u a) (v a)) : IsRelaxedSlope μ f g := by
  have hmem := (isClosed_toWeakSpace_relaxedSlope_graph μ).mem_of_tendsto hlim
    (huv.mono fun a ha => ⟨(u a, v a), ha, rfl⟩)
  obtain ⟨w, hw, heq⟩ := hmem
  have hEq := (toWeakSpace ℝ (Lp ℝ 2 μ × Lp ℝ 2 μ)).injective heq
  subst w
  exact hw
end MeasureTheory
