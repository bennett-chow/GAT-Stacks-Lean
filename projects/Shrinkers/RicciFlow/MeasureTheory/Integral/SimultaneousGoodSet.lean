/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Integral.GoodSet

/-! # Simultaneous pointwise bounds from finitely many integrated errors -/

set_option autoImplicit false
open Set MeasureTheory

namespace MeasureTheory

/-- Finitely many nonnegative errors can be bounded simultaneously while
losing at most the sum of their normalized integrals. The original set
need not be measurable; the index family may be empty. -/
theorem measureReal_inter_forall_le_ge_of_integrableOn
    {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    {μ : Measure X} [IsFiniteMeasure μ] {B : Set X} {f : ι → X → ℝ} {c : ι → ℝ}
    (hf : ∀ i, Measurable (f i)) (hf0 : ∀ i x, 0 ≤ f i x)
    (hfi : ∀ i, IntegrableOn (f i) B μ) (hc : ∀ i, 0 < c i) :
    μ.real B - ∑ i, (∫ x in B, f i x ∂μ) / c i ≤
      μ.real (B ∩ {x | ∀ i, f i x ≤ c i}) := by
  classical
  let F := fun x => ∑ i, f i x / c i
  have hF : Measurable F := Finset.measurable_sum _ (fun i _ => (hf i).div_const (c i))
  have hF0 : ∀ x, 0 ≤ F x := fun x =>
    Finset.sum_nonneg (fun i _ => div_nonneg (hf0 i x) (hc i).le)
  have hFi : IntegrableOn F B μ :=
    integrable_finsetSum _ (fun i _ => (hfi i).div_const (c i))
  have hm := measureReal_inter_sublevel_ge_of_integrableOn hF hF0 hFi
    (by norm_num : (0 : ℝ) < 1)
  have he : (∫ x in B, F x ∂μ) = ∑ i, (∫ x in B, f i x ∂μ) / c i := by
    rw [show F = (fun x => ∑ i, f i x / c i) from rfl,
      integral_finsetSum _ (fun i _ => (hfi i).div_const (c i))]
    exact Finset.sum_congr rfl (fun i _ => integral_div (c i) (f i))
  rw [he, div_one] at hm
  apply hm.trans
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  refine ⟨hx.1, fun i => ?_⟩
  have hi : f i x / c i ≤ F x :=
    Finset.single_le_sum (fun j _ => div_nonneg (hf0 j x) (hc j).le) (Finset.mem_univ i)
  exact (div_le_one (hc i)).mp (hi.trans hx.2)

end MeasureTheory
