/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.FunctionalAnalysis.HilbertMixedClosure
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.InnerProductSpace.HilbertWeakSequence
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Strong convergence detected by an injective Hilbert map

An injective continuous linear map into an inner product space, together with
convergence of the original squared norms, detects strong sequential convergence.
Weak subsequence compactness and Riesz representation identify every weak limit;
no compactness of the map, separability, or completeness of its target is needed.
-/

noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace ContinuousLinearMap
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- An injective continuous linear map detects strong convergence of a Hilbert
sequence when the original Hilbert norms also converge. -/
theorem tendsto_of_injective_of_norm_sq (A : V →L[ℝ] W) (hA : Function.Injective A)
    {v : ℕ → V} {u : V} (hv : Tendsto (fun n => A (v n)) atTop (𝓝 (A u)))
    (hn : Tendsto (fun n => ‖v n‖ ^ 2) atTop (𝓝 (‖u‖ ^ 2))) :
    Tendsto v atTop (𝓝 u) := by
  obtain ⟨B, hB⟩ := hn.cauchySeq.isBounded_range.exists_norm_le
  have hbound (n : ℕ) : ‖v n‖ ≤ B + 1 := by
    have hb := hB _ (mem_range_self n)
    rw [Real.norm_of_nonneg (sq_nonneg _)] at hb
    nlinarith [sq_nonneg (‖v n‖ - 1 / 2)]
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨σ, w, hσ, _, hweak⟩ :=
    DifferentialGeometry.Analysis.InnerProductSpace.exists_weak_subsequence_of_norm_bounded
      (fun n => v (ns n)) (fun n => hbound (ns n))
  have hAw : A w = A u := by
    apply ext_inner_right ℝ
    intro z
    let l : StrongDual ℝ V := (innerSL ℝ z).comp A
    let q : V := (InnerProductSpace.toDual ℝ V).symm l
    have he (x : V) : inner ℝ x q = inner ℝ (A x) z := by
      rw [real_inner_comm]
      change inner ℝ ((InnerProductSpace.toDual ℝ V).symm l) x = _
      rw [InnerProductSpace.toDual_symm_apply]
      exact real_inner_comm (A x) z
    have hl : Tendsto (fun n => inner ℝ (A (v (ns (σ n)))) z)
        atTop (𝓝 (inner ℝ (A w) z)) := by
      simpa only [he] using hweak q
    have hr : Tendsto (fun n => inner ℝ (A (v (ns (σ n)))) z)
        atTop (𝓝 (inner ℝ (A u) z)) :=
      ((hv.comp hns).comp hσ.tendsto_atTop).inner tendsto_const_nhds
    exact tendsto_nhds_unique hl hr
  have hw : w = u := hA hAw
  refine ⟨σ, InnerProductSpace.tendsto_of_weak_of_norm_sq ?_ ?_⟩
  · simpa only [hw] using hweak
  · exact (hn.comp hns).comp hσ.tendsto_atTop
end ContinuousLinearMap
