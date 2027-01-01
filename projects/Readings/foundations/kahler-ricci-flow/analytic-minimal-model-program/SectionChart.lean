/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.SectionVolume

/-! # Separate the sections that vanish on a chart -/

open Metric Filter Set

namespace MeasureTheory

variable {Z ι : Type*} [TopologicalSpace Z]
  {u : Z → ℝ} {ρ : ι → Z → ℝ} {a : ι → ℝ}
  {d : ℕ} {φ : (Fin d → ℂ) → Z} {α : Fin d → ℝ}

/-- After reordering, the first d sections are coordinate factors or
zero-discrepancy placeholders. The remaining sections have no zeros
on this closed polydisk. -/
def IsDivisorChart (ρ : ι → Z → ℝ) (a : ι → ℝ) (φ : (Fin d → ℂ) → Z)
    (α : Fin d → ℝ) : Prop :=
  let K := closedBall (0 : Fin d → ℂ) 1
  ContinuousOn φ K ∧ ∃ (r : ℕ) (e : (Fin d ⊕ Fin r) ≃ ι) (w : Fin d → (Fin d → ℂ) → ℝ),
    (∀ i, ContinuousOn (w i) K) ∧ (∀ i, α i = a (e (.inl i))) ∧
    ∀ z ∈ K, (∀ i, 0 < w i z ∧
      (α i = 0 ∨ ρ (e (.inl i)) (φ z) = w i z * ‖z i‖ ^ 2)) ∧
      ∀ j, 0 < ρ (e (.inr j)) (φ z)

/-- Each discrepancy in the chart is an actual discrepancy from the list. -/
theorem IsDivisorChart.discrepancy (chart : IsDivisorChart ρ a φ α)
    (data : HasDivisorWeights u ρ a) (i : Fin d) : -1 < α i := by
  obtain ⟨_, _, _, _, _, eq, _⟩ := chart
  rw [eq]
  exact data.discrepancy _

/-- The nonvanishing factors give one continuous positive coefficient
on the entire closed polydisk times the closed parameter interval. -/
theorem IsDivisorChart.split [Fintype ι]
    (chart : IsDivisorChart ρ a φ α)
    (data : HasDivisorWeights u ρ a) :
    let K := closedBall (0 : Fin d → ℂ) 1
    ∃ (w : Fin d → (Fin d → ℂ) → ℝ) (U : (Fin d → ℂ) × ℝ → ℝ),
      (∀ i, ContinuousOn (w i) K) ∧ (∀ i z, z ∈ K → 0 < w i z) ∧
      ContinuousOn U (K ×ˢ Icc 0 1) ∧ (∀ p ∈ K ×ˢ Icc 0 1, 0 < U p) ∧
      ∀ z ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, sectionVolume u ρ a t (φ z) =
        U (z, t) * ∏ i, (w i z * ‖z i‖ ^ 2 + t) ^ α i := by
  obtain ⟨cp, r, e, w, cw, eq, pos⟩ := chart
  let K := closedBall (0 : Fin d → ℂ) 1
  let D := K ×ˢ Icc (0 : ℝ) 1
  have cf : ContinuousOn (fun p => φ p.1) D :=
    cp.comp continuous_fst.continuousOn (fun _ hp => hp.1)
  have hp (j : Fin r) (p) (h : p ∈ D) : 0 < ρ (e (.inr j)) (φ p.1) + p.2 :=
    add_pos_of_pos_of_nonneg ((pos p.1 h.1).2 j) h.2.1
  refine ⟨w, fun p => u (φ p.1) * ∏ j, (ρ (e (.inr j)) (φ p.1) + p.2) ^ a (e (.inr j)),
    cw, fun i z hz => ((pos z hz).1 i).1, ?_, ?_, ?_⟩
  · exact (data.continuous.comp_continuousOn cf).mul (continuousOn_finsetProd _ fun j _ =>
      (((data.sections _).comp_continuousOn cf).add continuous_snd.continuousOn).rpow_const
        fun p h => Or.inl (hp j p h).ne')
  · exact fun p h => mul_pos (data.positive _) (Finset.prod_pos fun j _ =>
      Real.rpow_pos_of_pos (hp j p h) _)
  intro z hz t _
  unfold sectionVolume
  rw [← e.prod_comp (fun i => (ρ i (φ z) + t) ^ a i), Fintype.prod_sum_type, mul_comm _ (∏ j,
    (ρ (e (.inr j)) (φ z) + t) ^ a (e (.inr j))), ← mul_assoc]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← eq]
  rcases ((pos z hz).1 i).2 with h | h
  · simp [h]
  · rw [h]

end MeasureTheory
