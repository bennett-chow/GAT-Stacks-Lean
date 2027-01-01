/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.TangentFixedRescaling
import RicciFlow.Bamler.MetricFlow.EuclideanFlowTangent
import RicciFlow.Bamler.MetricFlow.PairVaryingSubsequence

/-! # Replacing approximating pairs on expanding time windows

Only the presenting rows are changed. Every replacement agrees by a
measure-preserving flow isometry on its own window, and produces the
same specified limit pair on the normalized past.
-/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
universe u v

/-- A convergence theorem for varying source windows. The native target
has its original time set, kernels and distinguished conjugate flow.
Exceptional times of the source pair isometries are permitted. -/
theorem exists_closed_window_convergence_of_isometric_rows
    {I W : ℕ → Set ℝ} {J A : Set ℝ} (P : ∀ n, MetricFlowPair.{u} (I n))
    (Q : MetricFlowPair.{u} J) (hJ : J.OrdConnected)
    (C : Correspondence.{u, v} (fun o => (varyingFamily P Q o).flow) A)
    (h : ConvergesWithinOnCompacts (varyingFamily P Q) C ∅)
    (σ : ℕ → ℕ) (hσ : Tendsto σ atTop atTop)
    (inc : ∀ n, W n ⊆ I (σ n)) (X : ∀ n, MetricFlowPair.{u} (W n))
    (e : ∀ n, AEIsometry ((P (σ n)).restrict (inc n)) (X n))
    (hex : ∀ a b : ℝ, Icc a b ⊆ J → ∀ᶠ n in atTop, Icc a b ⊆ W n) :
    ∃ D : Correspondence.{u, u} (fun o => (varyingFamily X Q o).flow) J,
      (∀ t, CompleteSpace (D.Space t)) ∧ (∀ t, SeparableSpace (D.Space t)) ∧
        D.times none = Q.times ∧ ConvergesWithinOnCompacts (varyingFamily X Q) D ∅ := by
  apply exists_convergesWithinOnCompacts (varyingFamily X Q) hJ ∅
  intro a b hab ε hε
  have H := h a b hab
  have hsmall := hσ.eventually (H.2.2.eventually_lt_const hε)
  have hdom := hσ.eventually H.2.1
  filter_upwards [hex a b hab,hsmall,hdom] with n hW hn hI
  let hIW := hW.trans (inc n)
  let u := ((restrictRestrictIsometry (P (σ n)) (inc n) hW).symm).trans
    ((e n).restrictWindow hW hW)
  have he : ((P (σ n)).restrict hIW).IsAEIsometricOn ((X n).restrict hW) ∅ :=
    ⟨u,empty_subset _⟩
  have hd := fDistance_restrict_le_fDistanceWithin (J := ∅) (varyingFamily P Q) C
    (σ n) hI.1 hab H.1
  refine ⟨hW,?_⟩
  simp only [empty_inter] at hd hn ⊢
  change ((X n).restrict hW).fDistance (Q.restrict hab) ∅ < ε
  rw [← he.fDistance_eq_left (Q.restrict hab)]
  exact hd.trans_lt hn

/-- Exhaustion of the normalized past by the original integer-depth slabs.
The statement also covers empty compact time intervals. -/
theorem eventually_Icc_subset_zero_integer_window (a b : ℝ) (hab : Icc a b ⊆ Iic (0 : ℝ)) :
    ∀ᶠ n : ℕ in atTop, Icc a b ⊆ Icc (-((n : ℝ)+1)) 0 := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop (-a))]
    with n hn t ht
  exact ⟨by linarith [ht.1],hab ht⟩

end RicciFlow.VolumeDichotomy
