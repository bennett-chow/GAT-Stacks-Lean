/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularComparisonAfterFinitePrefix
import RicciFlow.VolumeDichotomy.ClosedStableOpenSubsequence
import RicciFlow.Bamler.MetricFlow.ConvergenceChartAtlas
import RicciFlow.Bamler.MetricFlow.ParabolicLimitExtensionBasic

/-! # A subsequence with a stable smooth locus on the prescribed correspondence -/

noncomputable section
open Set Filter Function TopologicalSpace Bamler Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Topology NNReal ENNReal
universe u v
namespace RicciFlow.VolumeDichotomy

/-- With no last time, the convergence locus of the chosen correspondence is open
in the regular spacetime. A single strictly increasing choice of original rows
makes that locus invariant under all further extractions. -/
theorem closedSmoothSet_stable_on_one_subsequence {I : Option ℕ → Set ℝ}
    (P : ∀ o, MetricFlowPair.{u} (I o)) {A J : Set ℝ}
    (C : Correspondence.{u, v} (fun o => (P o).flow) A) {H : ℝ≥0} (setting : Setting P C J H)
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hc : RegularPartsCompatible P)
    (later : ∀ z : (P none).flow.SpaceTime, ∃ s ∈ I none, (z.time : ℝ) < s) :
    let U (σ : ℕ → ℕ) := smoothSet (P := fun o => P (o.map σ)) (C.reindex (Option.map σ)) J
      (fun o => hI (o.map σ)) (fun o => hIn (o.map σ)) (fun o => hc (o.map σ))
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ κ : ℕ → ℕ, StrictMono κ → U (σ ∘ κ) = U σ := by
  intro U
  let : SecondCountableTopology (P none).flow.regularPart :=
    (P none).flow.secondCountableTopology_regularPart_of_ordConnected (hI none) (hIn none)
  let V (σ : ℕ → ℕ) := (Subtype.val : (P none).flow.regularPart → _) ⁻¹' U σ
  have domain (σ : ℕ → ℕ) (hσ : StrictMono σ) :
      IsOpen (U σ) ∧ U σ ⊆ (P none).flow.regularPart := by
    let S := setting.comp_strictMono hσ
    exact a1_open_of_export S _ _ _ (lemma923_chart_uniform_bounded S _ _ _) (fun z _ => later z)
  have finitePrefix (σ : ℕ → ℕ) (n : ℕ) : U (fun i => σ (n + i)) ⊆ U σ := by
    rw [show (fun i => σ (n + i)) = σ ∘ (· + n) from funext fun i => congrArg σ (Nat.add_comm n i)]
    intro z hz
    have past : ¬ IsGreatest (I none) (z.time : ℝ) := by
      obtain ⟨s, hs, lt⟩ := later z
      exact fun top => lt.not_ge (top.2 hs)
    apply closedSmoothAt_of_finite_prefix (fun o => P (o.map σ)) (C.reindex (Option.map σ))
      _ _ _ z past n
    obtain ⟨w⟩ := hz
    exact ⟨{ scale := w.scale
             scale_pos := w.scale_pos
             point := w.point
             converges := (pointConvergesWithin_reindex_map_map_iff z w.point).mpr w.converges
             regular := w.regular
             unscathed := w.unscathed
             curvature := w.curvature
             volume := w.volume
             terminal := fun top => (past top).elim }⟩
  obtain ⟨σ, hσ, stable⟩ := exists_strictMono_with_stable_open_locus V
    (fun τ hτ => (domain τ hτ).1.preimage continuous_subtype_val)
    (fun _ _ _ hκ => preimage_mono (smoothSet_reindex_subset_comp hκ))
    (fun τ _ n => preimage_mono (finitePrefix τ n))
  refine ⟨σ, hσ, fun κ hκ => le_antisymm ?_ (smoothSet_reindex_subset_comp hκ)⟩
  intro z hz
  let w : (P none).flow.regularPart := ⟨z, (domain _ (hσ.comp hκ)).2 hz⟩
  have hw : w ∈ V (σ ∘ κ) := hz
  rw [stable κ hκ] at hw
  exact hw

end RicciFlow.VolumeDichotomy
