/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowAlongCaptureScalarPiece
import RicciFlow.Bamler.Structure.BadRowSlabSettingTransfer

/-! # The window child of the scalar capture

`limitRowAlongWindowFamily` proves `LimitRowAlongWindowFamilyStatement E`
(`LimitRowAlongCaptureScalarPiece.lean`): row points converging within a limit-row
correspondence along `κ` to a point `p` with `t(p) < 0` form, along a far tail `M`, a window
family of `(φ ∘ κ, M)` on `(t(p) - 1, 0)` in a window `Setting`.

*Proof.* The `Setting` tails come from `IsLimitRowSlabLimit.exists_setting_restrict` for the
subsequence; the times `τ j → t(p)` lie in the window from some index on. The convergence passes
to the tail (`comp_strictMono`), to the window
(`restrictCorrespondence_pointConvergesWithin_of_mem`), and is transported to the window
correspondence of the subsequence (`selbr_window_transport_symm`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The window child**, proved. -/
theorem limitRowAlongWindowFamily : LimitRowAlongWindowFamilyStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ κ hκ τ x p hp0 hconv
  obtain ⟨xs, hxs, hc⟩ := hconv
  set a : ℝ := (p.time : ℝ) - 1 with ha
  have hZ' := isLimitRowSlabLimit_subseq hZ hκ
  obtain ⟨N, hN⟩ := IsLimitRowSlabLimit.exists_setting_restrict hlim hZ' a
  have hxt : Tendsto (fun n => ((xs n).time : ℝ)) atTop (𝓝 (p.time : ℝ)) := hc.1
  have hτ : Tendsto τ atTop (𝓝 (p.time : ℝ)) := hxt.congr fun n => (hxs n).1
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
    (hτ.eventually (Ioo_mem_nhds (by linarith : a < (p.time : ℝ)) hp0))
  obtain ⟨hlt, hS⟩ := hN (max N N₂) (le_max_left _ _)
  refine ⟨max N N₂, hlt, hS, ?_⟩
  set M := max N N₂ with hM
  have hσ : StrictMono (fun k : ℕ => k + M) := fun _ _ h => Nat.add_lt_add_right h M
  have h1 := hc.comp_strictMono hσ
  have htW : ∀ o : Option ℕ, (((MetricFlow.SmoothConvergence.extend
      (P := fun o => limitRowFamily Z φ R (o.map κ)) p xs (o.map (· + M))).time : ℝ)) ∈
      Ioo a 0 := by
    intro o
    cases o with
    | none =>
      change (p.time : ℝ) ∈ Ioo a 0
      exact ⟨by linarith [ha], hp0⟩
    | some k =>
      change ((xs (k + M)).time : ℝ) ∈ Ioo a 0
      rw [(hxs (k + M)).1]
      exact hN₂ _ (le_trans (le_max_right N N₂) (Nat.le_add_left _ _))
  have h2 := restrictCorrespondence_pointConvergesWithin_of_mem
    (fun o => limitRowFamily Z φ R ((o.map (· + M)).map κ)) _ (Ioo a 0) _ htW _ ∅ h1
  let G : Option ℕ → Option ℕ := fun o => Option.map κ (Option.map (· + M) o)
  let Xb : ∀ o, ((limitRowFamily Z φ R (G o)).restrict
      (inter_subset_left : _ ∩ Ioo a 0 ⊆ _)).flow.SpaceTime := fun o =>
    ⟨⟨((MetricFlow.SmoothConvergence.extend
        (P := fun o => limitRowFamily Z φ R (o.map κ)) p xs (o.map (· + M))).time : ℝ),
      ⟨⟨(limitRowFamily Z φ R (G o)).subset (MetricFlow.SmoothConvergence.extend
        (P := fun o => limitRowFamily Z φ R (o.map κ)) p xs (o.map (· + M))).time.2, htW o⟩,
        (MetricFlow.SmoothConvergence.extend
          (P := fun o => limitRowFamily Z φ R (o.map κ)) p xs (o.map (· + M))).time.2⟩⟩,
      (MetricFlow.SmoothConvergence.extend
        (P := fun o => limitRowFamily Z φ R (o.map κ)) p xs (o.map (· + M))).point⟩
  have h3 : (restrictIndexedCorrespondence (fun o => limitRowFamily Z φ R (G o)) (C.reindex G)
      (Ioo a 0)).PointConvergesWithin (fun o => (Xb o).time) (fun o => (Xb o).point)
      (∅ ∩ Ioo a 0) := h2
  let X₁ : ∀ o, (limitRowWindow Z (φ ∘ κ) R M a o).flow.SpaceTime := fun o =>
    match o with
    | none => Xb none
    | some k => Xb (some k)
  have hX₁ : HEq X₁ Xb := by
    refine Function.hfunext rfl fun o o' h => ?_
    obtain rfl := eq_of_heq h
    cases o <;> rfl
  have h4 := selbr_window_transport_symm (W := Ioo a 0) (J := ∅ ∩ Ioo a 0) C
    (Option.map κ) (Option.map (· + M)) G rfl
    (thm1528_subseq_domains_eq Z φ κ) (thm1528_subseq_family_heq Z φ κ R)
    (thm1528SubseqCorrespondence_heq Z φ R C κ) hX₁ h3
  exact ⟨X₁, rfl, h4, fun k => (hxs (k + M))⟩

end RicciFlow.Bamler.Structure
