/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularScaleStatements
import RicciFlow.Bamler.Structure.LimitRowRegularStarChart
import RicciFlow.Bamler.Structure.LimitRowWindowRowChart
import RicciFlow.Bamler.Structure.LimitRowRegularStarParabolic
import RicciFlow.Bamler.Structure.LimitRowStarDim
import RicciFlow.Bamler.Structure.Thm1528SublevelCoverProof
import RicciFlow.Bamler.Structure.BadRowSlabSettingTransfer
import RicciFlow.Bamler.MetricFlow.SmoothSetTimeRestriction
import RicciFlow.Bamler.MetricFlow.Lemma923ChartExport
import RicciFlow.Bamler.MetricFlow.RegularChartTimeRestriction

/-! # Varying-age limits of regular-scale row points lie in `ℛ_{-a}`, import-clean

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, Definition 9.30 and `Thm_smooth_convergence`
(Theorem 9.31(a), l.5430–5431; journal 9.20, 9.21), Lemma 9.23 (`Lem_smooth_conv_local`).

`limitRowRegularScaleLimitSlice'` proves `LimitRowRegularScaleLimitSliceStatement' E`
(`LimitRowRegularScaleStatements.lean`): row points at ages `s k → a > 0` with `r_Rm ≥ ρ` that
converge within `C` to `p` give `p ∈ ℛ_{-a}`, in a chart of dimension `dim E`. The proof is that
of `limitRowRegularScaleLimitSlice` (`LimitRowRegularScaleSlice.lean`), which already allowed
varying times, re-routed through import-clean modules: the window family
(`limitRowAlongWindowFamily'`, a copy of `limitRowAlongWindowFamily`) and its transport lemma
(`lrsv_window_transport_symm`, a copy of `selbr_window_transport_symm`) are ported here, and
the chart realization is `limitRowWindowChartRealization_of_children limitRowWindowRowChart
limitRowWindowParabolicNeighborhood` (the body of `limitRowWindowChartRealization`). The
potential floor is not used; no use of `ℛ = ℛ*` or `Cor_RRstar_RR`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The converse of `thm1528_window_transport` (a copy of `selbr_window_transport_symm`). -/
theorem lrsv_window_transport_symm {A W J : Set ℝ} {I : Option ℕ → Set ℝ}
    {P : ∀ o, MetricFlowPair.{u} (I o)}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A)
    (κ f g : Option ℕ → Option ℕ) (hg : (fun o => κ (f o)) = g)
    {I₁ : Option ℕ → Set ℝ} {P₁ : ∀ o, MetricFlowPair.{u} (I₁ o)}
    {C₁ : MetricFlow.Correspondence.{u, u} (fun o => (P₁ o).flow) A}
    (hI : I₁ = fun o => I (κ o)) (hP : HEq P₁ (fun o => P (κ o)))
    (hC : HEq C₁ (C.reindex κ))
    {X₁ : ∀ o, ((P₁ (f o)).restrict (inter_subset_left : I₁ (f o) ∩ W ⊆ _)).flow.SpaceTime}
    {X : ∀ o, ((P (g o)).restrict (inter_subset_left : I (g o) ∩ W ⊆ _)).flow.SpaceTime}
    (hX : HEq X₁ X)
    (h : (restrictIndexedCorrespondence (fun o => P (g o)) (C.reindex g) W).PointConvergesWithin
      (fun o => (X o).time) (fun o => (X o).point) J) :
    (restrictIndexedCorrespondence (fun o => P₁ (f o)) (C₁.reindex f) W).PointConvergesWithin
      (fun o => (X₁ o).time) (fun o => (X₁ o).point) J := by
  subst hI
  obtain rfl := eq_of_heq hP
  obtain rfl := eq_of_heq hC
  subst hg
  obtain rfl := eq_of_heq hX
  exact h

/-- **The window family of converging row points** (a copy of `limitRowAlongWindowFamily`). -/
theorem limitRowAlongWindowFamily' :
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (τ : ℕ → ℝ) (x : ∀ j, (Z (φ (κ j))).M)
        (p : R.flow.SpaceTime), (p.time : ℝ) < 0 → LimitRowAlongPointsConverge C κ τ x p →
      ∃ M : ℕ, (∀ j, (Z (φ (κ (j + M)))).shiftStart < (p.time : ℝ) - 1) ∧
        Setting (limitRowWindow Z (φ ∘ κ) R M ((p.time : ℝ) - 1))
          (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) M
            ((p.time : ℝ) - 1)) (∅ ∩ Ioo ((p.time : ℝ) - 1) 0)
          (bamlerHn (Module.finrank ℝ E)) ∧
        ∃ X : ∀ o, (limitRowWindow Z (φ ∘ κ) R M ((p.time : ℝ) - 1) o).flow.SpaceTime,
          (R.flow.restrictSpaceTimeEquiv inter_subset_right (X none)).val = p ∧
          (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) M
            ((p.time : ℝ) - 1)).PointConvergesWithin (fun o => (X o).time)
            (fun o => (X o).point) (∅ ∩ Ioo ((p.time : ℝ) - 1) 0) ∧
          ∀ k, ((X (some k)).time : ℝ) = τ (k + M) ∧
            ((X (some k)).point.val : (Z (φ (κ (k + M)))).M) = x (k + M)
 := by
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
  have h4 := lrsv_window_transport_symm (W := Ioo a 0) (J := ∅ ∩ Ioo a 0) C
    (Option.map κ) (Option.map (· + M)) G rfl
    (thm1528_subseq_domains_eq Z φ κ) (thm1528_subseq_family_heq Z φ κ R)
    (thm1528SubseqCorrespondence_heq Z φ R C κ) hX₁ h3
  exact ⟨X₁, rfl, h4, fun k => (hxs (k + M))⟩

/-- **Within-`C` limits of row points have the limit of their times.** -/
theorem LimitRowAlongPointsConverge.time_eq [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {κ : ℕ → ℕ} {τ : ℕ → ℝ} {c : ℝ} (hτ : Tendsto τ atTop (𝓝 c))
    {x : ∀ n, (Z (φ (κ n))).M} {p : R.flow.SpaceTime}
    (hp : LimitRowAlongPointsConverge C κ τ x p) : (p.time : ℝ) = c := by
  obtain ⟨xs, hxs, hc⟩ := hp
  have h := ((MetricFlow.Correspondence.pointConvergesWithin_iff _ _ _ _).1 hc).1
  exact tendsto_nhds_unique h (hτ.congr fun n => (hxs n).1.symm)

/-- **Varying-age limits of row points with a radius floor lie in `ℛ_{-a}`, in a chart of
dimension `dim E`** (Definition 9.30, Theorem 9.31(a)). -/
theorem limitRowRegularScaleLimitSlice' : LimitRowRegularScaleLimitSliceStatement'.{u} E := by
  intro _ Y Z hlim φ R C hZ a ha ρ hρ κ hκ sa hsa x hx p hp
  have hR : R.times = Iic 0 := hZ.2.1
  have hpt : (p.time : ℝ) = -a := hp.time_eq hsa.neg
  have hp0 : (p.time : ℝ) < 0 := by rw [hpt]; linarith
  obtain ⟨M', hlt', hS', X, hX0, hXc, hXk⟩ :=
    limitRowAlongWindowFamily' Y Z hlim φ R C hZ κ hκ (fun k => -sa k) x p hp0 hp
  have hZ' := isLimitRowSlabLimit_subseq hZ hκ
  -- the radius floor along the window family
  have hfloor : ∀ k, ENNReal.ofReal ρ ≤ curvatureRadius (Z ((φ ∘ κ) (k + M'))).S
      (limitRowWindowRowPoint Z (φ ∘ κ) R M' ((p.time : ℝ) - 1) k (X (some k)))
      ((Z ((φ ∘ κ) (k + M'))).T + (X (some k)).time) := fun k => by
    have h := (hx (k + M')).1
    have e1 : ((X (some k)).time : ℝ) = -sa (k + M') := (hXk k).1
    rw [sub_eq_add_neg, ← e1, ← (hXk k).2] at h
    exact h
  have hpos : 0 < liminf (fun k => curvatureRadius (Z ((φ ∘ κ) (k + M'))).S
      (limitRowWindowRowPoint Z (φ ∘ κ) R M' ((p.time : ℝ) - 1) k (X (some k)))
      ((Z ((φ ∘ κ) (k + M'))).T + (X (some k)).time)) atTop :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.2 hρ)
      (le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall hfloor))
  obtain ⟨r, α, hr, hα, hc⟩ := (limitRowWindowChartRealization_of_children limitRowWindowRowChart
    limitRowWindowParabolicNeighborhood) Y Z hlim (φ ∘ κ) R
    (thm1528SubseqCorrespondence Z φ R C κ) hZ' ((p.time : ℝ) - 1) M' hS' X hXc hpos
  have hIn : ∀ o, (limitRowWindow Z (φ ∘ κ) R M' ((p.time : ℝ) - 1) o).times.Nontrivial :=
    fun o => hS'.nontrivial_times o ⟨(X o).time, (X o).time.2⟩
  -- Definition 9.30: the window point of `p` lies in `ℛ*`
  have hsm : X none ∈ smoothSet (limitRowWindowCorrespondence Z (φ ∘ κ) R
      (thm1528SubseqCorrespondence Z φ R C κ) M' ((p.time : ℝ) - 1))
      (∅ ∩ Ioo ((p.time : ℝ) - 1) 0) hS'.ordConnected_times hIn
      hS'.regularPartsCompatible' :=
    isSmoothAt_of_eventually_chart_bounds X hXc (limitRowWindow_htop (X none)) hr hα hc
  -- Theorem 9.31(a), `ℛ* ⊂ ℛ`, in the window flow
  have hregW : X none ∈ (limitRowWindow Z (φ ∘ κ) R M' ((p.time : ℝ) - 1) none).flow.regularPart :=
    (lemma923_chart_uniform_bounded hS' _ _ _ (X none) hsm (limitRowWindow_htop (X none))).1
  -- back to `R`
  have hmem : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hR]; exact h
  have hJ : ((Iic (0 : ℝ) ∩ Ioo ((p.time : ℝ) - 1) 0) ∩ R.times).OrdConnected :=
    (ordConnected_Iic.inter ordConnected_Ioo).inter (by rw [hR]; exact ordConnected_Iic)
  have hopen : IsOpen (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo ((p.time : ℝ) - 1) 0) ∩ R.times) :
      Set R.times) := by
    have he : (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo ((p.time : ℝ) - 1) 0) ∩ R.times) : Set R.times) =
        {t : R.times | ((p.time : ℝ) - 1) < (t : ℝ)} ∩ {t : R.times | (t : ℝ) < 0} := by
      ext t
      exact ⟨fun h => ⟨h.1.2.1, h.1.2.2⟩,
        fun h => ⟨⟨(show (t : ℝ) < 0 from h.2).le, h.1, h.2⟩, t.2⟩⟩
    rw [he]
    exact (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  have hleft : ∀ t : ((Iic (0 : ℝ) ∩ Ioo ((p.time : ℝ) - 1) 0) ∩ R.times : Set ℝ),
      IsLeftAccumulationTime ((Iic (0 : ℝ) ∩ Ioo ((p.time : ℝ) - 1) 0) ∩ R.times) t := by
    intro t
    have h1 : ((p.time : ℝ) - 1) < (t : ℝ) := t.2.1.2.1
    have h2 : (t : ℝ) < 0 := t.2.1.2.2
    refine isLeftAccumulationTime_of_ordConnected hJ t
      ⟨⟨(((p.time : ℝ) - 1) + t) / 2, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩, ?_⟩
    · exact show (((p.time : ℝ) - 1) + t) / 2 ≤ 0 by linarith
    · linarith
    · linarith
    · exact hmem _ (by linarith)
    · exact show (((p.time : ℝ) - 1) + t) / 2 < (t : ℝ) by linarith
  have hpreg : p ∈ R.flow.regularPart := by
    have h := (isRegularPoint_restrict_iff (F := R.flow) inter_subset_right hJ hopen hleft
      (X none)).mp hregW
    rw [← hX0]
    exact h
  -- the window point of `p` is `X none`
  have hsw : (p.time : ℝ) ∈ Ioo ((p.time : ℝ) - 1) 0 := ⟨by linarith, hp0⟩
  have hXw :
      limitRowWindowPoint Z (φ ∘ κ) R M' ((p.time : ℝ) - 1) p.time.2 hsw p.point = X none := by
    apply (R.flow.restrictSpaceTimeEquiv inter_subset_right).injective
    apply Subtype.ext
    rw [hX0]
    rfl
  -- a chart through `p`, of dimension `dim E`
  obtain ⟨c, hc', q, hq⟩ := hpreg
  have hcq : c.toSpaceTime q ∈ limitRowStar Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ)
      M' ((p.time : ℝ) - 1) hS'.ordConnected_times hIn hS'.regularPartsCompatible' := by
    rw [hq]
    refine ⟨hsw, ?_⟩
    rw [hXw]
    exact hsm
  have hdimc : c.dim = Module.finrank ℝ E :=
    limitRowStarDim Y Z hlim (φ ∘ κ) R _ hZ' ((p.time : ℝ) - 1) M' hlt' hS' _ hIn _ c q hcq
  obtain ⟨y, s⟩ := q
  have hs : (s : ℝ) = -a := by
    rw [← hpt, ← hq]
    rfl
  have hmemo : -a ∈ c.openTimes := ⟨hs ▸ s.2, by rw [← hpt]; exact hc'⟩
  refine MetricFlow.SliceManifold.mem_range_coe_iff.2 ⟨c, ⟨hmemo, hdimc⟩, y, ?_⟩
  refine Eq.trans ?_ hq
  exact congrArg (fun s' => c.toSpaceTime (y, s')) (Subtype.ext hs.symm)

end RicciFlow.Bamler.Structure
