/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1528SublevelCover
import RicciFlow.Bamler.MetricFlow.PointConvergencePadding
import RicciFlow.Bamler.MetricFlow.PointApproximationFullTimes
import RicciFlow.Bamler.MetricFlow.ChangeOfBasepointCompact

/-! # The radius extension of Theorem 15.28(a)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.28(a)
(`Thm_SS_dimension_bound_limit`), through Proposition 15.26 (`Prop_cover_sublevel_tdrrm`) and
Lemma 15.16(a) (`Lem_tdrrm`(a), l.4741–4745).

`Thm1528RadiusExtensionStatement` (`Thm1528SublevelCover.lean`) asks for a subsequence `φ ∘ ψ`,
a correspondence `C'` and a radius `rad'` on every window of the subsequence that agrees with
every window radius of the original sequence. This file proves it over one child:

* `Thm1528RadiusSelectionStatement` (**child**, `Lem_tdrrm`(a) along a subsequence): a radius
  on every window of `φ ∘ ψ`, for the correspondence `thm1528SubseqCorrespondence`, which is `C`
  reindexed along `Option.map ψ` (cast along the equality of the two families).

Proved here:

* `isLimitRowSlabLimit_subseq`: the reindexed correspondence makes `φ ∘ ψ` a limit-row slab
  limit (`ConvergesWithinOnCompacts.comp_strictMono`);
* `thm1528_radius_agree`: agreement at window times. A window sequence of the subsequence (tail
  `M' ≥ M`) is a sequence of the original window along `σ k = ψ (k + M') - M`
  (`thm1528_window_transport`); padded by a window sequence of the original sequence
  (`pointConvergesWithin_padSubseq`) it converges within the original window, and its radii along
  `σ` are those of the subsequence, so the two limits agree;
* `thm1528RadiusExtension_of_selection`, and the glue `thm1528SublevelCover_of_full_selection`,
  `thm1528Cover_of_full_selection_transfer`.

`Thm1528FullSublevelCoverStatement` stays open: it is the transport of the proved
original-sequence lemma `exists_continuous_eventual_originalRadius_sublevel_cover` to limit rows
(model change `E → ℝⁿ`, time shift, transport of the correspondence and of point convergence).

## Refutation findings

No over-strong quantifier was found. The selection child quantifies the radius over every
window `(a, 0)` and every far tail of the subsequence; one subsequence serves all windows, since
window convergence only shortens the past, and at a regular point any two sequences converging
within a window are compared by that window's smooth convergence (Claim 15.17(b)).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence DifferentialGeometry.PDE.RicciFlow
open scoped ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Transport along heterogeneously equal families -/

/-- Correspondence types over equal families are equal. -/
theorem thm1528_correspondence_type_congr {A : Set ℝ} {I₁ I₂ : Option ℕ → Set ℝ}
    {P₁ : ∀ o, MetricFlowPair.{u} (I₁ o)} {P₂ : ∀ o, MetricFlowPair.{u} (I₂ o)}
    (hI : I₁ = I₂) (hP : HEq P₁ P₂) :
    MetricFlow.Correspondence.{u, u} (fun o => (P₁ o).flow) A =
      MetricFlow.Correspondence.{u, u} (fun o => (P₂ o).flow) A := by
  subst hI
  obtain rfl := eq_of_heq hP
  rfl

/-- Any property of `(I, P, C)` transports along heterogeneous equalities. -/
theorem thm1528_heq_transport {A : Set ℝ} {I₁ I₂ : Option ℕ → Set ℝ}
    {P₁ : ∀ o, MetricFlowPair.{u} (I₁ o)} {P₂ : ∀ o, MetricFlowPair.{u} (I₂ o)}
    (hI : I₁ = I₂) (hP : HEq P₁ P₂)
    {C₁ : MetricFlow.Correspondence.{u, u} (fun o => (P₁ o).flow) A}
    {C₂ : MetricFlow.Correspondence.{u, u} (fun o => (P₂ o).flow) A} (hC : HEq C₁ C₂)
    (Q : ∀ (I : Option ℕ → Set ℝ) (P : ∀ o, MetricFlowPair.{u} (I o)),
      MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A → Prop)
    (h : Q I₂ P₂ C₂) : Q I₁ P₁ C₁ := by
  subst hI
  obtain rfl := eq_of_heq hP
  obtain rfl := eq_of_heq hC
  exact h

/-- **Window convergence transported to a reindexed window.** If `(I₁, P₁, C₁)` is
heterogeneously `(I ∘ κ, P ∘ κ, C.reindex κ)` and `κ ∘ f = g`, then convergence within the
window of `C₁` along `f` is convergence within the window of `C` along `g`. -/
theorem thm1528_window_transport {A W J : Set ℝ} {I : Option ℕ → Set ℝ}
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
    (h : (restrictIndexedCorrespondence (fun o => P₁ (f o)) (C₁.reindex f) W).PointConvergesWithin
      (fun o => (X₁ o).time) (fun o => (X₁ o).point) J) :
    (restrictIndexedCorrespondence (fun o => P (g o)) (C.reindex g) W).PointConvergesWithin
      (fun o => (X o).time) (fun o => (X o).point) J := by
  subst hI
  obtain rfl := eq_of_heq hP
  obtain rfl := eq_of_heq hC
  subst hg
  obtain rfl := eq_of_heq hX
  exact h

/-! ## The subsequence correspondence -/

/-- The time domains of the subsequence family are those of the reindexed family. -/
theorem thm1528_subseq_domains_eq {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y) (φ ψ : ℕ → ℕ) :
    (fun o : Option ℕ => o.elim (Iic (0 : ℝ)) (fun k => Icc (Z ((φ ∘ ψ) k)).shiftStart 0)) =
      fun o => (o.map ψ).elim (Iic (0 : ℝ)) (fun k => Icc (Z (φ k)).shiftStart 0) := by
  funext o
  cases o <;> rfl

/-- The family of the subsequence is heterogeneously the reindexed family. -/
theorem thm1528_subseq_family_heq [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{u} E Y) (φ ψ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ))) :
    HEq (limitRowFamily Z (φ ∘ ψ) R) (fun o : Option ℕ => limitRowFamily Z φ R (o.map ψ)) := by
  refine Function.hfunext rfl fun o o' h => ?_
  obtain rfl := eq_of_heq h
  cases o <;> rfl

/-- The correspondence `C` reindexed along `Option.map ψ`, as a correspondence of the family
of the subsequence `φ ∘ ψ`. -/
def thm1528SubseqCorrespondence [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (ψ : ℕ → ℕ) :
    MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z (φ ∘ ψ) R o).flow)
      (Iic (0 : ℝ)) :=
  cast (thm1528_correspondence_type_congr (thm1528_subseq_domains_eq Z φ ψ)
    (thm1528_subseq_family_heq Z φ ψ R)).symm (C.reindex (Option.map ψ))

/-- The subsequence correspondence is heterogeneously `C.reindex (Option.map ψ)`. -/
theorem thm1528SubseqCorrespondence_heq [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (ψ : ℕ → ℕ) :
    HEq (thm1528SubseqCorrespondence Z φ R C ψ) (C.reindex (Option.map ψ)) :=
  cast_heq _ _

/-- The subsequence is again a limit-row slab limit. -/
theorem isLimitRowSlabLimit_subseq [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    IsLimitRowSlabLimit Z (φ ∘ ψ) R (thm1528SubseqCorrespondence Z φ R C ψ) := by
  obtain ⟨hφ, hR, hfc, hRb, hsing, hcomp, hsep, hconv⟩ := hZ
  have key := thm1528_heq_transport (thm1528_subseq_domains_eq Z φ ψ)
    (thm1528_subseq_family_heq Z φ ψ R) (thm1528SubseqCorrespondence_heq Z φ R C ψ)
    (fun I P C => (∀ t, CompleteSpace (C.Space t)) ∧
      (∀ t, TopologicalSpace.SeparableSpace (C.Space t)) ∧ ConvergesWithinOnCompacts P C ∅)
    ⟨hcomp, hsep, hconv.comp_strictMono hψ⟩
  exact ⟨hφ.comp hψ, hR, hfc, hRb, hsing, key.1, key.2.1, key.2.2⟩

/-! ## Agreement of the subsequence radius with the window radii -/

/-- **Agreement.** A radius `rad'` of the subsequence `φ ∘ ψ` (with the reindexed
correspondence) agrees at window times with every window radius `rad` of the original
sequence: a window sequence of the subsequence, padded by a window sequence of the original
sequence, converges within the original window, and its radii along the subsequence are those
of the subsequence. -/
theorem thm1528_radius_agree [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    {rad' : R.flow.SpaceTime → ℝ≥0∞}
    (hrad' : Thm1528IsFullRadius Z (φ ∘ ψ) R (thm1528SubseqCorrespondence Z φ R C ψ) rad')
    {a : ℝ} {M : ℕ} (hlt : ∀ j, (Z (φ (j + M))).shiftStart < a)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    {rad : R.flow.SpaceTime → ℝ≥0∞} (hrad : IsThm1528Radius Z φ R C M a rad)
    (z : R.flow.SpaceTime) (hsw : (z.time : ℝ) ∈ Ioo a 0) : rad z = rad' z := by
  have hZ' := isLimitRowSlabLimit_subseq hZ hψ
  obtain ⟨N, hN⟩ := IsLimitRowSlabLimit.exists_setting_restrict hlim hZ' a
  obtain ⟨M', hNM', hMM'⟩ : ∃ M', N ≤ M' ∧ M ≤ M' := ⟨max N M, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨hlt', hS'⟩ := hN M' hNM'
  have hne' : ∀ k, ((limitRowWindow Z (φ ∘ ψ) R M' a (some k)).times).Nonempty :=
    fun k => ⟨z.time, hS'.fullyDefined (some k)
      ⟨⟨((hlt' k).trans hsw.1).le, hsw.2.le⟩, hsw⟩⟩
  have hne : ∀ k, ((limitRowWindow Z φ R M a (some k)).times).Nonempty :=
    fun k => ⟨z.time, hS.fullyDefined (some k) ⟨⟨((hlt k).trans hsw.1).le, hsw.2.le⟩, hsw⟩⟩
  obtain ⟨W', hW', hconv', -⟩ := hS'.converges.exists_pointConvergesWithin_of_full_times
    (hS'.ordConnected none) (fun k => hS'.fullyDefined (some k)) hne' hS'.hConcentrated
    (limitRowWindowPoint Z (φ ∘ ψ) R M' a z.time.2 hsw z.point)
  obtain ⟨W, hW, hconv, -⟩ := hS.converges.exists_pointConvergesWithin_of_full_times
    (hS.ordConnected none) (fun k => hS.fullyDefined (some k)) hne hS.hConcentrated
    (limitRowWindowPoint Z φ R M a z.time.2 hsw z.point)
  -- the subsequence indices inside the original tail
  let σ : ℕ → ℕ := fun k => ψ (k + M') - M
  have hσM : ∀ k, σ k + M = ψ (k + M') := fun k => by
    have h1 : k + M' ≤ ψ (k + M') := hψ.id_le (k + M')
    change ψ (k + M') - M + M = ψ (k + M')
    omega
  have hσ : StrictMono σ := fun i j hij => by
    have := hψ (show i + M' < j + M' by omega)
    have := hσM i
    have := hσM j
    omega
  -- the type of a window point at row index `m`
  let Q : ℕ → Type u := fun m =>
    (((Z (φ m)).slabPair).restrict
      (inter_subset_left : Icc (Z (φ m)).shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow.SpaceTime
  let ys : ∀ k, (limitRowWindow Z φ R M a (some (σ k))).flow.SpaceTime := fun k =>
    cast (congrArg Q (hσM k).symm) (W' (some k))
  let Yf : ∀ o, (limitRowWindow Z φ R M a (Option.map σ o)).flow.SpaceTime := fun o =>
    match o with
    | none => W none
    | some k => ys k
  have hX : HEq W' Yf := by
    refine Function.hfunext rfl fun o o' h => ?_
    obtain rfl := eq_of_heq h
    cases o with
    | none =>
      change HEq (W' none) (W none)
      rw [hW', hW]
      rfl
    | some k => exact (cast_heq _ _).symm
  have hg : (fun o => Option.map ψ (Option.map (· + M') o)) =
      fun o => Option.map (· + M) (Option.map σ o) := by
    funext o
    cases o with
    | none => rfl
    | some k => exact congrArg some (hσM k).symm
  have hconvY := thm1528_window_transport (W := Ioo a 0) (J := ∅ ∩ Ioo a 0) C
    (Option.map ψ) (Option.map (· + M')) _ hg (thm1528_subseq_domains_eq Z φ ψ)
    (thm1528_subseq_family_heq Z φ ψ R) (thm1528SubseqCorrespondence_heq Z φ R C ψ) hX hconv'
  have hXW : (fun o : Option ℕ => match o with
      | none => W none
      | some n => W (some n)) = W := by
    funext o
    cases o <;> rfl
  have hconvX := (pointConvergesWithin_congr hXW (∅ ∩ Ioo a 0)).mpr hconv
  have hpad := pointConvergesWithin_padSubseq (limitRowWindowCorrespondence Z φ R C M a)
    (W none) (fun n => W (some n)) hσ ys hconvX hconvY
  have h1 := hrad z hsw (fun o => match o with
      | none => W none
      | some n => padSubseq ys (fun n => W (some n)) n) hW hpad
  have h2 := hrad' a M' hlt' hS' z hsw W' hW' hconv'
  have hcast : ∀ (m m' : ℕ) (h : m' = m) (x : Q m'),
      curvatureRadius (Z (φ m)).S (cast (congrArg Q h) x).point.val
          ((Z (φ m)).T + ((cast (congrArg Q h) x).time : ℝ)) =
        curvatureRadius (Z (φ m')).S x.point.val ((Z (φ m')).T + (x.time : ℝ)) := by
    rintro m m' rfl x
    rfl
  refine tendsto_nhds_unique ((h1.comp hσ.tendsto_atTop).congr fun k => ?_) h2
  simp only [Function.comp_apply, padSubseq_apply hσ]
  exact hcast _ _ (hσM k).symm (W' (some k))

/-! ## The child and the headlines -/

variable (E) in
/-- **Child: `Lem_tdrrm`(a) along a subsequence** (Bamler III, arXiv:2009.03243v2,
`RF-30-arxiv-2.tex`, Lemma 15.16(a), l.4741–4745, proof l.4770–4870). Every limit-row slab limit
`(φ, R, C)` has a subsequence `φ ∘ ψ` and a function `r̃_Rm` on `R` that is the limit of the row
curvature radii along every sequence converging, within every window `(a, 0)` of every far tail
of the subsequence (with the correspondence `C` reindexed along `ψ`), to a point at a window
time. *Why true:* this is `Lem_tdrrm`(a) for the subsequence. At a singular point the radii tend
to `0` along the whole sequence (Claim 15.17(a) and `Cl_rrm_conv_pt`(a)); at a regular point two
sequences converging to it have the same `liminf` and `limsup` of radii (Claim 15.17(b)); a
diagonal subsequence over a countable dense set and the `1`-Lipschitz bound of `r_Rm` give the
limit everywhere. The windows only weaken the convergence by shortening the past, and any two
sequences converging within a window `(a, 0)` to a regular point are compared in that window's
own smooth convergence, so one subsequence serves every window. The repository proves the same
selection for original sequences (`CanonicalOriginalRadiusSourceCoverAtlas`, its radius clause);
the limit-row form needs the model change and the time shift. -/
def Thm1528RadiusSelectionStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ rad' : R.flow.SpaceTime → ℝ≥0∞,
        Thm1528IsFullRadius Z (φ ∘ ψ) R (thm1528SubseqCorrespondence Z φ R C ψ) rad'

/-- **`Thm1528RadiusExtensionStatement` over the selection child.** The correspondence of the
subsequence is `C` reindexed along `ψ` (`isLimitRowSlabLimit_subseq`), and the selected radius
agrees with every window radius of the original sequence (`thm1528_radius_agree`). -/
theorem thm1528RadiusExtension_of_selection
    (hsel : Thm1528RadiusSelectionStatement.{u} E) :
    Thm1528RadiusExtensionStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ
  obtain ⟨ψ, hψ, rad', hrad'⟩ := hsel Y Z hlim φ R C hZ
  exact ⟨ψ, thm1528SubseqCorrespondence Z φ R C ψ, hψ, isLimitRowSlabLimit_subseq hZ hψ, rad',
    hrad', fun a M hlt hS rad hrad z hz => thm1528_radius_agree hlim hZ hψ hrad' hlt hS hrad z hz⟩

/-- **Proposition 15.26 on the window over the full proposition and the selection child.** -/
theorem thm1528SublevelCover_of_full_selection {n Δ : ℕ}
    (hfull : Thm1528FullSublevelCoverStatement.{u} E n Δ)
    (hsel : Thm1528RadiusSelectionStatement.{u} E) :
    Thm1528SublevelCoverStatement.{u} E n Δ :=
  thm1528SublevelCover_of_children hfull (thm1528RadiusExtension_of_selection hsel)

/-- **Theorem 15.28(a) over the full proposition, the selection child and the radius
transfer.** -/
theorem thm1528Cover_of_full_selection_transfer {n Δ : ℕ}
    (hfull : Thm1528FullSublevelCoverStatement.{u} E n Δ)
    (hsel : Thm1528RadiusSelectionStatement.{u} E)
    (htr : LimitRowWindowRadiusTransferStatement.{u} E) : Thm1528CoverStatement.{u} E n Δ :=
  thm1528Cover_of_grandchildren hfull (thm1528RadiusExtension_of_selection hsel) htr

end RicciFlow.Bamler.Structure
