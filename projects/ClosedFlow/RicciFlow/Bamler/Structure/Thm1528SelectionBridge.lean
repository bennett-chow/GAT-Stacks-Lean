/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1528SublevelCoverProof
import RicciFlow.Bamler.Structure.Thm1560LocalSurvivalProof
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitSubseqStarCoverUnif
import RicciFlow.Bamler.MetricFlow.SubseqRadiusSelection
import RicciFlow.Bamler.MetricFlow.SublevelCoverCore

/-! # The window radius selection of `Lem_tdrrm`(a), through the abstract diagonal

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Lemma 15.16(a) (`Lem_tdrrm`(a),
l.4741–4745, proof l.4770–4870, `Cl_tdrrm_Q` l.4818–4823, the extension claim l.4834) and
Proposition 15.26 (`Prop_cover_sublevel_tdrrm`, l.4931–4945) with Theorem 15.28(a)
(`Thm_SS_dimension_bound_limit`).

## The window clause

`SelbrWindowConv Z φ R C ρr κ z v`: along the subsequence `φ ∘ κ` (with the correspondence
`thm1528SubseqCorrespondence Z φ R C κ`, i.e. `C` reindexed along `κ`), on every window
`(a, 0)` of every tail `M` with its `Setting`, along every family converging within the window
correspondence to `z`, the row radii `ρr` converge to `v`. Two row radii are used:

* `selbrRowRadius Z` — `r_Rm` of the original row flow at the untranslated time `Tᵢ + t`; the
  clause for all `z` is `Thm1528IsFullRadius` (`thm1528IsFullRadius_of_forall`);
* `selbrSlabRadius Z R` — `r_Rm` of the window row `limitRowWindowNashSupportRow'` on its own
  slab `[shiftStart, 0]`; the clause for all `z` is the body of `Thm1560WindowRadiusStatement`.

## Proved here

* `selbrWindowConv_of_shift` — **tail invariance**: the clause along `κ (· + m)` gives the clause
  along `κ`. A window family of `(κ, M)` restricted to the indices `k + s`, `s = M' + m - M`,
  is (after a cast of the row types) a window family of `(κ (· + m), M')`, for a tail `M'` on
  which the shifted subsequence has its window `Setting` (`exists_setting_restrict`); the two
  convergences are compared through the base correspondence `C` (`thm1528_window_transport` and
  its converse `selbr_window_transport_symm`), and radii converge along a tail iff they converge.
* `exists_subseq_selbrWindowConv` — the abstract diagonal
  `exists_subseq_forall_of_diagonal` with this clause, over a pointwise hereditary selection and
  a countable extension (`SelbrPointSelection`, `SelbrExtension`).
* `thm1528RadiusSelection_of_children`, `thm1560WindowRadius_of_children` — targets 1 and 2.
* `poleSublevelCover_of_thm1528Full`, `radiusSublevelSliceCoverAt_of_thm1528Full` — the
  passage from `Thm1528FullSublevelCoverStatement` to Lane C's `PoleSublevelCover` and to the
  slice covers (`sublevelSliceCover_of_poleCover`).

## Children (open)

* `Thm1528WindowPointSelectionStatement`, `Thm1560WindowPointSelectionStatement` —
  `Cl_rrm_conv_pt` in hereditary window form, for the two row radii;
* `Thm1528WindowExtensionStatement`, `Thm1560WindowExtensionStatement` — the extension claim
  (l.4834–4860) in window form, for the two row radii.

## Faithfulness finding on `Thm1528FullSublevelCoverStatement`

Lane C's `sublevelSliceCover_of_poleCover` *consumes* `PoleSublevelCover`; it does not produce
it. `PoleSublevelCover F rad n Δ x₀` has its constants `r₀, C₀` chosen after the flow `F`, the
radius and the pole, while `Thm1528FullSublevelCoverStatement` chooses `r̄, C` from
`(Y, A, T, ε)` before the sequence `Z`, the limit `(φ, R, C)` and `r̃`. So the full statement
implies `PoleSublevelCover` on every limit (`poleSublevelCover_of_thm1528Full`, proved), but not
conversely: the uniformity over sequences is exactly the content of the original-sequence lemma
`exists_continuous_eventual_originalRadius_sublevel_cover` (continuous `r₀ q, C₀ q`), which
C's file does not transport. `Thm1528FullSublevelCoverStatement` therefore stays open here.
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

/-! ## The two row radii -/

/-- `r_Rm` of the original row flow `(Z i).S` at the untranslated time `Tᵢ + s`
(the radius of `IsThm1528Radius`). -/
def selbrRowRadius {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y) (i : ℕ) (x : (Z i).M) (s : ℝ) :
    ℝ≥0∞ :=
  curvatureRadius (Z i).S x ((Z i).T + s)

/-- `r_Rm` of the `i`-th row on its own slab `[shiftStart, 0]`, as in
`limitRowWindowNashSupportRow'` (the radius of `Thm1560WindowRadiusStatement`). -/
def selbrSlabRadius [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y)
    (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (i : ℕ) (x : (Z i).M) (s : ℝ) : ℝ≥0∞ :=
  curvatureRadius (limitRowWindowNashSupportRow' Z id R 0 0 i).toNashSupportRow.solution x s

/-! ## The window clause -/

/-- **The window clause along a subsequence `κ`** (`Lem_tdrrm`(a) at one point): on every
window `(a, 0)` of every tail `M` of `φ ∘ κ` with its `Setting`, along every family converging
within the window correspondence (of `C` reindexed along `κ`) to `z`, the row radii `ρr`
converge to `v`. -/
def SelbrWindowConv [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (ρr : ∀ i : ℕ, (Z i).M → ℝ → ℝ≥0∞) (κ : ℕ → ℕ)
    (z : R.flow.SpaceTime) (v : ℝ≥0∞) : Prop :=
  ∀ (a : ℝ) (M : ℕ), (∀ j, (Z (φ (κ (j + M)))).shiftStart < a) →
    Setting (limitRowWindow Z (φ ∘ κ) R M a)
      (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
    ∀ X : ∀ o, (limitRowWindow Z (φ ∘ κ) R M a o).flow.SpaceTime,
      (R.flow.restrictSpaceTimeEquiv inter_subset_right (X none)).val = z →
      (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) M
          a).PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point)
          (∅ ∩ Ioo a 0) →
      Tendsto (fun k => ρr (φ (κ (k + M))) (X (some k)).point.val ((X (some k)).time : ℝ))
        atTop (𝓝 v)

/-! ## Tail invariance -/

/-- The converse of `thm1528_window_transport`: window convergence of the base correspondence
along `g` gives window convergence of `C₁` along `f`. -/
theorem selbr_window_transport_symm {A W J : Set ℝ} {I : Option ℕ → Set ℝ}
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

/-- **Tail invariance of the window clause.** If the clause holds along `κ (· + m)`, it holds
along `κ`: a window family of `(κ, M)` restricted to the indices `k + s`, `s = M' + m - M`, is a
window family of `(κ (· + m), M')` for a far tail `M'`, and the radii converge along a tail iff
they converge. -/
theorem selbrWindowConv_of_shift [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) (ρr : ∀ i : ℕ, (Z i).M → ℝ → ℝ≥0∞)
    {κ : ℕ → ℕ} (hκ : StrictMono κ) {z : R.flow.SpaceTime} {v : ℝ≥0∞} (m : ℕ)
    (h : SelbrWindowConv Z φ R C ρr (fun k => κ (k + m)) z v) :
    SelbrWindowConv Z φ R C ρr κ z v := by
  intro a M _hlt _hS X hX hconv
  have hκm : StrictMono (fun k => κ (k + m)) :=
    hκ.comp fun _ _ h => Nat.add_lt_add_right h m
  obtain ⟨N, hN⟩ :=
    IsLimitRowSlabLimit.exists_setting_restrict hlim (isLimitRowSlabLimit_subseq hZ hκm) a
  obtain ⟨hlt', hS'⟩ := hN (max N M) (le_max_left _ _)
  have hMM : M ≤ max N M := le_max_right _ _
  have hs : ∀ k, k + (max N M + m - M) + M = k + max N M + m := fun k => by omega
  let Q : ℕ → Type u := fun i =>
    (((Z i).slabPair).restrict
      (inter_subset_left : Icc (Z i).shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow.SpaceTime
  let s := max N M + m - M
  let X' : ∀ o, (limitRowWindow Z (φ ∘ fun k => κ (k + m)) R (max N M) a o).flow.SpaceTime :=
    fun o => match o with
    | none => X none
    | some k => cast (congrArg (fun j => Q (φ (κ j))) (hs k)) (X (some (k + s)))
  let g : Option ℕ → Option ℕ := fun o =>
    Option.map κ (Option.map (· + M) (Option.map (· + s) o))
  let Xb : ∀ o, ((limitRowFamily Z φ R (g o)).restrict
      (inter_subset_left : _ ∩ Ioo a 0 ⊆ _)).flow.SpaceTime := fun o =>
    match o with
    | none => X none
    | some k => X (some (k + s))
  have hsm : StrictMono (· + s) := fun _ _ h => Nat.add_lt_add_right h s
  have h1 := hconv.comp_strictMono hsm
  have hXb : HEq (fun o : Option ℕ => X (o.map (· + s))) Xb := by
    refine Function.hfunext rfl fun o o' ho => ?_
    obtain rfl := eq_of_heq ho
    cases o <;> rfl
  have h2 := thm1528_window_transport (W := Ioo a 0) (J := ∅ ∩ Ioo a 0) C (Option.map κ)
    (fun o => Option.map (· + M) (Option.map (· + s) o)) g rfl
    (thm1528_subseq_domains_eq Z φ κ) (thm1528_subseq_family_heq Z φ κ R)
    (thm1528SubseqCorrespondence_heq Z φ R C κ) hXb h1
  have hg : (fun o => Option.map (fun k => κ (k + m)) (Option.map (· + max N M) o)) = g := by
    funext o
    cases o with
    | none => rfl
    | some k => exact congrArg (fun j => some (κ j)) (hs k).symm
  have hX' : HEq X' Xb := by
    refine Function.hfunext rfl fun o o' ho => ?_
    obtain rfl := eq_of_heq ho
    cases o with
    | none => rfl
    | some k => exact cast_heq _ _
  have h3 := selbr_window_transport_symm (W := Ioo a 0) (J := ∅ ∩ Ioo a 0) C
    (Option.map fun k => κ (k + m)) (Option.map (· + max N M)) g hg
    (thm1528_subseq_domains_eq Z φ (fun k => κ (k + m)))
    (thm1528_subseq_family_heq Z φ (fun k => κ (k + m)) R)
    (thm1528SubseqCorrespondence_heq Z φ R C (fun k => κ (k + m))) hX' h2
  have h4 := h a (max N M) hlt' hS' X' hX h3
  have hcast : ∀ (j j' : ℕ) (e : j' = j) (x : Q (φ (κ j'))),
      ρr (φ (κ j)) (cast (congrArg (fun j => Q (φ (κ j))) e) x).point.val
          ((cast (congrArg (fun j => Q (φ (κ j))) e) x).time : ℝ) =
        ρr (φ (κ j')) x.point.val (x.time : ℝ) := by
    rintro j j' rfl x
    rfl
  refine (tendsto_add_atTop_iff_nat s).mp (h4.congr fun k => ?_)
  exact hcast _ _ (hs k) (X (some (k + s)))

/-! ## The selection -/

/-- **Child shape: `Cl_rrm_conv_pt` in hereditary window form.** Along every strict
subsequence `κ`, every point has a further subsequence `ρ` and a value with the window clause
along every further subsequence of `κ ∘ ρ`. -/
def SelbrPointSelection [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (ρr : ∀ i : ℕ, (Z i).M → ℝ → ℝ≥0∞) : Prop :=
  ∀ κ : ℕ → ℕ, StrictMono κ → ∀ z : R.flow.SpaceTime,
    ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ ∃ v : ℝ≥0∞, Hered (SelbrWindowConv Z φ R C ρr) (κ ∘ ρ) z v

/-- **Child shape: the extension claim in window form.** A countable `Q` such that along every
strict subsequence with hereditary window values on `Q`, every point has a window value. -/
def SelbrExtension [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (ρr : ∀ i : ℕ, (Z i).M → ℝ → ℝ≥0∞) : Prop :=
  ∃ Q : Set R.flow.SpaceTime, Q.Countable ∧ ∀ κ : ℕ → ℕ, StrictMono κ →
    (∀ q ∈ Q, ∃ v : ℝ≥0∞, Hered (SelbrWindowConv Z φ R C ρr) κ q v) →
    ∃ rad : R.flow.SpaceTime → ℝ≥0∞, ∀ z, SelbrWindowConv Z φ R C ρr κ z (rad z)

/-- **The diagonal selection of a window radius** (`Cl_tdrrm_Q` and the extension claim,
l.4818–4834): `exists_subseq_forall_of_diagonal` with the clause
`fun κ z v => StrictMono κ → SelbrWindowConv … κ z v`, whose tail invariance is
`selbrWindowConv_of_shift`. -/
theorem exists_subseq_selbrWindowConv [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) (ρr : ∀ i : ℕ, (Z i).M → ℝ → ℝ≥0∞)
    (hsel : SelbrPointSelection Z φ R C ρr) (hext : SelbrExtension Z φ R C ρr) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ rad : R.flow.SpaceTime → ℝ≥0∞,
      ∀ z, SelbrWindowConv Z φ R C ρr ψ z (rad z) := by
  have hshift : ∀ (κ : ℕ → ℕ) (z : R.flow.SpaceTime) (v : ℝ≥0∞) (m : ℕ),
      (StrictMono (fun k => κ (k + m)) → SelbrWindowConv Z φ R C ρr (fun k => κ (k + m)) z v) →
      (StrictMono κ → SelbrWindowConv Z φ R C ρr κ z v) := fun κ z v m h hκ =>
    selbrWindowConv_of_shift hlim hZ ρr hκ m (h (hκ.comp fun _ _ h => Nat.add_lt_add_right h m))
  have hsel' : ∀ κ : ℕ → ℕ, StrictMono κ → ∀ z : R.flow.SpaceTime,
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ ∃ v : ℝ≥0∞,
        Hered (fun κ z v => StrictMono κ → SelbrWindowConv Z φ R C ρr κ z v) (κ ∘ ρ) z v := by
    intro κ hκ z
    obtain ⟨ρ, hρ, v, hv⟩ := hsel κ hκ z
    exact ⟨ρ, hρ, v, fun σ hσ _ => hv σ hσ⟩
  have hext' : ∃ Q : Set R.flow.SpaceTime, Q.Countable ∧ ∀ κ : ℕ → ℕ, StrictMono κ →
      (∀ q ∈ Q, ∃ v : ℝ≥0∞,
        Hered (fun κ z v => StrictMono κ → SelbrWindowConv Z φ R C ρr κ z v) κ q v) →
      ∃ rad : R.flow.SpaceTime → ℝ≥0∞, ∀ z,
        (StrictMono κ → SelbrWindowConv Z φ R C ρr κ z (rad z)) := by
    obtain ⟨Q, hQ, hQe⟩ := hext
    refine ⟨Q, hQ, fun κ hκ hq => ?_⟩
    obtain ⟨rad, hrad⟩ := hQe κ hκ fun q hqQ => by
      obtain ⟨v, hv⟩ := hq q hqQ
      exact ⟨v, fun σ hσ => hv σ hσ (hκ.comp hσ)⟩
    exact ⟨rad, fun z _ => hrad z⟩
  obtain ⟨ρ, hρ, rad, hrad⟩ :=
    exists_subseq_forall_of_diagonal _ hshift hsel' hext' (κ₀ := id) strictMono_id
  exact ⟨id ∘ ρ, strictMono_id.comp hρ, rad, fun z => hrad z (strictMono_id.comp hρ)⟩

/-! ## Targets 1 and 2 -/

/-- The window clause for the original row radius at every point is `Thm1528IsFullRadius`. -/
theorem thm1528IsFullRadius_of_forall [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {ψ : ℕ → ℕ} {rad : R.flow.SpaceTime → ℝ≥0∞}
    (h : ∀ z, SelbrWindowConv Z φ R C (selbrRowRadius Z) ψ z (rad z)) :
    Thm1528IsFullRadius Z (φ ∘ ψ) R (thm1528SubseqCorrespondence Z φ R C ψ) rad := by
  intro a M hlt hS z hsw W hW hconv
  refine h z a M hlt hS W ?_ hconv
  rw [hW]
  rfl

variable (E) in
/-- **Child: `Cl_rrm_conv_pt` (l.4794–4810) in hereditary window form, original row radius.**
For every limit-row slab limit, along every strict subsequence `κ` every limit point `z` has a
further subsequence `ρ` and a value `v` such that along every further subsequence of `κ ∘ ρ`,
on every window `(a, 0)` of every far tail with its `Setting`, the radii `r_Rm` of the original
row flows converge to `v` along every window-converging family.

*Why true.* If `t(z) = 0` the clause is vacuous. Otherwise fix one window `(a₀, 0)`, `a₀ < t(z)`,
take a window-converging family (`exists_pointConvergesWithin_of_full_times`) and `ρ` with its
radii converging to `v` (`[0, ∞]` is sequentially compact). Any family converging within a
window `(a, 0)` also converges within `(max a a₀, 0)` (the window only shortens the past), and
there Claim 15.17 applies: at a singular point the radii tend to `0` along every family
(`Cl_rrm_conv_pt`(a)); at a regular point two converging families have the same limit of radii
(`Cl_rrm_RRstar_conv`(b), the `1`-Lipschitz bound and `|∂_t r_Rm²| ≤ C(n)`). This is the
argument of `tdrrm_pointSelection_of_children` (Subsection 2.3 setting) on every window. -/
def Thm1528WindowPointSelectionStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → SelbrPointSelection Z φ R C (selbrRowRadius Z)

variable (E) in
/-- **Child: the extension claim of `Lem_tdrrm` (l.4834–4860) in window form, original row
radius.** For every limit-row slab limit there is a countable `Q ⊆ R` such that along every
strict subsequence `κ` with hereditary window values at every point of `Q`, every point has a
window value along `κ`.

*Why true.* Take `Q` countable and dense in the regular part `ℛ` (l.4815). On each window the
radii `r_Rm ∘ ψ_i` are uniformly `1`-Lipschitz with `|∂_t r_Rm²| ≤ C(n)` (l.4838) and converge
on `Q ∩ ℛ*`, hence locally uniformly on `ℛ*`, which with `Cl_rrm_RRstar_conv`(b) gives the
value at every regular point; at a point off `ℛ*` the value is `0` (l.4848–4859,
`SYNConvParabNbhd`). The window values agree across windows as in
`Thm1528WindowPointSelectionStatement`. This is `NoncollapsedRFLimitTdrrmExtensionStatement`
on every window. -/
def Thm1528WindowExtensionStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → SelbrExtension Z φ R C (selbrRowRadius Z)

/-- **Target 1: `Thm1528RadiusSelectionStatement` over its two children.** -/
theorem thm1528RadiusSelection_of_children
    (hsel : Thm1528WindowPointSelectionStatement.{u} E)
    (hext : Thm1528WindowExtensionStatement.{u} E) :
    Thm1528RadiusSelectionStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ
  obtain ⟨ψ, hψ, rad, hrad⟩ := exists_subseq_selbrWindowConv hlim hZ (selbrRowRadius Z)
    (hsel Y Z hlim φ R C hZ) (hext Y Z hlim φ R C hZ)
  exact ⟨ψ, hψ, rad, thm1528IsFullRadius_of_forall hrad⟩

variable (E) in
/-- **Child: `Cl_rrm_conv_pt` (l.4794–4810) in hereditary window form, slab radius.** As
`Thm1528WindowPointSelectionStatement`, for the curvature radius of the window rows on their own
slabs `[shiftStart, 0]` (`limitRowWindowNashSupportRow'`).

*Why true.* The argument of `Thm1528WindowPointSelectionStatement`. The slab radius is `r_Rm`
of the row restricted to `[shiftStart, 0]`: it is still `1`-Lipschitz in space with
`|∂_t r_Rm²| ≤ C(n)` (parabolic neighbourhoods are cut by the same time interval), at a point of
time `t < 0` with radius `r < √|t|` it bounds `|Rm|` on an untruncated parabolic neighbourhood
once `shiftStart < t - r²` (the slab starts tend to `-∞`), so Claim 15.17(a),(b) apply as for
the full radius. -/
def Thm1560WindowPointSelectionStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → SelbrPointSelection Z φ R C (selbrSlabRadius Z R)

variable (E) in
/-- **Child: the extension claim of `Lem_tdrrm` (l.4834–4860) in window form, slab radius.**
As `Thm1528WindowExtensionStatement`, for the slab radius of `limitRowWindowNashSupportRow'`.

*Why true.* The argument of `Thm1528WindowExtensionStatement`, with the Lipschitz and
time-derivative bounds of the slab radius noted at `Thm1560WindowPointSelectionStatement`. -/
def Thm1560WindowExtensionStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → SelbrExtension Z φ R C (selbrSlabRadius Z R)

/-- **Target 2: `Thm1560WindowRadiusStatement` over its two children**, with `φ' = φ ∘ ψ` and
`C'` the reindexed correspondence (`isLimitRowSlabLimit_subseq`). -/
theorem thm1560WindowRadius_of_children
    (hsel : Thm1560WindowPointSelectionStatement.{u} E)
    (hext : Thm1560WindowExtensionStatement.{u} E) :
    Thm1560WindowRadiusStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ
  obtain ⟨ψ, hψ, rad, hrad⟩ := exists_subseq_selbrWindowConv hlim hZ (selbrSlabRadius Z R)
    (hsel Y Z hlim φ R C hZ) (hext Y Z hlim φ R C hZ)
  refine ⟨φ ∘ ψ, thm1528SubseqCorrespondence Z φ R C ψ, isLimitRowSlabLimit_subseq hZ hψ, rad,
    fun a M hlt hS X hconv => ?_⟩
  exact hrad _ a M hlt hS X rfl hconv

/-! ## Target 3: the passage to Lane C's pole cover -/

/-- **`Thm1528FullSublevelCoverStatement` gives `PoleSublevelCover`** at the pole slice of every
limit with a full radius: the uniform constants of the full statement serve the per-flow
quantifiers, and the margin hypothesis is not needed. -/
theorem poleSublevelCover_of_thm1528Full {n Δ : ℕ}
    (hfull : Thm1528FullSublevelCoverStatement.{u} E n Δ) [NeZero (Module.finrank ℝ E)]
    (hn : Module.finrank ℝ E = n) (hΔ : CanonicalSplittingRegularity.{u} n Δ) {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {rad : R.flow.SpaceTime → ℝ≥0∞}
    (hrad : Thm1528IsFullRadius Z φ R C rad) {x₀ : R.flow.SpaceTime} (hx₀ : (x₀.time : ℝ) = 0) :
    R.flow.PoleSublevelCover rad n Δ x₀ := by
  intro A Tm hbase ε hε _
  obtain ⟨rb, Cs, hrb, hCs, h⟩ := hfull hn hΔ Y A Tm ε hε
  refine ⟨rb, Cs, hrb, hCs, fun r hr => ?_⟩
  obtain ⟨c, hc, hcard, hcov⟩ := h Z hlim φ R C hZ rad hrad x₀ hx₀ hbase r hr
  rw [hx₀]
  exact ⟨c, hc, hcard, hcov⟩

/-- **Slice covers from `Thm1528FullSublevelCoverStatement`** (Theorem 15.28(a), slice form):
Lane C's `sublevelSliceCover_of_poleCover` at the pole slice `x₀` (time `0`) of the limit, for
every time `t < 0`. -/
theorem radiusSublevelSliceCoverAt_of_thm1528Full {n Δ : ℕ}
    (hfull : Thm1528FullSublevelCoverStatement.{u} E n Δ) [NeZero (Module.finrank ℝ E)]
    (hn : Module.finrank ℝ E = n) (hΔ : CanonicalSplittingRegularity.{u} n Δ) {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {rad : R.flow.SpaceTime → ℝ≥0∞}
    (hrad : Thm1528IsFullRadius Z φ R C rad) {x₀ : R.flow.SpaceTime} (hx₀ : (x₀.time : ℝ) = 0)
    (t : R.times) (ht : (t : ℝ) < 0) : RadiusSublevelSliceCoverAt R.flow rad n Δ t := by
  obtain ⟨-, hR, -, hRb, -⟩ := id hZ
  have hI : R.times.OrdConnected := by rw [hR]; exact ordConnected_Iic
  have hleft : ∃ a ∈ R.times, a < t :=
    ⟨(t : ℝ) - 1, (Set.ext_iff.mp hR _).mpr (show (t : ℝ) - 1 ≤ 0 by linarith), by linarith⟩
  exact sublevelSliceCover_of_poleCover R.flow hI (hRb (Iic 0) subset_rfl).concentrated rad n Δ
    t x₀ (by rw [hx₀]; exact ht) hleft
    (poleSublevelCover_of_thm1528Full hfull hn hΔ hlim hZ hrad hx₀)

end RicciFlow.Bamler.Structure
