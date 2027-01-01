/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowSlabLimitOnStarCoverSplit
import RicciFlow.Bamler.Structure.Thm1528SublevelCoverProof
import RicciFlow.Bamler.MetricFlow.SubseqRadiusSelection

/-! # Child (W2) `LimitRowSlabLimitOnRadiusSelection`: `r̃_Rm` along a subsequence on a window limit

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Lemma 15.16(a) (`Lem_tdrrm`(a),
l.4741–4745, proof l.4770–4870: `Cl_rrm_conv_pt` l.4794–4810, `Cl_tdrrm_Q` l.4818–4823, the
extension claim l.4834–4860) in the setting l.4471–4480 with `I_∞ = (-S, 0]`.

`limitRowSlabLimitOnRadiusSelection_of_children` closes the frozen child (W2)
`LimitRowSlabLimitOnRadiusSelectionStatement` of `LimitRowSlabLimitOnStarCoverSplit.lean` over
two children, the window siblings of the two children of the proved full-slab selection
`thm1528RadiusSelection_of_children` (`Thm1528SelectionBridge.lean`).

## Proved here (port of `Thm1528SelectionBridge.lean` to a limit over a time set `A`)

* `limitRowSubseqCorrespondenceOn`, `isLimitRowSlabLimitOn_subseq` — the correspondence `C`
  reindexed along a subsequence, and the subsequence is again an `𝔽`-limit over `A`;
* `LimitRowWindowConvOn` — the window clause along `κ` at one point (the body of
  `IsThm1528RadiusOn` at `z`, on every window `(a, 0)`, `-S < a`, of every tail `M`);
* `limitRowWindowConvOn_of_shift` — **tail invariance**: the clause along `κ (· + m)` gives it
  along `κ`. Simpler than `selbrWindowConv_of_shift`: every row covers `[-S, 0]`, so every tail
  has its window `Setting` (W1, `limitRowSlabLimitOnSetting`) and no far tail is needed;
* `exists_subseq_limitRowWindowConvOn` — the abstract diagonal
  `exists_subseq_forall_of_diagonal` with this clause.

## Children (open)

* (W2a) `LimitRowSlabLimitOnPointSelectionStatement` — `Cl_rrm_conv_pt` in hereditary window
  form (sibling of `Thm1528WindowPointSelectionStatement`);
* (W2b) `LimitRowSlabLimitOnExtensionStatement` — the extension claim in window form (sibling
  of `Thm1528WindowExtensionStatement`).

No route through hstar (`NashRowStarCoverStatement'`), `NashTransferCoreStatement'` or its
consumers, `NashRowOriginalRadius*`, `Lem_tdrrm`(g), `BoxesTwoSixteenEighteenSweep`,
`NashRowStarCoverGlue`, `Box216BridgeTransport` or `Box*Closure` lemmas.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence DifferentialGeometry.PDE.RicciFlow
open scoped NNReal ENNReal

namespace RicciFlow.Bamler.Structure

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The subsequence correspondence over a time set `A` -/

/-- The time domains of the subsequence family over `A` are those of the reindexed family. -/
theorem limitRowSubseqOn_domains_eq {Y : ℝ} (Z : ℕ → LimitRow.{0} E Y) (φ ψ : ℕ → ℕ)
    (A : Set ℝ) :
    (fun o : Option ℕ => o.elim A (fun k => Icc (Z ((φ ∘ ψ) k)).shiftStart 0)) =
      fun o => (o.map ψ).elim A (fun k => Icc (Z (φ k)).shiftStart 0) := by
  funext o
  cases o <;> rfl

/-- The family of the subsequence over `A` is heterogeneously the reindexed family. -/
theorem limitRowSubseqOn_family_heq [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{0} E Y) (φ ψ : ℕ → ℕ) {A : Set ℝ} (R : MetricFlowPair.{0} A) :
    HEq (limitRowFamilyOn Z (φ ∘ ψ) R)
      (fun o : Option ℕ => limitRowFamilyOn Z φ R (o.map ψ)) := by
  refine Function.hfunext rfl fun o o' h => ?_
  obtain rfl := eq_of_heq h
  cases o <;> rfl

/-- The correspondence `C` over `A` reindexed along `Option.map ψ`, as a correspondence of the
family of the subsequence `φ ∘ ψ`. -/
def limitRowSubseqCorrespondenceOn [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{0} E Y) (φ : ℕ → ℕ) {A : Set ℝ} (R : MetricFlowPair.{0} A)
    (C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamilyOn Z φ R o).flow) A)
    (ψ : ℕ → ℕ) :
    MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamilyOn Z (φ ∘ ψ) R o).flow) A :=
  cast (thm1528_correspondence_type_congr (limitRowSubseqOn_domains_eq Z φ ψ A)
    (limitRowSubseqOn_family_heq Z φ ψ R)).symm (C.reindex (Option.map ψ))

/-- The subsequence correspondence is heterogeneously `C.reindex (Option.map ψ)`. -/
theorem limitRowSubseqCorrespondenceOn_heq [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{0} E Y) (φ : ℕ → ℕ) {A : Set ℝ} (R : MetricFlowPair.{0} A)
    (C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamilyOn Z φ R o).flow) A)
    (ψ : ℕ → ℕ) :
    HEq (limitRowSubseqCorrespondenceOn Z φ R C ψ) (C.reindex (Option.map ψ)) :=
  cast_heq _ _

/-- The subsequence of an `𝔽`-limit over `A` is again an `𝔽`-limit over `A`, with the
reindexed correspondence. -/
theorem isLimitRowSlabLimitOn_subseq [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{0} E Y} {φ : ℕ → ℕ} {A : Set ℝ} {R : MetricFlowPair.{0} A}
    {C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamilyOn Z φ R o).flow) A}
    (hZ : IsLimitRowSlabLimitOn Z φ A R C) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    IsLimitRowSlabLimitOn Z (φ ∘ ψ) A R (limitRowSubseqCorrespondenceOn Z φ R C ψ) := by
  obtain ⟨hφ, hR, hfc, hRb, hsing, hcomp, hsep, hconv⟩ := hZ
  have key := thm1528_heq_transport (limitRowSubseqOn_domains_eq Z φ ψ A)
    (limitRowSubseqOn_family_heq Z φ ψ R) (limitRowSubseqCorrespondenceOn_heq Z φ R C ψ)
    (fun I P C => (∀ t, CompleteSpace (C.Space t)) ∧
      (∀ t, TopologicalSpace.SeparableSpace (C.Space t)) ∧ ConvergesWithinOnCompacts P C ∅)
    ⟨hcomp, hsep, hconv.comp_strictMono hψ⟩
  exact ⟨hφ.comp hψ, hR, hfc, hRb, hsing, key.1, key.2.1, key.2.2⟩

/-- The converse of `thm1528_window_transport`: window convergence of the base correspondence
along `g` gives window convergence of `C₁` along `f`. -/
theorem limitRowOn_window_transport_symm {A W J : Set ℝ} {I : Option ℕ → Set ℝ}
    {P : ∀ o, MetricFlowPair.{0} (I o)}
    (C : MetricFlow.Correspondence.{0, 0} (fun o => (P o).flow) A)
    (κ f g : Option ℕ → Option ℕ) (hg : (fun o => κ (f o)) = g)
    {I₁ : Option ℕ → Set ℝ} {P₁ : ∀ o, MetricFlowPair.{0} (I₁ o)}
    {C₁ : MetricFlow.Correspondence.{0, 0} (fun o => (P₁ o).flow) A}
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

/-! ## The window clause -/

/-- **The window clause along a subsequence `κ` at one point** (`Lem_tdrrm`(a) at `z`): on
every window `(a, 0)`, `-S < a`, of every tail `M` of `φ ∘ κ` with its `Setting`, along every
family converging within the window correspondence (of `C` reindexed along `κ`) to `z`, the
curvature scales of the rows converge to `v`. This is the body of `IsThm1528RadiusOn` at `z`. -/
def LimitRowWindowConvOn [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{0} E Y)
    (φ : ℕ → ℕ) (S : ℝ) (R : MetricFlowPair.{0} (Ioc (-S) 0))
    (C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamilyOn Z φ R o).flow)
      (Ioc (-S) 0))
    (κ : ℕ → ℕ) (z : R.flow.SpaceTime) (v : ℝ≥0∞) : Prop :=
  ∀ (a : ℝ) (M : ℕ), -S < a →
    Setting (limitRowWindowOn Z (φ ∘ κ) R M a)
      (limitRowWindowCorrespondenceOn Z (φ ∘ κ) R (limitRowSubseqCorrespondenceOn Z φ R C κ)
        M a) (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
    ∀ (hsw : (z.time : ℝ) ∈ Ioo a 0)
      (W : ∀ o, (limitRowWindowOn Z (φ ∘ κ) R M a o).flow.SpaceTime),
      W none = limitRowWindowPointOn Z (φ ∘ κ) R M a z.time.2 hsw z.point →
      (limitRowWindowCorrespondenceOn Z (φ ∘ κ) R (limitRowSubseqCorrespondenceOn Z φ R C κ)
          M a).PointConvergesWithin (fun o => (W o).time) (fun o => (W o).point)
          (∅ ∩ Ioo a 0) →
      Tendsto (fun k => curvatureRadius (Z (φ (κ (k + M)))).S
        (limitRowWindowRowPointOn Z (φ ∘ κ) R M a k (W (some k)))
        ((Z (φ (κ (k + M)))).T + (W (some k)).time)) atTop (𝓝 v)

/-- **Tail invariance of the window clause.** If the clause holds along `κ (· + m)`, it holds
along `κ`: a window family of `(κ, M)` restricted to the indices `k + m` is a window family of
`(κ (· + m), M)` (whose window `Setting` is W1), and the radii converge along a tail iff they
converge. -/
theorem limitRowWindowConvOn_of_shift [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{0} E Y} {S : ℝ} (hS : ∀ k, S < (Z k).tolerance⁻¹) {φ : ℕ → ℕ}
    {R : MetricFlowPair.{0} (Ioc (-S) 0)}
    {C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamilyOn Z φ R o).flow)
      (Ioc (-S) 0)} (hZ : IsLimitRowSlabLimitOn Z φ (Ioc (-S) 0) R C)
    {κ : ℕ → ℕ} (hκ : StrictMono κ) {z : R.flow.SpaceTime} {v : ℝ≥0∞} (m : ℕ)
    (h : LimitRowWindowConvOn Z φ S R C (fun k => κ (k + m)) z v) :
    LimitRowWindowConvOn Z φ S R C κ z v := by
  intro a M ha _hSet hsw X hX hconv
  have hκm : StrictMono (fun k => κ (k + m)) :=
    hκ.comp fun _ _ h => Nat.add_lt_add_right h m
  obtain ⟨-, hS'⟩ := limitRowSlabLimitOnSetting (E := E) Z S hS _ R _
    (isLimitRowSlabLimitOn_subseq hZ hκm) a ha.le M
  have hs : ∀ k, k + m + M = k + M + m := fun k => by omega
  let Q : ℕ → Type := fun i =>
    (((Z i).slabPair).restrict
      (inter_subset_left : Icc (Z i).shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow.SpaceTime
  let X' : ∀ o, (limitRowWindowOn Z (φ ∘ fun k => κ (k + m)) R M a o).flow.SpaceTime :=
    fun o => match o with
    | none => X none
    | some k => cast (congrArg (fun j => Q (φ (κ j))) (hs k)) (X (some (k + m)))
  let g : Option ℕ → Option ℕ := fun o =>
    Option.map κ (Option.map (· + M) (Option.map (· + m) o))
  let Xb : ∀ o, ((limitRowFamilyOn Z φ R (g o)).restrict
      (inter_subset_left : _ ∩ Ioo a 0 ⊆ _)).flow.SpaceTime := fun o =>
    match o with
    | none => X none
    | some k => X (some (k + m))
  have hsm : StrictMono (· + m) := fun _ _ h => Nat.add_lt_add_right h m
  have h1 := hconv.comp_strictMono hsm
  have hXb : HEq (fun o : Option ℕ => X (o.map (· + m))) Xb := by
    refine Function.hfunext rfl fun o o' ho => ?_
    obtain rfl := eq_of_heq ho
    cases o <;> rfl
  have h2 := thm1528_window_transport (W := Ioo a 0) (J := ∅ ∩ Ioo a 0) C (Option.map κ)
    (fun o => Option.map (· + M) (Option.map (· + m) o)) g rfl
    (limitRowSubseqOn_domains_eq Z φ κ _) (limitRowSubseqOn_family_heq Z φ κ R)
    (limitRowSubseqCorrespondenceOn_heq Z φ R C κ) hXb h1
  have hg : (fun o => Option.map (fun k => κ (k + m)) (Option.map (· + M) o)) = g := by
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
  have h3 := limitRowOn_window_transport_symm (W := Ioo a 0) (J := ∅ ∩ Ioo a 0) C
    (Option.map fun k => κ (k + m)) (Option.map (· + M)) g hg
    (limitRowSubseqOn_domains_eq Z φ (fun k => κ (k + m)) _)
    (limitRowSubseqOn_family_heq Z φ (fun k => κ (k + m)) R)
    (limitRowSubseqCorrespondenceOn_heq Z φ R C (fun k => κ (k + m))) hX' h2
  have h4 := h a M ha hS' hsw X' hX h3
  have hcast : ∀ (j j' : ℕ) (e : j' = j) (x : Q (φ (κ j'))),
      curvatureRadius (Z (φ (κ j))).S (cast (congrArg (fun j => Q (φ (κ j))) e) x).point.val
          ((Z (φ (κ j))).T + ((cast (congrArg (fun j => Q (φ (κ j))) e) x).time : ℝ)) =
        curvatureRadius (Z (φ (κ j'))).S x.point.val ((Z (φ (κ j'))).T + (x.time : ℝ)) := by
    rintro j j' rfl x
    rfl
  refine (tendsto_add_atTop_iff_nat m).mp (h4.congr fun k => ?_)
  exact hcast _ _ (hs k) (X (some (k + m)))

/-- **The diagonal selection of a window radius** (`Cl_tdrrm_Q` and the extension claim,
l.4818–4834): `exists_subseq_forall_of_diagonal` with the clause
`fun κ z v => StrictMono κ → LimitRowWindowConvOn … κ z v`, whose tail invariance is
`limitRowWindowConvOn_of_shift`. -/
theorem exists_subseq_limitRowWindowConvOn [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{0} E Y} {S : ℝ} (hS : ∀ k, S < (Z k).tolerance⁻¹) {φ : ℕ → ℕ}
    {R : MetricFlowPair.{0} (Ioc (-S) 0)}
    {C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamilyOn Z φ R o).flow)
      (Ioc (-S) 0)} (hZ : IsLimitRowSlabLimitOn Z φ (Ioc (-S) 0) R C)
    (hsel : ∀ κ : ℕ → ℕ, StrictMono κ → ∀ z : R.flow.SpaceTime,
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ ∃ v : ℝ≥0∞, Hered (LimitRowWindowConvOn Z φ S R C) (κ ∘ ρ) z v)
    (hext : ∃ Q : Set R.flow.SpaceTime, Q.Countable ∧ ∀ κ : ℕ → ℕ, StrictMono κ →
      (∀ q ∈ Q, ∃ v : ℝ≥0∞, Hered (LimitRowWindowConvOn Z φ S R C) κ q v) →
      ∃ rad : R.flow.SpaceTime → ℝ≥0∞, ∀ z, LimitRowWindowConvOn Z φ S R C κ z (rad z)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ rad : R.flow.SpaceTime → ℝ≥0∞,
      ∀ z, LimitRowWindowConvOn Z φ S R C ψ z (rad z) := by
  have hshift : ∀ (κ : ℕ → ℕ) (z : R.flow.SpaceTime) (v : ℝ≥0∞) (m : ℕ),
      (StrictMono (fun k => κ (k + m)) →
        LimitRowWindowConvOn Z φ S R C (fun k => κ (k + m)) z v) →
      (StrictMono κ → LimitRowWindowConvOn Z φ S R C κ z v) := fun κ z v m h hκ =>
    limitRowWindowConvOn_of_shift hS hZ hκ m
      (h (hκ.comp fun _ _ h => Nat.add_lt_add_right h m))
  have hsel' : ∀ κ : ℕ → ℕ, StrictMono κ → ∀ z : R.flow.SpaceTime,
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ ∃ v : ℝ≥0∞,
        Hered (fun κ z v => StrictMono κ → LimitRowWindowConvOn Z φ S R C κ z v)
          (κ ∘ ρ) z v := by
    intro κ hκ z
    obtain ⟨ρ, hρ, v, hv⟩ := hsel κ hκ z
    exact ⟨ρ, hρ, v, fun σ hσ _ => hv σ hσ⟩
  have hext' : ∃ Q : Set R.flow.SpaceTime, Q.Countable ∧ ∀ κ : ℕ → ℕ, StrictMono κ →
      (∀ q ∈ Q, ∃ v : ℝ≥0∞,
        Hered (fun κ z v => StrictMono κ → LimitRowWindowConvOn Z φ S R C κ z v) κ q v) →
      ∃ rad : R.flow.SpaceTime → ℝ≥0∞, ∀ z,
        (StrictMono κ → LimitRowWindowConvOn Z φ S R C κ z (rad z)) := by
    obtain ⟨Q, hQ, hQe⟩ := hext
    refine ⟨Q, hQ, fun κ hκ hq => ?_⟩
    obtain ⟨rad, hrad⟩ := hQe κ hκ fun q hqQ => by
      obtain ⟨v, hv⟩ := hq q hqQ
      exact ⟨v, fun σ hσ => hv σ hσ (hκ.comp hσ)⟩
    exact ⟨rad, fun z _ => hrad z⟩
  obtain ⟨ρ, hρ, rad, hrad⟩ :=
    exists_subseq_forall_of_diagonal _ hshift hsel' hext' (κ₀ := id) strictMono_id
  exact ⟨id ∘ ρ, strictMono_id.comp hρ, rad, fun z => hrad z (strictMono_id.comp hρ)⟩

/-! ## The children -/

variable (E) in
/-- **Child (W2a): `Cl_rrm_conv_pt` (l.4794–4810) in hereditary window form on a window
limit** (sibling of `Thm1528WindowPointSelectionStatement`). For limit rows of window length
`ε_k⁻¹ > S` and an `𝔽`-limit `(φ, R, C)` over `(-S, 0]`, along every strict subsequence `κ`
every point `z` has a further subsequence `ρ` and a value `v` such that along every further
subsequence of `κ ∘ ρ`, on every window `(a, 0)`, `-S < a`, of every tail with its `Setting`,
the row curvature scales converge to `v` along every window-converging family.
In TeX: $r_{\mathrm{Rm}}(x_i) \to v$ whenever $x_i \to z$ within $(a, 0)$, along
$\kappa \circ \rho \circ \sigma$.
*Source:* `Cl_rrm_conv_pt` (a),(b), l.4794–4810, and `Cl_rrm_RRstar_conv` (a),(b),
l.4777–4791.
*Why true:* if `t(z) = 0` the clause is vacuous (no window contains `0`). Otherwise take one
window family on `(a₀, 0)`, `a₀ = (t(z) - S) / 2`, of tail `0`
(`exists_pointConvergesWithin_of_full_times`
with the `Setting` of W1) and `ρ` with its radii converging to `v` (`[0, ∞]` is sequentially
compact); every family converging to `z` within another window `(a', 0)` has the same limit of
radii (Claim 15.17: `0` at singular points; at points of `ℛ*` two families are compared in the
window's smooth convergence via the `1`-Lipschitz bound and `|∂_t r_Rm²| ≤ C(n)`). This is the
proof of `selbrPointSelection_of_compare` with `selbrCompare_of_starCompare` and
`thm1528WindowStarCompare` read over `limitRowWindowOn`; no tail is discarded since every row
covers `[-S, 0]`.
*Size:* 400–600 (port of `selbrPointSelection_of_compare`, `selbrCompare_of_starCompare`, the
window chart realization and `thm1528WindowStarCompare`; split first into the comparison and
the star comparison). -/
def LimitRowSlabLimitOnPointSelectionStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{0} E Y) (S : ℝ),
    (∀ k, S < (Z k).tolerance⁻¹) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{0} (Ioc (-S) 0))
      (C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamilyOn Z φ R o).flow)
        (Ioc (-S) 0)),
    IsLimitRowSlabLimitOn Z φ (Ioc (-S) 0) R C →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ z : R.flow.SpaceTime,
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ ∃ v : ℝ≥0∞,
        Hered (LimitRowWindowConvOn Z φ S R C) (κ ∘ ρ) z v

variable (E) in
/-- **Child (W2b): the extension claim of `Lem_tdrrm` (l.4834–4860) in window form on a window
limit** (sibling of `Thm1528WindowExtensionStatement`). For limit rows of window length
`ε_k⁻¹ > S` and an `𝔽`-limit `(φ, R, C)` over `(-S, 0]` there is a countable `Q ⊆ R` such that
along every strict subsequence `κ` with hereditary window values at every point of `Q`, every
point has a window value along `κ`.
In TeX: $Q \subset \mathcal R$ countable dense; $\tilde r_{\mathrm{Rm}}$ on $Q$ extends to
all of $\mathcal X$ along the same subsequence.
*Source:* l.4815 (choice of `Q`) and l.4834–4860 (the extension claim).
*Why true:* take `Q` countable and dense in `ℛ`; on each window the radii are uniformly
`1`-Lipschitz with `|∂_t r_Rm²| ≤ C(n)` (l.4838) and converge on `Q ∩ ℛ*`, hence locally
uniformly on `ℛ*`; with `Cl_rrm_RRstar_conv` (b) this gives the value at every regular point,
and off `ℛ*` the value is `0` (l.4848–4859, `SYNConvParabNbhd`). The window values agree across
windows by the comparison of (W2a). This is `selbrExtension_of_compare` with
`thm1528WindowFamilyExtension` read over `limitRowWindowOn`.
*Size:* 400–600 (port of `selbrExtension_of_compare` and `thm1528WindowFamilyExtension`; split
first into the comparison, shared with (W2a), and the single-family extension). -/
def LimitRowSlabLimitOnExtensionStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{0} E Y) (S : ℝ),
    (∀ k, S < (Z k).tolerance⁻¹) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{0} (Ioc (-S) 0))
      (C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamilyOn Z φ R o).flow)
        (Ioc (-S) 0)),
    IsLimitRowSlabLimitOn Z φ (Ioc (-S) 0) R C →
    ∃ Q : Set R.flow.SpaceTime, Q.Countable ∧ ∀ κ : ℕ → ℕ, StrictMono κ →
      (∀ q ∈ Q, ∃ v : ℝ≥0∞, Hered (LimitRowWindowConvOn Z φ S R C) κ q v) →
      ∃ rad : R.flow.SpaceTime → ℝ≥0∞, ∀ z, LimitRowWindowConvOn Z φ S R C κ z (rad z)

/-! ## (W2) over (W2a), (W2b) -/

/-- **(W2) over (W2a) and (W2b).** The diagonal (`exists_subseq_limitRowWindowConvOn`) gives
`ψ` and `r̃` with the window clause at every point along `ψ`; the correspondence of the
subsequence is `C` reindexed along `ψ` (`isLimitRowSlabLimitOn_subseq`), and the clause at
every point is `IsThm1528RadiusOn` on every window of every tail. -/
theorem limitRowSlabLimitOnRadiusSelection_of_children
    (hsel : LimitRowSlabLimitOnPointSelectionStatement E)
    (hext : LimitRowSlabLimitOnExtensionStatement E) :
    LimitRowSlabLimitOnRadiusSelectionStatement E := by
  intro _ Y Z S hS φ R C hZ
  obtain ⟨ψ, hψ, rad, hrad⟩ := exists_subseq_limitRowWindowConvOn hS hZ
    (hsel Z S hS φ R C hZ) (hext Z S hS φ R C hZ)
  exact ⟨ψ, hψ, limitRowSubseqCorrespondenceOn Z φ R C ψ, isLimitRowSlabLimitOn_subseq hZ hψ,
    rad, fun a M ha hSet z hsw W hW hconv => hrad z a M ha hSet hsw W hW hconv⟩

end RicciFlow.Bamler.Structure
