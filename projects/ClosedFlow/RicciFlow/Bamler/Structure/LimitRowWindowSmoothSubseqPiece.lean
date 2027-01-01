/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1528SelectionBridge
import RicciFlow.Bamler.Structure.LimitRowRegularStar

/-! # Pieces of the subsequence principle for `ℛ*` on limit-row windows

Bamler II (Inventiones 2023), Definition 9.20 and Theorem 9.21 / Lemma 9.23; Bamler III,
arXiv:2009.03243v2, Lemma 15.16 (`Lem_tdrrm`). This file supplies the pieces used by
`LimitRowWindowSmoothSubseq.lean`:

* `limitRowWindowRadiusSeq` — the row curvature radii `r_Rm(x_k)` of a window family, at the
  untranslated time `T_k + t_k` (the sequence of `IsThm1528Radius`);
* `exists_limitRowWindow_subseq_family` (**proved**) — a window family of `(φ, M)` converging
  within the window correspondence restricts, along a strict subsequence `κ` with
  `M ≤ κ (k + M')`, to a window family of `(φ ∘ κ, M')` converging within the window
  correspondence of `thm1528SubseqCorrespondence Z φ R C κ`, with the same limit point and the
  radii `k ↦ ρ (κ (k + M') - M)`;
* `LimitRowWindowSmoothRadiusStatement` (**child**) — at a point of `ℛ*` of a window, the row
  curvature radii along every family converging to it within the window correspondence have
  positive `liminf` (witness independence of Definition 9.20).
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

/-- The row curvature radii `r_Rm(x_k)` (at the untranslated time `T_k + t_k`) of a window
family `x` of the tail `M`. -/
def limitRowWindowRadiusSeq [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (M : ℕ) (a : ℝ) (W : ∀ o, (limitRowWindow Z φ R M a o).flow.SpaceTime) : ℕ → ℝ≥0∞ :=
  fun k => curvatureRadius (Z (φ (k + M))).S (limitRowWindowRowPoint Z φ R M a k (W (some k)))
    ((Z (φ (k + M))).T + (W (some k)).time)

/-- **Restriction of a converging window family to a subsequence window.** A window family of
`(φ, M)` converging within the window correspondence gives, along a strict `κ` with
`M ≤ κ (k + M')`, a window family of `(φ ∘ κ, M')` with the same limit point, converging within
the window correspondence of `C` reindexed along `κ`, whose radii are those of the original
family at the indices `κ (k + M') - M`. -/
theorem exists_limitRowWindow_subseq_family [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {a : ℝ} {M M' : ℕ} {κ : ℕ → ℕ} (hκ : StrictMono κ)
    (hMκ : ∀ k, M ≤ κ (k + M')) (W : ∀ o, (limitRowWindow Z φ R M a o).flow.SpaceTime)
    (hconv : (limitRowWindowCorrespondence Z φ R C M a).PointConvergesWithin
      (fun o => (W o).time) (fun o => (W o).point) (∅ ∩ Ioo a 0)) :
    ∃ W' : ∀ o, (limitRowWindow Z (φ ∘ κ) R M' a o).flow.SpaceTime, W' none = W none ∧
      (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) M'
          a).PointConvergesWithin (fun o => (W' o).time) (fun o => (W' o).point)
          (∅ ∩ Ioo a 0) ∧
      ∀ k, limitRowWindowRadiusSeq Z (φ ∘ κ) R M' a W' k =
        limitRowWindowRadiusSeq Z φ R M a W (κ (k + M') - M) := by
  let σ : ℕ → ℕ := fun k => κ (k + M') - M
  have hs : ∀ k, σ k + M = κ (k + M') := fun k => by
    have := hMκ k
    change κ (k + M') - M + M = κ (k + M')
    omega
  have hσ : StrictMono σ := by
    intro i j hij
    have h1 := hκ (Nat.add_lt_add_right hij M')
    have h2 := hs i
    have h3 := hs j
    omega
  let Q : ℕ → Type u := fun i =>
    (((Z i).slabPair).restrict
      (inter_subset_left : Icc (Z i).shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow.SpaceTime
  let W' : ∀ o, (limitRowWindow Z (φ ∘ κ) R M' a o).flow.SpaceTime :=
    fun o => match o with
    | none => W none
    | some k => cast (congrArg (fun j => Q (φ j)) (hs k)) (W (some (σ k)))
  let g : Option ℕ → Option ℕ := fun o => Option.map (· + M) (Option.map σ o)
  have h1 := hconv.comp_strictMono hσ
  have hg : (fun o => Option.map κ (Option.map (· + M') o)) = g := by
    funext o
    cases o with
    | none => rfl
    | some k => exact congrArg some (hs k).symm
  have hW' : HEq W' (fun o : Option ℕ => W (o.map σ)) := by
    refine Function.hfunext rfl fun o o' ho => ?_
    obtain rfl := eq_of_heq ho
    cases o with
    | none => rfl
    | some k => exact cast_heq _ _
  have h3 := selbr_window_transport_symm (W := Ioo a 0) (J := ∅ ∩ Ioo a 0) C
    (Option.map κ) (Option.map (· + M')) g hg
    (thm1528_subseq_domains_eq Z φ κ) (thm1528_subseq_family_heq Z φ κ R)
    (thm1528SubseqCorrespondence_heq Z φ R C κ) hW' h1
  have hcast : ∀ (j j' : ℕ) (e : j' = j) (x : Q (φ j')),
      curvatureRadius (Z (φ j)).S (cast (congrArg (fun j => Q (φ j)) e) x).point.val
          ((Z (φ j)).T + ((cast (congrArg (fun j => Q (φ j)) e) x).time : ℝ)) =
        curvatureRadius (Z (φ j')).S x.point.val ((Z (φ j')).T + (x.time : ℝ)) := by
    rintro j j' rfl x
    rfl
  exact ⟨W', rfl, h3, fun k => hcast _ _ (hs k) (W (some (σ k)))⟩

variable (E) in
/-- **Child (witness independence of Definition 9.20 on windows; Bamler II Theorem 9.21,
Lemma 9.23).** If the limit point of a family converging within the window correspondence lies
in `ℛ*` of the window, the row curvature radii along the family have positive `liminf`.

*Why true.* Smooth convergence at `x_∞` gives, on a neighbourhood of `x_∞`, diffeomorphisms
onto open subsets of the rows along which the metrics converge smoothly (Theorem 9.21); points
converging to `x_∞` within the correspondence eventually lie in these images and converge in
the charts (Lemma 9.23), so the curvature of the rows is uniformly bounded on parabolic
neighbourhoods of a fixed size around them, i.e. `r_Rm(x_k)` is bounded below. -/
def LimitRowWindowSmoothRadiusStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ)
      (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
          (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
      (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
      (W : ∀ o, (limitRowWindow Z φ R M a o).flow.SpaceTime),
      W none ∈ smoothSet (limitRowWindowCorrespondence Z φ R C M a) (∅ ∩ Ioo a 0)
          hS.ordConnected_times hIn hS.regularPartsCompatible' →
      (limitRowWindowCorrespondence Z φ R C M a).PointConvergesWithin
          (fun o => (W o).time) (fun o => (W o).point) (∅ ∩ Ioo a 0) →
      0 < liminf (fun k => curvatureRadius (Z (φ (k + M))).S
          (limitRowWindowRowPoint Z φ R M a k (W (some k)))
          ((Z (φ (k + M))).T + (W (some k)).time)) atTop

end RicciFlow.Bamler.Structure
