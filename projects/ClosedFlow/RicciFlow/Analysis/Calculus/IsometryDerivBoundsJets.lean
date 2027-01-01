/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Eventual uniform jet bounds for sequences of maps on open sets

`EventualJetBound s F r` says that, for all large `k`, the map `F k` is smooth on the open set
`s` and its derivatives of order `≤ r` are bounded on `s` by one constant independent of `k`.
This file proves the closure properties used in the isometry bootstrap
(`IsometryDerivBoundsStatement`): monotonicity, congruence, composition (Faà di Bruno,
`norm_iteratedFDerivWithin_comp_le`), pairing, fixed smooth maps on relatively compact sets, and
the shift between the bounds of `F k` and of `fderiv ℝ (F k)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology Nat
namespace RicciFlow.Analysis

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- **Eventual uniform jet bound.** For all large `k`, `F k` is smooth on `s`, and its
derivatives of order `≤ r` are bounded on `s` by a constant independent of `k`. -/
def EventualJetBound (s : Set X) (F : ℕ → X → Y) (r : ℕ) : Prop :=
  ∃ C : ℝ, ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (F k) s ∧
    ∀ x ∈ s, ∀ i ≤ r, ‖iteratedFDeriv ℝ i (F k) x‖ ≤ C

namespace EventualJetBound

/-- A jet bound of order `r` gives one of every lower order. -/
theorem mono {s : Set X} {F : ℕ → X → Y} {r r' : ℕ} (h : EventualJetBound s F r)
    (hr : r' ≤ r) : EventualJetBound s F r' := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, hC.mono fun k hk => ⟨hk.1, fun x hx i hi => hk.2 x hx i (hi.trans hr)⟩⟩

/-- A jet bound bounds the values. -/
theorem norm_le {s : Set X} {F : ℕ → X → Y} {r : ℕ} (h : EventualJetBound s F r) :
    ∃ C : ℝ, ∀ᶠ k in atTop, ∀ x ∈ s, ‖F k x‖ ≤ C := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, hC.mono fun k hk x hx => by
    simpa [norm_iteratedFDeriv_zero] using hk.2 x hx 0 (Nat.zero_le r)⟩

/-- A jet bound gives eventual smoothness. -/
theorem contDiffOn {s : Set X} {F : ℕ → X → Y} {r : ℕ} (h : EventualJetBound s F r) :
    ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (F k) s := by
  obtain ⟨C, hC⟩ := h
  exact hC.mono fun k hk => hk.1

/-- Jet bounds pass to maps that eventually agree on the open set. -/
theorem congr {s : Set X} (hs : IsOpen s) {F G : ℕ → X → Y} {r : ℕ}
    (h : EventualJetBound s F r) (he : ∀ᶠ k in atTop, EqOn (G k) (F k) s) :
    EventualJetBound s G r := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, (hC.and he).mono fun k hk => ⟨hk.1.1.congr fun x hx => hk.2 hx,
    fun x hx i hi => ?_⟩⟩
  have hloc : G k =ᶠ[𝓝 x] F k := Filter.eventuallyEq_of_mem (hs.mem_nhds hx) hk.2
  rw [(hloc.iteratedFDeriv ℝ i).self_of_nhds]
  exact hk.1.2 x hx i hi

/-- **Composition** (Faà di Bruno): jet bounds of `F k` on `s` and of `G k` on `t`, with `F k`
eventually mapping `s` into `t`, give a jet bound of `G k ∘ F k` on `s`. -/
theorem comp {s : Set X} {t : Set Y} (hs : IsOpen s) (ht : IsOpen t) {F : ℕ → X → Y}
    {G : ℕ → Y → Z} {r : ℕ} (hF : EventualJetBound s F r) (hG : EventualJetBound t G r)
    (hmaps : ∀ᶠ k in atTop, MapsTo (F k) s t) :
    EventualJetBound s (fun k x => G k (F k x)) r := by
  obtain ⟨CF, hCF⟩ := hF
  obtain ⟨CG, hCG⟩ := hG
  set D : ℝ := max CF 1
  have hD1 : 1 ≤ D := le_max_right _ _
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  refine ⟨r ! * max CG 0 * D ^ r, (hCF.and (hCG.and hmaps)).mono fun k hk => ?_⟩
  obtain ⟨⟨hFs, hFb⟩, ⟨hGt, hGb⟩, hm⟩ := hk
  refine ⟨hGt.comp hFs hm, fun x hx i hi => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen i hs hx]
  change ‖iteratedFDerivWithin ℝ i (G k ∘ F k) s x‖ ≤ _
  calc ‖iteratedFDerivWithin ℝ i (G k ∘ F k) s x‖ ≤ i ! * max CG 0 * D ^ i := by
        refine norm_iteratedFDerivWithin_comp_le hGt hFs (mod_cast le_top) ht.uniqueDiffOn
          hs.uniqueDiffOn hm hx (fun j hj => ?_) (fun j hj1 hj => ?_)
        · rw [iteratedFDerivWithin_of_isOpen j ht (hm hx)]
          exact (hGb (F k x) (hm hx) j (hj.trans hi)).trans (le_max_left _ _)
        · rw [iteratedFDerivWithin_of_isOpen j hs hx]
          calc ‖iteratedFDeriv ℝ j (F k) x‖ ≤ D :=
                (hFb x hx j (hj.trans hi)).trans (le_max_left _ _)
            _ ≤ D ^ j := le_self_pow₀ hD1 (by omega)
    _ ≤ r ! * max CG 0 * D ^ r := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hi)
          (le_max_right _ _)) (pow_le_pow_right₀ hD1 hi) (pow_nonneg hD0 _)
          (mul_nonneg (by positivity) (le_max_right _ _))

/-- A fixed map smooth on an open set `O` containing the compact closure of `s` has a jet bound
of every order on `s`. -/
theorem const {s O : Set X} (hO : IsOpen O) {G : X → Y} (hG : ContDiffOn ℝ ∞ G O)
    (hsc : IsCompact (closure s)) (hsO : closure s ⊆ O) (r : ℕ) :
    EventualJetBound s (fun _ => G) r := by
  have hb : ∀ i : ℕ, ∃ C : ℝ, ∀ x ∈ closure s, ‖iteratedFDeriv ℝ i G x‖ ≤ C := by
    intro i
    have hc : ContinuousOn (iteratedFDeriv ℝ i G) O :=
      (hG.continuousOn_iteratedFDerivWithin (m := i) (mod_cast le_top) hO.uniqueDiffOn).congr
        (iteratedFDerivWithin_of_isOpen i hO).symm
    exact hsc.exists_bound_of_continuousOn (hc.mono hsO)
  choose C hC using hb
  refine ⟨∑ i ∈ Finset.range (r + 1), max (C i) 0, Eventually.of_forall fun _ =>
    ⟨hG.mono (subset_closure.trans hsO), fun x hx i hi => ?_⟩⟩
  calc ‖iteratedFDeriv ℝ i G x‖ ≤ max (C i) 0 :=
        (hC i x (subset_closure hx)).trans (le_max_left _ _)
    _ ≤ ∑ j ∈ Finset.range (r + 1), max (C j) 0 :=
        Finset.single_le_sum (f := fun j => max (C j) 0) (fun j _ => le_max_right _ _)
          (Finset.mem_range.2 (Nat.lt_succ_of_le hi))

/-- A fixed globally smooth map has a jet bound of every order on every ball. -/
theorem const_ball [ProperSpace X] {G : X → Y} (hG : ContDiff ℝ ∞ G) (R : ℝ) (r : ℕ) :
    EventualJetBound (Metric.ball (0 : X) R) (fun _ => G) r :=
  const isOpen_univ hG.contDiffOn ((isCompact_closedBall 0 R).of_isClosed_subset
    isClosed_closure Metric.closure_ball_subset_closedBall) (subset_univ _) r

/-- Jet bounds of two families give one of the paired family. -/
theorem prodMk {s : Set X} (hs : IsOpen s) {F : ℕ → X → Y} {G : ℕ → X → Z} {r : ℕ}
    (hF : EventualJetBound s F r) (hG : EventualJetBound s G r) :
    EventualJetBound s (fun k x => (F k x, G k x)) r := by
  obtain ⟨CF, hCF⟩ := hF
  obtain ⟨CG, hCG⟩ := hG
  refine ⟨max CF CG, (hCF.and hCG).mono fun k hk =>
    ⟨hk.1.1.prodMk hk.2.1, fun x hx i hi => ?_⟩⟩
  rw [iteratedFDeriv_prodMk (hk.1.1.contDiffAt (hs.mem_nhds hx))
    (hk.2.1.contDiffAt (hs.mem_nhds hx)) (mod_cast le_top),
    ContinuousMultilinearMap.opNorm_prod]
  exact max_le_max (hk.1.2 x hx i hi) (hk.2.2 x hx i hi)

/-- A jet bound of order `r + 1` of `F k` gives one of order `r` of `fderiv ℝ (F k)`. -/
theorem fderiv {s : Set X} (hs : IsOpen s) {F : ℕ → X → Y} {r : ℕ}
    (h : EventualJetBound s F (r + 1)) :
    EventualJetBound s (fun k => _root_.fderiv ℝ (F k)) r := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, hC.mono fun k hk => ⟨hk.1.fderiv_of_isOpen hs (m := ∞) (by simp),
    fun x hx i hi => ?_⟩⟩
  rw [norm_iteratedFDeriv_fderiv]
  exact hk.2 x hx (i + 1) (by omega)

/-- A jet bound of order `0` of `F k` and one of order `r` of `fderiv ℝ (F k)` give one of order
`r + 1` of `F k`. -/
theorem of_fderiv {s : Set X} {F : ℕ → X → Y} {r : ℕ} (h₀ : EventualJetBound s F 0)
    (h : EventualJetBound s (fun k => _root_.fderiv ℝ (F k)) r) :
    EventualJetBound s F (r + 1) := by
  obtain ⟨C₀, hC₀⟩ := h₀
  obtain ⟨C, hC⟩ := h
  refine ⟨max C₀ C, (hC₀.and hC).mono fun k hk => ⟨hk.1.1, fun x hx i hi => ?_⟩⟩
  rcases i with _ | i
  · exact (hk.1.2 x hx 0 le_rfl).trans (le_max_left _ _)
  · rw [← norm_iteratedFDeriv_fderiv]
    exact (hk.2.2 x hx i (by omega)).trans (le_max_right _ _)

end EventualJetBound

end RicciFlow.Analysis
