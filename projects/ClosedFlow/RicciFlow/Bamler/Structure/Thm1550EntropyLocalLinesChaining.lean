/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550EntropyLocalLinesChildren

/-! # Chaining local lines in a compact set

Proof of the generic child `Thm1550CompactLineChainingStatement`
(`Thm1550EntropyLocalLinesChildren.lean`) of Bamler III, Theorem 15.50 (v), TeX line 5397.

1. *Uniform length on `K`* (`thm1550_uniform_lines`): the neighbourhoods of the hypothesis
   cover the compact `K`; a finite subcover gives one length `ε > 0` for every point of `K`.
2. *Two-sided induction* (`thm1550_line_step`): a line through `z` on `[-r, r]` whose endpoints
   lie in `K` extends to `[-(r + δ), r + δ]`, `δ ≤ ε`, by attaching the local lines through its
   endpoints; the three pieces are glued by the triangle inequality at `±r`
   (`thm1550_lipschitzOnWith_one_union`). With `δ = ρ / (2N)`, `N = ⌈ρ / 2ε⌉₊`, the endpoints of
   the line on `[-nδ, nδ]`, `n < N`, are at distance `≤ nδ < ρ` from `z`, hence in `K`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
universe u

namespace RicciFlow.Bamler.Structure

variable {X : Type*} [PseudoMetricSpace X]

/-- Gluing two `1`-Lipschitz pieces of a curve that meet at a point `b`, the first to the left
of `b` and the second to the right. -/
theorem thm1550_lipschitzOnWith_one_union {g : ℝ → X} {s t : Set ℝ} {b : ℝ}
    (hs : s ⊆ Iic b) (ht : t ⊆ Ici b) (hbs : b ∈ s) (hbt : b ∈ t)
    (hgs : LipschitzOnWith 1 g s) (hgt : LipschitzOnWith 1 g t) :
    LipschitzOnWith 1 g (s ∪ t) := by
  have key : ∀ x ∈ s, ∀ y ∈ t, dist (g x) (g y) ≤ dist x y := by
    intro x hx y hy
    have h1 := hgs.dist_le_mul x hx b hbs
    have h2 := hgt.dist_le_mul b hbt y hy
    have hxb : x ≤ b := hs hx
    have hby : b ≤ y := ht hy
    simp only [NNReal.coe_one, one_mul] at h1 h2
    rw [Real.dist_eq] at h1 h2 ⊢
    calc dist (g x) (g y) ≤ dist (g x) (g b) + dist (g b) (g y) := dist_triangle _ _ _
      _ ≤ |x - b| + |b - y| := add_le_add h1 h2
      _ = |x - y| := by
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]
        ring
  refine LipschitzOnWith.mk_one fun x hx y hy => ?_
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · simpa using hgs.dist_le_mul x hx y hy
  · exact key x hx y hy
  · rw [dist_comm, dist_comm x]
    exact key y hy x hx
  · simpa using hgt.dist_le_mul x hx y hy

/-- A translate of a `1`-Lipschitz piece is `1`-Lipschitz. -/
theorem thm1550_lipschitzOnWith_shift {h : ℝ → X} {s t : Set ℝ} {r : ℝ}
    (hL : LipschitzOnWith 1 h s) (hst : ∀ σ ∈ t, σ + r ∈ s) :
    LipschitzOnWith 1 (fun σ => h (σ + r)) t := by
  refine LipschitzOnWith.mk_one fun a ha b hb => ?_
  have := hL.dist_le_mul _ (hst a ha) _ (hst b hb)
  simpa [dist_add_right] using this

/-- A `1`-Lipschitz piece stays `1`-Lipschitz under a change on the complement. -/
theorem thm1550_lipschitzOnWith_congr {g h : ℝ → X} {s : Set ℝ} (hg : LipschitzOnWith 1 g s)
    (e : EqOn g h s) : LipschitzOnWith 1 h s := by
  intro a ha b hb
  rw [← e ha, ← e hb]
  exact hg ha hb

/-- An `f`-line in `S` through `q` on `[-r, r]`. -/
abbrev Thm1550IsLine (S : Set X) (f : X → ℝ) (q : X) (r : ℝ) (c : ℝ → X) : Prop :=
  c 0 = q ∧ (∀ σ ∈ Icc (-r) r, c σ ∈ S) ∧ LipschitzOnWith 1 c (Icc (-r) r) ∧
    ∀ σ ∈ Icc (-r) r, f (c σ) = f q + σ

/-- Lines restrict to shorter intervals. -/
theorem Thm1550IsLine.mono {S : Set X} {f : X → ℝ} {q : X} {r r' : ℝ} {c : ℝ → X}
    (h : Thm1550IsLine S f q r c) (hr : r' ≤ r) : Thm1550IsLine S f q r' c := by
  have hsub : Icc (-r') r' ⊆ Icc (-r) r := Icc_subset_Icc (by linarith) hr
  exact ⟨h.1, fun σ hσ => h.2.1 σ (hsub hσ), h.2.2.1.mono hsub,
    fun σ hσ => h.2.2.2 σ (hsub hσ)⟩

/-- **Uniform length on a compact set.** -/
theorem thm1550_uniform_lines {S K : Set X} {f : X → ℝ} (hK : IsCompact K) (hKS : K ⊆ S)
    (hloc : ∀ p ∈ S, ∃ U ∈ 𝓝 p, ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ U, q ∈ S → ∃ c : ℝ → X,
      Thm1550IsLine S f q ε c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ K, ∃ c : ℝ → X, Thm1550IsLine S f q ε c := by
  classical
  choose U hU ε hε hl using hloc
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun p hp => U p (hKS hp))
    (fun p hp => hU p (hKS hp))
  by_cases hne : t.Nonempty
  · let e : ℝ := t.inf' hne fun p => ε p.1 (hKS p.2)
    have he : 0 < e := (Finset.lt_inf'_iff hne).2 fun p _ => hε p.1 (hKS p.2)
    refine ⟨e, he, fun q hq => ?_⟩
    obtain ⟨p, hpt, hqp⟩ := mem_iUnion₂.1 (ht hq)
    obtain ⟨c, hc⟩ := hl p.1 (hKS p.2) q hqp (hKS hq)
    exact ⟨c, hc.mono (Finset.inf'_le _ hpt)⟩
  · refine ⟨1, one_pos, fun q hq => ?_⟩
    obtain ⟨p, hpt, -⟩ := mem_iUnion₂.1 (ht hq)
    exact absurd ⟨p, hpt⟩ hne

/-- **One step of the two-sided induction.** -/
theorem thm1550_line_step {S : Set X} {f : X → ℝ} {z : X} {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ)
    {g gp gm : ℝ → X} (hg : Thm1550IsLine S f z r g) (hp : Thm1550IsLine S f (g r) δ gp)
    (hm : Thm1550IsLine S f (g (-r)) δ gm) :
    ∃ c : ℝ → X, Thm1550IsLine S f z (r + δ) c := by
  classical
  let c : ℝ → X := fun σ => if r < σ then gp (σ - r) else if σ < -r then gm (σ + r) else g σ
  have hcB : ∀ σ ∈ Icc (-r) r, c σ = g σ := by
    intro σ hσ
    simp only [c, not_lt.2 hσ.2, not_lt.2 hσ.1, ↓reduceIte]
  have hcC : ∀ σ ∈ Icc r (r + δ), c σ = gp (σ - r) := by
    intro σ hσ
    rcases eq_or_lt_of_le hσ.1 with e | e
    · rw [← e, hcB r ⟨by linarith, le_rfl⟩, sub_self, hp.1]
    · simp only [c, e, ↓reduceIte]
  have hcA : ∀ σ ∈ Icc (-(r + δ)) (-r), c σ = gm (σ + r) := by
    intro σ hσ
    rcases eq_or_lt_of_le hσ.2 with e | e
    · rw [e, hcB (-r) ⟨le_rfl, by linarith⟩, neg_add_cancel, hm.1]
    · have h1 : ¬ r < σ := by linarith
      simp only [c, h1, e, ↓reduceIte]
  have hδI : ∀ σ, σ ∈ Icc r (r + δ) → σ - r ∈ Icc (-δ) δ := fun σ hσ =>
    ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hδI' : ∀ σ, σ ∈ Icc (-(r + δ)) (-r) → σ + r ∈ Icc (-δ) δ := fun σ hσ =>
    ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hLA : LipschitzOnWith 1 c (Icc (-(r + δ)) (-r)) :=
    thm1550_lipschitzOnWith_congr (thm1550_lipschitzOnWith_shift hm.2.2.1 hδI')
      fun σ hσ => (hcA σ hσ).symm
  have hLB : LipschitzOnWith 1 c (Icc (-r) r) :=
    thm1550_lipschitzOnWith_congr hg.2.2.1 fun σ hσ => (hcB σ hσ).symm
  have hLC : LipschitzOnWith 1 c (Icc r (r + δ)) :=
    thm1550_lipschitzOnWith_congr (thm1550_lipschitzOnWith_shift (r := -r) hp.2.2.1
      (fun σ hσ => by simpa [sub_eq_add_neg] using hδI σ hσ))
      fun σ hσ => by rw [hcC σ hσ, sub_eq_add_neg]
  have hLAB : LipschitzOnWith 1 c (Icc (-(r + δ)) (-r) ∪ Icc (-r) r) :=
    thm1550_lipschitzOnWith_one_union (fun σ hσ => hσ.2) (fun σ hσ => hσ.1)
      ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩ hLA hLB
  have hL : LipschitzOnWith 1 c ((Icc (-(r + δ)) (-r) ∪ Icc (-r) r) ∪ Icc r (r + δ)) :=
    thm1550_lipschitzOnWith_one_union
      (fun σ hσ => hσ.elim (fun h => show σ ≤ r by linarith [h.2]) fun h => h.2)
      (fun σ hσ => hσ.1) (Or.inr ⟨by linarith, le_rfl⟩) ⟨le_rfl, by linarith⟩ hLAB hLC
  have hcover : ∀ σ ∈ Icc (-(r + δ)) (r + δ),
      σ ∈ Icc (-(r + δ)) (-r) ∨ σ ∈ Icc (-r) r ∨ σ ∈ Icc r (r + δ) := by
    intro σ hσ
    by_cases h1 : σ ≤ -r
    · exact Or.inl ⟨hσ.1, h1⟩
    by_cases h2 : σ ≤ r
    · exact Or.inr (Or.inl ⟨by linarith, h2⟩)
    · exact Or.inr (Or.inr ⟨by linarith, hσ.2⟩)
  have hgr : f (g r) = f z + r := hg.2.2.2 r ⟨by linarith, le_rfl⟩
  have hgm : f (g (-r)) = f z + -r := hg.2.2.2 (-r) ⟨le_rfl, by linarith⟩
  refine ⟨c, (hcB 0 ⟨by linarith, hr⟩).trans hg.1, ?_, ?_, ?_⟩
  · intro σ hσ
    rcases hcover σ hσ with h | h | h
    · rw [hcA σ h]
      exact hm.2.1 _ (hδI' σ h)
    · rw [hcB σ h]
      exact hg.2.1 σ h
    · rw [hcC σ h]
      exact hp.2.1 _ (hδI σ h)
  · refine hL.mono fun σ hσ => ?_
    rcases hcover σ hσ with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · intro σ hσ
    rcases hcover σ hσ with h | h | h
    · rw [hcA σ h, hm.2.2.2 _ (hδI' σ h), hgm]
      ring
    · rw [hcB σ h]
      exact hg.2.2.2 σ h
    · rw [hcC σ h, hp.2.2.2 _ (hδI σ h), hgr]
      ring

/-- **`Thm1550CompactLineChainingStatement`**, proved. -/
theorem thm1550CompactLineChaining : Thm1550CompactLineChainingStatement.{u} := by
  intro X _ S K f hK hKS hloc z ρ hρ hzS hzK
  obtain ⟨ε, hε, hunif⟩ := thm1550_uniform_lines (f := f) hK hKS hloc
  set N : ℕ := ⌈ρ / (2 * ε)⌉₊ with hN
  have hN0 : 0 < N := Nat.ceil_pos.2 (by positivity)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  set δ : ℝ := ρ / 2 / N with hδ
  have hδ0 : 0 < δ := by positivity
  have hδε : δ ≤ ε := by
    have h1 : ρ / (2 * ε) ≤ N := Nat.le_ceil _
    rw [hδ, div_le_iff₀ hNr]
    rw [div_le_iff₀ (by positivity)] at h1
    linarith [h1, show (N : ℝ) * (2 * ε) = 2 * (ε * N) by ring]
  have hNδ : (N : ℝ) * δ = ρ / 2 := by
    have := hNr.ne'
    rw [hδ]
    field_simp
  have key : ∀ n : ℕ, n ≤ N → ∃ c : ℝ → X, Thm1550IsLine S f z (n * δ) c := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨fun _ => z, rfl, fun _ _ => hzS, ?_, ?_⟩
      · refine LipschitzOnWith.mk_one fun a _ b _ => ?_
        simp
      · intro σ hσ
        have : σ = 0 := by
          simp only [Nat.cast_zero, zero_mul, neg_zero] at hσ
          exact le_antisymm hσ.2 hσ.1
        simp [this]
    | succ n ih =>
      intro hn
      obtain ⟨g, hg⟩ := ih (Nat.le_of_succ_le hn)
      have hr : (0 : ℝ) ≤ n * δ := by positivity
      have hlt : (n : ℝ) * δ < ρ := by
        have : (n : ℝ) < N := by exact_mod_cast hn
        nlinarith [mul_lt_mul_of_pos_right this hδ0]
      have hend : ∀ σ ∈ Icc (-(n * δ)) (n * δ), g σ ∈ K := by
        intro σ hσ
        refine hzK _ (hg.2.1 σ hσ) ?_
        have h0 : (0 : ℝ) ∈ Icc (-(n * δ)) (n * δ) := ⟨by linarith, hr⟩
        have hd := hg.2.2.1.dist_le_mul 0 h0 σ hσ
        rw [hg.1] at hd
        simp only [NNReal.coe_one, one_mul, Real.dist_eq, zero_sub, abs_neg] at hd
        have : |σ| ≤ n * δ := abs_le.2 ⟨hσ.1, hσ.2⟩
        linarith
      obtain ⟨hp, hhp⟩ := hunif _ (hend (n * δ) ⟨by linarith, le_rfl⟩)
      obtain ⟨hm, hhm⟩ := hunif _ (hend (-(n * δ)) ⟨le_rfl, by linarith⟩)
      obtain ⟨c, hc⟩ := thm1550_line_step hr hδ0 hg (hhp.mono hδε) (hhm.mono hδε)
      refine ⟨c, ?_⟩
      have e : ((n + 1 : ℕ) : ℝ) * δ = n * δ + δ := by push_cast; ring
      rw [e]
      exact hc
  obtain ⟨c, hc⟩ := key N le_rfl
  rw [hNδ] at hc
  exact ⟨c, hc⟩

end RicciFlow.Bamler.Structure
