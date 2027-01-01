/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550CompletenessTwoChildren

/-! # Uniform local lines extend to global lines

Proof of the generic child `UnitLineExtensionStatement` (`Thm1550CompletenessTwoChildren.lean`)
of Bamler III, Theorem 15.50 (v). Choose the local curves once. Forward: `p₀ = z`,
`p_{j+1} = c_{p_j}(δ)`, and `γ(σ) = c_{p_j}(σ - jδ)` with `j = ⌊σ/δ⌋₊`; on each closed piece
`[jδ, (j+1)δ]` this is a translate of `c_{p_j}`, and the pieces are glued by the triangle
inequality at the grid points. Backward: the same with the reversed curves and `-f`. The two
rays are glued at `0`.
-/

set_option autoImplicit false
noncomputable section
open Set
universe u

namespace RicciFlow.Bamler.Structure
namespace UnitLineExtension

variable {X : Type*} [PseudoMetricSpace X]

/-- Gluing two `1`-Lipschitz pieces of a curve that meet at a point `b`, with the first piece
to the left of `b` and the second to the right. -/
theorem lipschitzOnWith_one_union {g : ℝ → X} {s t : Set ℝ} {b : ℝ}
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

/-- The forward half: uniform forward curves on `[0, δ]` through good points extend to a
`1`-Lipschitz ray on `[0, ∞)`. -/
theorem forward (Good : X → Prop) (f : X → ℝ) (δ : ℝ) (hδ : 0 < δ) (c : X → ℝ → X)
    (hc0 : ∀ z, Good z → c z 0 = z)
    (hcG : ∀ z, Good z → ∀ σ ∈ Icc 0 δ, Good (c z σ))
    (hcL : ∀ z, Good z → LipschitzOnWith 1 (c z) (Icc 0 δ))
    (hcf : ∀ z, Good z → ∀ σ ∈ Icc 0 δ, f (c z σ) = f z + σ)
    (z : X) (hz : Good z) :
    ∃ γ : ℝ → X, γ 0 = z ∧ (∀ σ, 0 ≤ σ → Good (γ σ)) ∧ LipschitzOnWith 1 γ (Ici 0) ∧
      ∀ σ, 0 ≤ σ → f (γ σ) = f z + σ := by
  let p : ℕ → X := fun j => Nat.rec z (fun _ x => c x δ) j
  have hp0 : p 0 = z := rfl
  have hpS : ∀ j, p (j + 1) = c (p j) δ := fun _ => rfl
  have hδI : δ ∈ Icc 0 δ := ⟨hδ.le, le_rfl⟩
  have hpG : ∀ j, Good (p j) := by
    intro j
    induction j with
    | zero => exact hz
    | succ j ih => rw [hpS]; exact hcG _ ih δ hδI
  have hpf : ∀ j : ℕ, f (p j) = f z + j * δ := by
    intro j
    induction j with
    | zero => simp [hp0]
    | succ j ih => rw [hpS, hcf _ (hpG j) δ hδI, ih]; push_cast; ring
  let γ : ℝ → X := fun σ => c (p ⌊σ / δ⌋₊) (σ - ⌊σ / δ⌋₊ * δ)
  -- the fractional part lies in `[0, δ]`
  have hfrac : ∀ σ, 0 ≤ σ → σ - ⌊σ / δ⌋₊ * δ ∈ Icc 0 δ := by
    intro σ hσ
    have h1 : (⌊σ / δ⌋₊ : ℝ) ≤ σ / δ := Nat.floor_le (div_nonneg hσ hδ.le)
    have h2 : σ / δ < ⌊σ / δ⌋₊ + 1 := Nat.lt_floor_add_one _
    rw [le_div_iff₀ hδ] at h1
    rw [div_lt_iff₀ hδ] at h2
    constructor <;> nlinarith
  -- on each closed piece `γ` is a translate of one local curve
  have hpiece : ∀ j : ℕ, ∀ σ ∈ Icc (j * δ) ((j + 1) * δ), γ σ = c (p j) (σ - j * δ) := by
    intro j σ hσ
    have hσ0 : 0 ≤ σ / δ := div_nonneg (le_trans (by positivity) hσ.1) hδ.le
    rcases eq_or_lt_of_le hσ.2 with h | h
    · have hfl : ⌊σ / δ⌋₊ = j + 1 := by
        rw [h, mul_div_assoc, div_self hδ.ne', mul_one]
        exact_mod_cast Nat.floor_natCast (j + 1)
      simp only [γ, hfl]
      push_cast
      rw [h, sub_self, hc0 (p (j + 1)) (hpG (j + 1)), hpS]
      congr 1
      ring
    · have hfl : ⌊σ / δ⌋₊ = j := by
        rw [Nat.floor_eq_iff hσ0]
        constructor
        · rw [le_div_iff₀ hδ]; exact hσ.1
        · rw [div_lt_iff₀ hδ]; exact h
      simp only [γ, hfl]
  have hpieceL : ∀ j : ℕ, LipschitzOnWith 1 γ (Icc (j * δ) ((j + 1) * δ)) := by
    intro j
    refine LipschitzOnWith.mk_one fun x hx y hy => ?_
    rw [hpiece j x hx, hpiece j y hy]
    have hx' : x - j * δ ∈ Icc 0 δ := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hy' : y - j * δ ∈ Icc 0 δ := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have := (hcL _ (hpG j)).dist_le_mul _ hx' _ hy'
    simp only [NNReal.coe_one, one_mul] at this
    refine this.trans (le_of_eq ?_)
    rw [Real.dist_eq, Real.dist_eq]
    ring_nf
  have hinit : ∀ n : ℕ, LipschitzOnWith 1 γ (Icc 0 ((n + 1) * δ)) := by
    intro n
    induction n with
    | zero => simpa using hpieceL 0
    | succ n ih =>
      have hle : (0 : ℝ) ≤ ((n : ℝ) + 1) * δ := by positivity
      have hle' : ((n : ℝ) + 1) * δ ≤ ((n + 1 : ℕ) + 1) * δ := by
        push_cast; nlinarith
      rw [← Icc_union_Icc_eq_Icc hle hle']
      refine lipschitzOnWith_one_union (b := ((n : ℝ) + 1) * δ)
        (fun x hx => hx.2) (fun x hx => hx.1) ⟨hle, le_rfl⟩ ⟨le_rfl, hle'⟩ ih ?_
      have := hpieceL (n + 1)
      push_cast at this ⊢
      exact this
  refine ⟨γ, ?_, ?_, ?_, ?_⟩
  · simp [γ, hp0, hc0 z hz]
  · intro σ hσ
    exact hcG _ (hpG _) _ (hfrac σ hσ)
  · refine LipschitzOnWith.mk_one fun x hx y hy => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (max x y / δ)
    have hm : max x y ≤ ((n : ℝ) + 1) * δ := by
      rw [div_le_iff₀ hδ] at hn
      nlinarith
    have hx' : x ∈ Icc 0 ((n + 1) * δ) := ⟨hx, (le_max_left x y).trans hm⟩
    have hy' : y ∈ Icc 0 ((n + 1) * δ) := ⟨hy, (le_max_right x y).trans hm⟩
    simpa using (hinit n).dist_le_mul x hx' y hy'
  · intro σ hσ
    change f (c (p ⌊σ / δ⌋₊) (σ - ⌊σ / δ⌋₊ * δ)) = f z + σ
    rw [hcf _ (hpG _) _ (hfrac σ hσ), hpf]
    ring

end UnitLineExtension

open UnitLineExtension in
/-- **`UnitLineExtensionStatement` holds.** Uniform local lines through good points extend to
global `1`-Lipschitz lines. -/
theorem unitLineExtension : UnitLineExtensionStatement.{u} := by
  intro X _ Good f δ hδ H z hz
  choose! c hc0 hcG hcL hcf using H
  have hsub : Icc 0 δ ⊆ Icc (-δ) δ := fun σ hσ => ⟨by linarith [hσ.1], hσ.2⟩
  have hneg : ∀ σ ∈ Icc 0 δ, -σ ∈ Icc (-δ) δ := fun σ hσ =>
    ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  -- forward ray
  obtain ⟨γp, hγp0, hγpG, hγpL, hγpf⟩ := forward Good f δ hδ c hc0
    (fun z hz σ hσ => hcG z hz σ (hsub hσ)) (fun z hz => (hcL z hz).mono hsub)
    (fun z hz σ hσ => hcf z hz σ (hsub hσ)) z hz
  -- backward ray, from the reversed curves and `-f`
  obtain ⟨γm, hγm0, hγmG, hγmL, hγmf⟩ := forward Good (fun x => -f x) δ hδ
    (fun z σ => c z (-σ)) (fun z hz => by simpa using hc0 z hz)
    (fun z hz σ hσ => hcG z hz _ (hneg σ hσ))
    (fun z hz => LipschitzOnWith.mk_one fun x hx y hy => by
      have := (hcL z hz).dist_le_mul _ (hneg x hx) _ (hneg y hy)
      simpa [dist_neg_neg] using this)
    (fun z hz σ hσ => by simp only [hcf z hz _ (hneg σ hσ)]; ring) z hz
  let γ : ℝ → X := fun σ => if 0 ≤ σ then γp σ else γm (-σ)
  have hγpos : ∀ σ, 0 ≤ σ → γ σ = γp σ := fun σ hσ => by simp [γ, hσ]
  have hγneg : ∀ σ, σ ≤ 0 → γ σ = γm (-σ) := by
    intro σ hσ
    rcases eq_or_lt_of_le hσ with h | h
    · subst h
      simp [γ, hγp0, hγm0]
    · simp [γ, not_le.mpr h]
  refine ⟨γ, by simp [γ, hγp0], ?_, ?_, ?_⟩
  · intro σ
    rcases le_total 0 σ with h | h
    · rw [hγpos σ h]; exact hγpG σ h
    · rw [hγneg σ h]; exact hγmG _ (neg_nonneg.mpr h)
  · rw [← lipschitzOnWith_univ, ← Iic_union_Ici (a := (0 : ℝ))]
    refine lipschitzOnWith_one_union (b := 0) subset_rfl subset_rfl (mem_Iic.mpr le_rfl)
      (mem_Ici.mpr le_rfl)
      ?_ ?_
    · refine LipschitzOnWith.mk_one fun x hx y hy => ?_
      rw [hγneg x hx, hγneg y hy]
      have := hγmL.dist_le_mul (-x) (mem_Ici.mpr (neg_nonneg.mpr (mem_Iic.mp hx))) (-y)
        (mem_Ici.mpr (neg_nonneg.mpr (mem_Iic.mp hy)))
      simpa [dist_neg_neg] using this
    · refine LipschitzOnWith.mk_one fun x hx y hy => ?_
      rw [hγpos x hx, hγpos y hy]
      simpa using hγpL.dist_le_mul x hx y hy
  · intro σ
    rcases le_total 0 σ with h | h
    · rw [hγpos σ h]; exact hγpf σ h
    · rw [hγneg σ h]
      have := hγmf _ (neg_nonneg.mpr h)
      linarith

end RicciFlow.Bamler.Structure
