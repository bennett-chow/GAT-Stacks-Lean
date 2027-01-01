/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialCutInverse

/-! # A strict weight on exactly the chosen open -/

noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open DifferentialGeometry.PDE.RicciFlow Filter
open scoped Topology ContDiff

namespace MMPCheck.Projective

universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- The strict Levi term uses the model immersion. The base term pays
for the denominator. In the fixed class only the value at time zero
of the affine estimate is used, so no divisor power comparison enters. -/
theorem spatial_strict_weight : SpatialStrictWeight 𝒜 := by
  intro τ B _ _ _ ℬ _ β ι _ _ v hv w hw ha hb M X _ p i _ j V hV Y _ _ m ε _ hm E _ _
    c₀ c₁ hc₀ hc₁
  obtain ⟨L, hl, N, hn, g, hg, he, hrows⟩ :=
    spatial_cut_inverse 𝒜 ℬ v hv w hw ha hb p i j V hV
  obtain ⟨q, C, hC, hc, hq⟩ := native_disc_normalized_rows 𝒜 (p ≫ i) v hv ha hn g hg m ε hm
  obtain ⟨κ, c, _, hk, hcp, _, hu⟩ :=
    native_disc_strict_pole (E := E) (ι := ι) (J := β) (L := L)
      N 1 1 0 c₀ c₁ 1 hn Nat.one_pos le_rfl zero_lt_one hc₀ hc₁ one_pos
  refine ⟨q, κ, c, hc, hk, hcp, fun y => (hq y).2.1.trans (he (p (m y))).symm,
    (native_disc_log_levels q κ hc hk).1, fun y hy =>
      mul_nonpos_of_nonneg_of_nonpos hk.le (Real.log_nonpos hy.le (hq y).1.2), ?_⟩
  intro γ x a k P h hp hZ hW Z W u t h₁ h₂
  have hd := native_disc_smooth_weight 𝒜 (p ≫ i) v hv ha g hg (m ∘ γ) (fun z => ε (γ z))
    x a (q ∘ γ) C hC hZ (fun y hy => ((hq (γ y)).2.2 a hy).2)
  refine ⟨hd.2 hp κ, ?_⟩
  let z := fun r => Z (Away.isLocalizationElem (hv a) (hv r))
  let f := fun r l => Z (Away.isLocalizationElem (hv a) (hg r l))
  let d := fun l => W (Away.isLocalizationElem (hw k) (hw l))
  have H : ∀ᶠ y in 𝓝 x,
      q (γ y) = (∑ r, ∑ l, ‖f r l y‖ ^ 2) / (C * (∑ r, ‖z r y‖ ^ 2) ^ N) ∧
      d k y = 1 ∧ ∀ r l, f r l y = f r k y * d l y := by
    filter_upwards [hZ.1, hW.1] with y hy hy'
    simp only [z, f, d, Z, W, nativeDiscPatchEval, dite_eq_left hy, dite_eq_left hy']
    exact ⟨((hq (γ y)).2.2 a hy).2, hrows (m (γ y)) (ε (γ y)) a hy k hy'⟩
  have he' : ∀ᶠ y in 𝓝 x, ∀ r l, f r l y * d k y = f r k y * d l y := by
    filter_upwards [H] with y hy
    intro r l
    rw [hy.2.1, mul_one]
    exact hy.2.2 r l
  have hF (r l) : ContDiffAt ℂ 2 (f r l) x :=
    (native_disc_pole_charts 𝒜 (p ≫ i) v hv ha (m ∘ γ) (fun y => ε (γ y)) x a hZ
      (Away.isLocalizationElem (hv a) (hg r l))).of_le (by simp)
  obtain ⟨r, l, hl'⟩ := (hq (γ x)).2.1.mp hp
  have hx := hZ.1.self_of_nhds
  have hf : f r l x ≠ 0 := by
    simp only [f, Z, nativeDiscPatchEval, dite_eq_left hx]
    exact (native_disc_row_value 𝒜 (p ≫ i) (m (γ x)) (ε (γ x)) (hv a) hx (hg r l) hn).1.mpr hl'
  have hz : z a x ≠ 0 := by
    simp only [z, Z, nativeDiscPatchEval, dite_eq_left hx]
    exact (native_disc_row_value 𝒜 (p ≫ i) (m (γ x)) (ε (γ x)) (hv a) hx
      (hv a) Nat.one_pos).1.mpr hx
  have hz' (r) : ContDiffAt ℂ 2 (z r) x := (hZ.2.2 r).of_le (by simp)
  have h₃ (ξ) : 0 ≤ nativeDiscLevi P x ξ + 1 * nativeDiscLevi (fun _ => 0) x ξ := by
    have hb' := (native_disc_log_sum z x hz' ⟨a, hz⟩).2 ξ
    have hp' := (mul_nonneg hc₀.le hb').trans (h₂ ξ)
    simpa [nativeDiscLevi] using hp'
  have hdk : d k x ≠ 0 := H.self_of_nhds.2.1.trans_ne one_ne_zero
  obtain ⟨_, _, _, h₆⟩ := hu d z f x k P (fun _ => 0) (q ∘ γ) h C (q (γ x))
    (fun l => (hW.2.2 l).of_le (by simp)) hz' hF hdk ⟨a, hz⟩ ⟨r, l, hf⟩ he' hC
    ⟨hp, (hq (γ x)).1.2⟩ (by simp) (hq (γ x)).1.2 (H.mono fun _ hy => hy.1) h₁ h₂ h₃
  intro ξ
  simpa only [zero_mul, add_zero, Function.comp_def] using h₆ 0 ⟨le_rfl, le_rfl⟩ ξ


end MMPCheck.Projective
end
