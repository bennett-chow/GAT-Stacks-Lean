/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLogLevels
import OriginalDiscPoleChartsSources

/-! # Strict pole on the projective resolution from degree-one charts -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

open Filter
open scoped _root_.Topology ContDiff

/-- Construct the pole on the given compact carrier. No
inverse polynomials, analytic weight or barrier are inputs.
The tangent comparisons use only the degree-one charts and
the original endpoints, before any test of the moving flow. -/
def nativeDiscResolutionPoleContract : Prop :=
  ∀ {τ : Type*} {B : Type u} [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    (ℬ : ℕ → τ) [GradedRing ℬ] {β ι : Type*} [Fintype β] [Fintype ι]
    (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1) (w : ι → B) (hw : ∀ j, w j ∈ ℬ 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ → Algebra.adjoin (ℬ 0) (Set.range w) = ⊤ →
    ∀ {M X : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
      (p : M ⟶ X) (i : X ⟶ Proj 𝒜) [IsClosedImmersion i] (j : M ⟶ Proj ℬ),
    ∀ {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] (m : Y → M)
      (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)] (R : Y → ℝ),
      nativeDiscLocalValues m ε → (∀ y, R y ∈ Set.Icc (0 : ℝ) 1) →
      (∀ y, ∃ (b : β) (U : M.Opens) (_ : IsAffineOpen U)
        (_ : U ≤ (p ≫ i) ⁻¹ᵁ Proj.basicOpen 𝒜 (v b)) (e : Γ(M, U)) (u : Y → ℝ),
        m y ∈ U ∧ ContinuousAt u y ∧
        (∀ t : M, t ∈ M.basicOpen e → ∃ O : X.Opens, p t ∈ O ∧ IsIso (p ∣_ O)) ∧
        ∀ᶠ x in 𝓝 y, ∀ hx : m x ∈ U, 0 ≤ u x ∧
          R x = u x * ‖ε x (M.presheaf.germ U (m x) hx e)‖ ^ 2) →
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E],
      ∃ q : Y → ℝ, Continuous q ∧
        (∀ y, q y ∈ Set.Icc (0 : ℝ) 1 ∧
          (0 < q y ↔ ∃ O : X.Opens, p (m y) ∈ O ∧ IsIso (p ∣_ O))) ∧
        (∀ (γ : E → Y) (x : E) (a : β),
          nativeDiscRegularPatch 𝒜 (p ≫ i) v hv (m ∘ γ) (fun z => ε (γ z)) x a →
          ContDiffAt ℝ ∞ (q ∘ γ) x) ∧
        ∀ S b c₀ c₁ : ℝ, 0 ≤ b → b < S → 0 < c₀ → 0 < c₁ →
        ∃ κ c D : ℝ, 0 < κ ∧ 0 < c ∧ 0 < D ∧
          let l := fun y => κ * Real.log (q y)
          (∀ s : ℝ, IsCompact {y | 0 < q y ∧ s ≤ l y}) ∧
          (∀ y, q y = 0 → ∀ s : ℝ, ∀ᶠ z in 𝓝 y, 0 < q z → l z < s) ∧
          (∀ (γ : E → Y) (x : E) (a : β),
            nativeDiscRegularPatch 𝒜 (p ≫ i) v hv (m ∘ γ) (fun z => ε (γ z)) x a →
            0 < q (γ x) → ContDiffAt ℝ ∞ (l ∘ γ) x) ∧
          ∀ (γ : E → Y) (x : E) (a : β) (k : ι) (P A₁ h : E → ℝ), 0 < R (γ x) →
            nativeDiscRegularPatch 𝒜 (p ≫ i) v hv (m ∘ γ) (fun z => ε (γ z)) x a →
            nativeDiscRegularPatch ℬ j w hw (m ∘ γ) (fun z => ε (γ z)) x k →
            let Z := nativeDiscPatchEval 𝒜 (p ≫ i) (m ∘ γ) (fun z => ε (γ z)) (v a)
            let W := nativeDiscPatchEval ℬ j (m ∘ γ) (fun z => ε (γ z)) (w k)
            let u := fun y => Real.log (∑ t, ‖W (Away.isLocalizationElem (hw k) (hw t)) y‖ ^ 2)
            let t := fun y => ∑ r, ‖Z (Away.isLocalizationElem (hv a) (hv r)) y‖ ^ 2
            (∀ ξ, c₁ * h ξ ≤ nativeDiscLevi u x ξ) →
            (∀ ξ, c₀ * nativeDiscLevi (Real.log ∘ t) x ξ ≤ nativeDiscLevi P x ξ) →
            (∀ ξ, 0 ≤ nativeDiscLevi P x ξ + S * nativeDiscLevi A₁ x ξ) →
            (-D) * (1 - Real.log (R (γ x))) ≤ l (γ x) ∧ l (γ x) ≤ 0 ∧
            ∀ r ∈ Set.Icc (0 : ℝ) b, ∀ ξ, c * h ξ ≤
              nativeDiscLevi P x ξ + r * nativeDiscLevi A₁ x ξ + nativeDiscLevi (l ∘ γ) x ξ

/-- The weight is fixed before choosing the proper endpoint.
Apply the row formula on the whole overlap of the two charts. -/
theorem native_disc_resolution_pole : nativeDiscResolutionPoleContract 𝒜 := by
  intro τ B _ _ _ ℬ _ β ι _ _ v hv w hw ha hb M X _ p i _ j Y _ _ m ε _ R hm hR hr E _ _
  obtain ⟨L, hl, N, hn, g, hg, q, C, K, δ, hC, hK, hδ, hc, hq⟩ :=
    native_disc_pole_weight 𝒜 ℬ v hv w hw ha hb p i j m ε R hm hR hr
  have hd (γ : E → Y) (x : E) (a : β)
      (hx : nativeDiscRegularPatch 𝒜 (p ≫ i) v hv (m ∘ γ) (fun z => ε (γ z)) x a) :
      ContDiffAt ℝ ∞ (q ∘ γ) x :=
    (native_disc_smooth_weight 𝒜 (p ≫ i) v hv ha g hg (m ∘ γ) (fun z => ε (γ z))
      x a (q ∘ γ) C hC hx (fun y hy => ((hq (γ y)).2.2.2 a hy).2.1)).1
  refine ⟨q, hc, fun y => ⟨(hq y).1, (hq y).2.2.1⟩, hd, ?_⟩
  intro S b c₀ c₁ h₀ hs hc₀ hc₁
  obtain ⟨κ, c, D, hk, hcp, hD, hu⟩ :=
    native_disc_strict_pole (E := E) (ι := ι) (J := β) (L := L)
      N K S b c₀ c₁ δ hn hK h₀ hs hc₀ hc₁ hδ
  obtain ⟨hlev, hesc⟩ := native_disc_log_levels q κ hc hk
  refine ⟨κ, c, D, hk, hcp, hD, hlev, hesc, ?_, ?_⟩
  · exact fun γ x a hx hp => contDiffAt_const.mul ((hd γ x a hx).log hp.ne')
  intro γ x a k P A₁ h hx hZ hW Z W u t h₁ h₂ h₃
  let z := fun r => Z (Away.isLocalizationElem (hv a) (hv r))
  let f := fun r l => Z (Away.isLocalizationElem (hv a) (hg r l))
  let d := fun l => W (Away.isLocalizationElem (hw k) (hw l))
  have H : ∀ᶠ y in 𝓝 x, z a y ≠ 0 ∧
      q (γ y) = (∑ r, ∑ l, ‖f r l y‖ ^ 2) / (C * (∑ r, ‖z r y‖ ^ 2) ^ N) ∧
      (0 < q (γ y) ↔ ∃ r l, f r l y ≠ 0) ∧ d k y = 1 ∧
      ∀ r l, f r l y = f r k y * d l y := by
    filter_upwards [hZ.1, hW.1] with y hy hy'
    simp only [z, f, d, Z, W, nativeDiscPatchEval, dite_eq_left hy, dite_eq_left hy']
    obtain ⟨h₄, h₅, h₆, h₇⟩ := (hq (γ y)).2.2.2 a hy
    exact ⟨h₄, h₅, h₆, h₇ k hy'⟩
  obtain ⟨hz, _, hf, hd', _⟩ := H.self_of_nhds
  have hne : 0 < q (γ x) := (mul_pos hδ (pow_pos hx K)).trans_le (hq (γ x)).2.1
  have he : ∀ᶠ y in 𝓝 x, ∀ r l, f r l y * d k y = f r k y * d l y := by
    filter_upwards [H] with y hy
    intro r l
    rw [hy.2.2.2.1, mul_one, hy.2.2.2.2]
  have hF (r l) : ContDiffAt ℂ 2 (f r l) x :=
    (native_disc_pole_charts 𝒜 (p ≫ i) v hv ha (m ∘ γ) (fun y => ε (γ y)) x a hZ
      (Away.isLocalizationElem (hv a) (hg r l))).of_le (by simp)
  obtain ⟨h₄, h₅, _, h₆⟩ := hu d z f x k P A₁ (q ∘ γ) h C (R (γ x))
    (fun l => (hW.2.2 l).of_le (by simp)) (fun r => (hZ.2.2 r).of_le (by simp)) hF
    (hd'.symm ▸ one_ne_zero) ⟨a, hz⟩ (hf.mp hne) he hC ⟨hx, (hR (γ x)).2⟩
    (hq (γ x)).2.1 (hq (γ x)).1.2 (H.mono fun _ hy => hy.2.1) h₁ h₂ h₃
  exact ⟨h₄, h₅, h₆⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_resolution_pole))

end DifferentialGeometry.PDE.RicciFlow
end
