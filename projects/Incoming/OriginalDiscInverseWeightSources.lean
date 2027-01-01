/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscInverseWeight
import OriginalDiscProjNormSources

/-! # Quantitative pole weight from the actual inverse family -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

open Filter
open scoped _root_.Topology

/-- From the local divisor equations, construct one weight
with exact support, a global power bound and the projective
direction formulas for all charts. -/
def nativeDiscPoleWeightContract : Prop :=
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
      ∃ (L : Type u) (_ : Fintype L) (N : ℕ) (_ : 0 < N) (g : L → ι → A)
        (hg : ∀ r l, g r l ∈ 𝒜 N) (q : Y → ℝ) (C : ℝ) (K : ℕ) (δ : ℝ),
        0 < C ∧ 0 < K ∧ 0 < δ ∧ Continuous q ∧
        ∀ y, q y ∈ Set.Icc (0 : ℝ) 1 ∧ δ * R y ^ K ≤ q y ∧
          (0 < q y ↔ ∃ O : X.Opens, p (m y) ∈ O ∧ IsIso (p ∣_ O)) ∧
          ∀ (b : β) (h : i (p (m y)) ∈ Proj.basicOpen 𝒜 (v b)),
            let F := fun r l => nativeDiscProjValue 𝒜 (p ≫ i) (m y) (ε y) (hv b) h (hg r l)
            let z := fun t => nativeDiscProjValue 𝒜 (p ≫ i) (m y) (ε y) (hv b) h (hv t)
            z b ≠ 0 ∧ q y = (∑ r, ∑ l, ‖F r l‖ ^ 2) / (C * (∑ t, ‖z t‖ ^ 2) ^ N) ∧
            (0 < q y ↔ ∃ r l, F r l ≠ 0) ∧
            ∀ (k : ι) (hk : j (m y) ∈ Proj.basicOpen ℬ (w k)),
              let W := fun l => nativeDiscProjValue ℬ j (m y) (ε y) (hw k) hk (hw l)
              W k = 1 ∧ ∀ r l, F r l = F r k * W l

/-- The same polynomial family gives the direction on every
active chart and the power bound at every point of the carrier. -/
theorem native_disc_pole_weight : nativeDiscPoleWeightContract 𝒜 := by
  intro τ B _ _ _ ℬ _ β ι _ _ v hv w hw ha hb M X _ p i _ j Y _ _ m ε _ R hm hR hr
  obtain ⟨L, hl, N, hn, g, hg, he, ht⟩ :=
    native_disc_inverse_value 𝒜 ℬ v hv w hw ha hb p i j
  obtain ⟨q, C, hC, hc, hq⟩ := native_disc_normalized_rows 𝒜 (p ≫ i) v hv ha hn g hg m ε hm
  have hp : ∃ (K : ℕ) (_ : 0 < K) (δ : ℝ), 0 < δ ∧ ∀ y, δ * R y ^ K ≤ q y := by
    apply native_disc_projective_bound 𝒜 p i hn g hg he R q hR (fun y => (hq y).1.1)
    intro y
    obtain ⟨b, U, hu, h, e, u, hy, hu', hh, hi⟩ := hr y
    obtain ⟨E, hE, hx⟩ := hm.2 U y hy
    obtain ⟨W, hW, hw'⟩ := native_disc_inverse_weight 𝒜 (p ≫ i) v hv g hg m ε q C hC b U h
      E y hE hx (fun x => (hq x).2.2 b)
    refine ⟨v b, hv b, U, hu, h, e, E, u, W, hh, hE, hu', hW, ?_⟩
    filter_upwards [hi, hm.1.continuousAt.eventually (U.isOpen.mem_nhds hy)] with x h₁ h₂
    refine ⟨(h₁ h₂).1, ?_, hw' x h₂⟩
    rw [hx x h₂ e]
    exact (h₁ h₂).2
  obtain ⟨K, hK, δ, hδ, hlb⟩ := hp
  refine ⟨L, hl, N, hn, g, hg, q, C, K, δ, hC, hK, hδ, hc, ?_⟩
  intro y
  obtain ⟨hy, ho, hf⟩ := hq y
  refine ⟨hy, hlb y, ho.trans (he (p (m y))).symm, ?_⟩
  intro b h F z
  refine ⟨(native_disc_row_value 𝒜 (p ≫ i) (m y) (ε y) (hv b) h (hv b) Nat.one_pos).1.mpr h,
    (hf b h).2, ?_, ?_⟩
  · exact ho.trans (exists_congr fun r => exists_congr fun l =>
      (native_disc_row_value 𝒜 (p ≫ i) (m y) (ε y) (hv b) h (hg r l) hn).1.symm)
  exact fun k hk => (ht (m y) (ε y) b h k hk).2

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_pole_weight))

end DifferentialGeometry.PDE.RicciFlow
end
