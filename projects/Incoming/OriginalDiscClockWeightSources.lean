/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockWeight
import OriginalDiscClockPoleSources

/-! # Logarithmic pole on the precise isomorphism open -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

open Filter
open scoped _root_.Topology ContDiff

/-- Prescribe the cost against the source projective form.
The scheme open is recovered before restricting any chart.
No additional divisor data or model chart is required. -/
def nativeDiscIsoWeightContract : Prop :=
  ∀ {τ : Type*} {B : Type u} [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    (ℬ : ℕ → τ) [GradedRing ℬ] {β ι : Type*} [Fintype β] [Fintype ι]
    (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1) (w : ι → B) (_hw : ∀ j, w j ∈ ℬ 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ → Algebra.adjoin (ℬ 0) (Set.range w) = ⊤ →
    ∀ {M X : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
      (p : M ⟶ X) (i : X ⟶ Proj 𝒜) [IsClosedImmersion i] (_j : M ⟶ Proj ℬ),
    ∀ {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] (m : Y → M)
      (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)],
      nativeDiscLocalValues m ε →
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E],
      ∃ q : Y → ℝ, Continuous q ∧
        (∀ y, q y ∈ Set.Icc (0 : ℝ) 1 ∧
          (0 < q y ↔ ∃ O : X.Opens, p (m y) ∈ O ∧ IsIso (p ∣_ O))) ∧
        ∀ c : ℝ, 0 < c → ∃ κ : ℝ, 0 < κ ∧
          let l := fun y => κ * Real.log (q y)
          (∀ s : ℝ, IsCompact {y | 0 < q y ∧ s ≤ l y}) ∧
          (∀ y, 0 < q y → l y ≤ 0) ∧
          ∀ (γ : E → Y) (x : E) (a : β), 0 < q (γ x) →
            nativeDiscRegularPatch 𝒜 (p ≫ i) v hv (m ∘ γ) (fun z => ε (γ z)) x a →
            let Z := nativeDiscPatchEval 𝒜 (p ≫ i) (m ∘ γ) (fun z => ε (γ z)) (v a)
            let t := fun y => ∑ b, ‖Z (Away.isLocalizationElem (hv a) (hv b)) y‖ ^ 2
            ContDiffAt ℝ ∞ (l ∘ γ) x ∧
              ∀ w, 0 ≤ c * nativeDiscLevi (Real.log ∘ t) x w + nativeDiscLevi (l ∘ γ) x w

/-- Recover the entire positive locus before using the
local holomorphic family in a source chart. -/
theorem native_disc_iso_weight : nativeDiscIsoWeightContract 𝒜 := by
  intro τ B _ _ _ ℬ _ β ι _ _ v hv w hw ha hb M X _ p i _ j Y _ _ m ε _ hm E _ _
  obtain ⟨L, hl, N, hn, g, hg, he, _⟩ :=
    native_disc_inverse_value 𝒜 ℬ v hv w hw ha hb p i j
  obtain ⟨q, C, hC, hc, hq⟩ := native_disc_normalized_rows 𝒜 (p ≫ i) v hv ha hn g hg m ε hm
  refine ⟨q, hc, fun y => ⟨(hq y).1, (hq y).2.1.trans (he (p (m y))).symm⟩, ?_⟩
  intro c hcp
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
  let κ := c / (N : ℝ)
  have hκ : 0 < κ := div_pos hcp hn'
  refine ⟨κ, hκ, (native_disc_log_levels q κ hc hκ).1, fun y hy =>
    mul_nonpos_of_nonneg_of_nonpos hκ.le (Real.log_nonpos hy.le (hq y).1.2), ?_⟩
  intro γ x a hp hZ Z t
  have hd := native_disc_smooth_weight 𝒜 (p ≫ i) v hv ha g hg (m ∘ γ) (fun z => ε (γ z))
    x a (q ∘ γ) C hC hZ (fun y hy => ((hq (γ y)).2.2 a hy).2)
  refine ⟨hd.2 hp κ, ?_⟩
  let z := fun k => Z (Away.isLocalizationElem (hv a) (hv k))
  let F := fun ri : L × ι => Z (Away.isLocalizationElem (hv a) (hg ri.1 ri.2))
  have hF (ri) : ContDiffAt ℂ 2 (F ri) x :=
    (native_disc_pole_charts 𝒜 (p ≫ i) v hv ha (m ∘ γ) (fun y => ε (γ y)) x a hZ
      (Away.isLocalizationElem (hv a) (hg ri.1 ri.2))).of_le (by simp)
  obtain ⟨r, k, hk⟩ := (hq (γ x)).2.1.mp hp
  have hx := hZ.1.self_of_nhds
  have hf : F (r, k) x ≠ 0 := by
    simp only [F, Z, nativeDiscPatchEval, dite_eq_left hx]
    exact (native_disc_row_value 𝒜 (p ≫ i) (m (γ x)) (ε (γ x)) (hv a) hx (hg r k) hn).1.mpr hk
  have hz : z a x ≠ 0 := by
    simp only [z, Z, nativeDiscPatchEval, dite_eq_left hx]
    exact (native_disc_row_value 𝒜 (p ≫ i) (m (γ x)) (ε (γ x)) (hv a) hx
      (hv a) Nat.one_pos).1.mpr hx
  apply native_disc_clock_weight F z x (q ∘ γ) N C c hn hC hcp hF
    (fun l => (hZ.2.2 l).of_le (by simp)) ⟨(r, k), hf⟩ ⟨a, hz⟩
  filter_upwards [hZ.1] with y hy
  simp only [F, z, Z, nativeDiscPatchEval, dite_eq_left hy, Fintype.sum_prod_type]
  exact ((hq (γ y)).2.2 a hy).2

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_iso_weight))

end DifferentialGeometry.PDE.RicciFlow
end
