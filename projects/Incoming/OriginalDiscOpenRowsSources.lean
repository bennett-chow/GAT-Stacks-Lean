/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscOpenRows
import OriginalDiscClockRestrictionSources

/-! # An exact logarithmic weight for a prescribed algebraic open -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

open Filter
open scoped _root_.Topology ContDiff

/-- A continuous weight positive exactly on the chosen open.
Its logarithm has a prescribed projective Levi cost on every
actual regular patch, with one coefficient across the patches. -/
def nativeDiscOpenWeightContract : Prop :=
  ∀ {M : Scheme.{u}} (i : M ⟶ Proj 𝒜) [IsClosedImmersion i] (O : M.Opens),
    IsCompact (O : Set M) →
    ∀ {β : Type*} [Fintype β] (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1),
      Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
    ∀ {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] (m : Y → M)
      (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)],
      nativeDiscLocalValues m ε →
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E],
      ∃ q : Y → ℝ, Continuous q ∧
        (∀ y, q y ∈ Set.Icc (0 : ℝ) 1 ∧
          (0 < q y ↔ m y ∈ O)) ∧
        ∀ c : ℝ, 0 < c → ∃ κ : ℝ, 0 < κ ∧
          let l := fun y => κ * Real.log (q y)
          (∀ s : ℝ, IsCompact {y | 0 < q y ∧ s ≤ l y}) ∧
          (∀ y, 0 < q y → l y ≤ 0) ∧
          ∀ (γ : E → Y) (x : E) (a : β), 0 < q (γ x) →
            nativeDiscRegularPatch 𝒜 i v hv (m ∘ γ) (fun z => ε (γ z)) x a →
            let Z := nativeDiscPatchEval 𝒜 i (m ∘ γ) (fun z => ε (γ z)) (v a)
            let t := fun y => ∑ b, ‖Z (Away.isLocalizationElem (hv a) (hv b)) y‖ ^ 2
            ContDiffAt ℝ ∞ (l ∘ γ) x ∧
              ∀ w, 0 ≤ c * nativeDiscLevi (Real.log ∘ t) x w + nativeDiscLevi (l ∘ γ) x w

/-- Extend each section in one degree, retaining its exact
principal locus. Positivity of the resulting sum detects the
chosen open, including at points of chart overlaps. -/
theorem native_disc_open_weight : nativeDiscOpenWeightContract 𝒜 := by
  intro M i _ O hO β _ v hv ha Y _ _ m ε _ hm E _ _
  obtain ⟨L, hl, a, d, hd⟩ := native_disc_open_rows 𝒜 i O hO v hv ha
  obtain ⟨N, hn, g, hg, he⟩ := native_disc_homogeneous_rows 𝒜 i
    (fun r => v (a r)) (fun r => hv (a r)) (fun r (_ : Unit) => d r)
  have hopen (t : M) : t ∈ O ↔ ∃ r k, i t ∈ Proj.basicOpen 𝒜 (g r k) := by
    rw [hd]
    constructor
    · rintro ⟨r, hr⟩
      refine ⟨r, (), ?_⟩
      change t ∈ i ⁻¹ᵁ Proj.basicOpen 𝒜 (g r ())
      rwa [(he r ()).2.2]
    · rintro ⟨r, k, hr⟩
      change t ∈ i ⁻¹ᵁ Proj.basicOpen 𝒜 (g r k) at hr
      rw [(he r k).2.2] at hr
      exact ⟨r, hr⟩
  obtain ⟨q, C, hC, hc, hq⟩ := native_disc_normalized_rows 𝒜 i v hv ha hn g hg m ε hm
  refine ⟨q, hc, fun y => ⟨(hq y).1, (hq y).2.1.trans (hopen (m y)).symm⟩, ?_⟩
  intro c hcp
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
  let κ := c / (N : ℝ)
  have hκ : 0 < κ := div_pos hcp hn'
  refine ⟨κ, hκ, (native_disc_log_levels q κ hc hκ).1, fun y hy =>
    mul_nonpos_of_nonneg_of_nonpos hκ.le (Real.log_nonpos hy.le (hq y).1.2), ?_⟩
  intro γ x a hp hZ Z t
  have hd := native_disc_smooth_weight 𝒜 i v hv ha g hg (m ∘ γ) (fun z => ε (γ z))
    x a (q ∘ γ) C hC hZ (fun y hy => ((hq (γ y)).2.2 a hy).2)
  refine ⟨hd.2 hp κ, ?_⟩
  let z := fun k => Z (Away.isLocalizationElem (hv a) (hv k))
  let F := fun ri : L × Unit => Z (Away.isLocalizationElem (hv a) (hg ri.1 ri.2))
  have hF (ri) : ContDiffAt ℂ 2 (F ri) x :=
    (native_disc_pole_charts 𝒜 i v hv ha (m ∘ γ) (fun y => ε (γ y)) x a hZ
      (Away.isLocalizationElem (hv a) (hg ri.1 ri.2))).of_le (by simp)
  obtain ⟨r, k, hk⟩ := (hq (γ x)).2.1.mp hp
  have hx := hZ.1.self_of_nhds
  have hf : F (r, k) x ≠ 0 := by
    simp only [F, Z, nativeDiscPatchEval, dite_eq_left hx]
    exact (native_disc_row_value 𝒜 i (m (γ x)) (ε (γ x)) (hv a) hx (hg r k) hn).1.mpr hk
  have hz : z a x ≠ 0 := by
    simp only [z, Z, nativeDiscPatchEval, dite_eq_left hx]
    exact (native_disc_row_value 𝒜 i (m (γ x)) (ε (γ x)) (hv a) hx
      (hv a) Nat.one_pos).1.mpr hx
  apply native_disc_clock_weight F z x (q ∘ γ) N C c hn hC hcp hF
    (fun l => (hZ.2.2 l).of_le (by simp)) ⟨(r, k), hf⟩ ⟨a, hz⟩
  filter_upwards [hZ.1] with y hy
  simp only [F, z, Z, nativeDiscPatchEval, dite_eq_left hy, Fintype.sum_prod_type]
  exact ((hq (γ y)).2.2 a hy).2

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_open_weight))

end DifferentialGeometry.PDE.RicciFlow
end
