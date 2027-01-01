/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscProjNorm
import OriginalDiscRowValueSources

/-! # A single continuous projective weight on the given carrier -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- The same normalizing constant works over the entire
ordinary compact space and in every coordinate chart. -/
def nativeDiscNormalizedRowsContract : Prop :=
  ∀ {M : Scheme.{u}} (i : M ⟶ Proj 𝒜) {β L ι : Type*}
    [Fintype β] [Fintype L] [Fintype ι] (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
    ∀ {N : ℕ}, 0 < N → ∀ (g : L → ι → A) (hg : ∀ r j, g r j ∈ 𝒜 N)
      {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] (m : Y → M)
      (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)],
      nativeDiscLocalValues m ε →
      ∃ (q : Y → ℝ) (C : ℝ), 0 < C ∧ Continuous q ∧
        ∀ y, q y ∈ Set.Icc (0 : ℝ) 1 ∧ (0 < q y ↔ ∃ r j, i (m y) ∈ Proj.basicOpen 𝒜 (g r j)) ∧
        ∀ (b : β) (h : i (m y) ∈ Proj.basicOpen 𝒜 (v b)),
          let F := fun r j => nativeDiscProjValue 𝒜 i (m y) (ε y) (hv b) h (hg r j)
          let z := fun k => nativeDiscProjValue 𝒜 i (m y) (ε y) (hv b) h (hv k)
          0 < ∑ k, ‖z k‖ ^ 2 ∧ q y = (∑ r, ∑ j, ‖F r j‖ ^ 2) / (C * (∑ k, ‖z k‖ ^ 2) ^ N)

open Filter

/-- Work on just one open neighborhood for continuity.
Then bound the intrinsic quantity on the given compact space. -/
theorem native_disc_normalized_rows : nativeDiscNormalizedRowsContract 𝒜 := by
  intro M i β L ι _ _ _ v hv ha N hn g hg Y _ _ m ε _ hm
  choose Q hQ using fun y => native_disc_proj_norm 𝒜 i v hv ha hn g hg (m y) (ε y)
  have hc : Continuous Q := by
    apply continuous_iff_continuousAt.mpr
    intro y
    obtain ⟨b, hb⟩ := (native_disc_proj_cover 𝒜 v hv ha).1 (i (m y))
    let U := i ⁻¹ᵁ Proj.basicOpen 𝒜 (v b)
    obtain ⟨E, he, hr⟩ := hm.2 U y hb
    let F := fun r j => i.app (Proj.basicOpen 𝒜 (v b))
      (Proj.awayToSection 𝒜 (v b) (Away.isLocalizationElem (hv b) (hg r j)))
    let z := fun k => i.app (Proj.basicOpen 𝒜 (v b))
      (Proj.awayToSection 𝒜 (v b) (Away.isLocalizationElem (hv b) (hv k)))
    let s := fun x => ∑ r, ∑ j, ‖E x (F r j)‖ ^ 2
    let t := fun x => ∑ k, ‖E x (z k)‖ ^ 2
    have hs : ContinuousAt s y :=
      tendsto_finsetSum _ fun r _ =>
        tendsto_finsetSum _ fun j _ => ((he (F r j)).norm.pow 2).tendsto
    have ht : ContinuousAt t y :=
      tendsto_finsetSum _ fun k _ => ((he (z k)).norm.pow 2).tendsto
    have heq (x) (hx : m x ∈ U) : 0 < t x ∧ Q x = s x / t x ^ N := by
      simp only [t, s, hr x hx]
      exact (hQ x).2.2 b hx
    apply (hs.div (ht.pow N) (pow_pos (heq y hb).1 N).ne').congr_of_eventuallyEq
    filter_upwards [hm.1.continuousAt.eventually (U.isOpen.mem_nhds hb)] with x hx
    exact (heq x hx).2
  obtain ⟨D, hD⟩ := (isCompact_range hc).bddAbove
  let C := |D| + 1
  have hC : 0 < C := by unfold C; positivity
  refine ⟨fun y => Q y / C, C, hC, hc.div_const C, ?_⟩
  intro y
  obtain ⟨hy, hp, he⟩ := hQ y
  have hle : Q y ≤ C :=
    (hD (Set.mem_range_self y)).trans ((le_abs_self D).trans (lt_add_one _).le)
  refine ⟨⟨div_nonneg hy hC.le, (div_le_one hC).mpr hle⟩, ?_, ?_⟩
  · rw [lt_div_iff₀ hC, zero_mul, hp]
  intro b hb F z
  refine ⟨(he b hb).1, ?_⟩
  change Q y / C = _
  rw [(he b hb).2, div_div, mul_comm _ C]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_normalized_rows))

end DifferentialGeometry.PDE.RicciFlow
end
