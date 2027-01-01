/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscRegularCoordinates

/-! # The original open and the product of the divisor equations -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

open Filter
open scoped _root_.Topology ContDiff

/-- Recover the open locus on complex points, and on an
affine neighborhood combine the component sections into one
equation with its exact norm and scheme nonvanishing test. -/
def nativeDiscDivisorLocusContract : Prop :=
  ∀ {β : Type*} (v : β → A) (_ : ∀ b, v b ∈ 𝒜 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
    ∀ {M X : Scheme.{u}} (p₀ : M ⟶ X) (i : X ⟶ Proj 𝒜)
      {Y : Type*} [TopologicalSpace Y] (m : Y → M)
      (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)]
      {δ : Type*} [Fintype δ] (r : Y → δ → ℝ) (Ω : TopologicalSpace.Opens Y)
      (D : δ → M.Opens), Continuous m →
      (∀ t : M, (∀ l, t ∈ D l) ↔ ∃ O : X.Opens, p₀ t ∈ O ∧ IsIso (p₀ ∣_ O)) →
      (∀ y, y ∈ Ω ↔ ∃ O : X.Opens, p₀ (m y) ∈ O ∧ IsIso (p₀ ∣_ O)) →
      (∀ y l, r y l ≤ 1) →
      (∀ y l, ∃ (V : M.Opens) (s : Γ(M, V)) (u : Y → ℝ),
        m y ∈ V ∧ ContinuousAt u y ∧ 0 < u y ∧
        (∀ t ∈ V, t ∈ D l ↔ t ∈ M.basicOpen s) ∧
        ∀ᶠ x in 𝓝 y, ∀ hx : m x ∈ V,
          r x l = u x * ‖ε x (M.presheaf.germ V (m x) hx s)‖ ^ 2) →
      (∀ y l, r y l ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ y, y ∈ Ω ↔ 0 < ∏ l, r y l) ∧
      ∀ y, ∃ (b : β) (U : M.Opens) (_ : IsAffineOpen U)
        (_ : U ≤ (p₀ ≫ i) ⁻¹ᵁ Proj.basicOpen 𝒜 (v b)) (e : Γ(M, U)) (u : Y → ℝ),
        m y ∈ U ∧ ContinuousAt u y ∧
        (∀ t : M, t ∈ M.basicOpen e → ∃ O : X.Opens, p₀ t ∈ O ∧ IsIso (p₀ ∣_ O)) ∧
        ∀ᶠ x in 𝓝 y, ∀ hx : m x ∈ U, 0 ≤ u x ∧
          (∏ l, r x l) = u x * ‖ε x (M.presheaf.germ U (m x) hx e)‖ ^ 2

/-- Restrict all component equations to one affine neighborhood.
The unit test upstairs applies at arbitrary scheme points. -/
theorem native_disc_divisor_locus : nativeDiscDivisorLocusContract 𝒜 := by
  intro β v hv hgen M X p₀ i Y _ m ε _ δ _ r Ω D _ hD hΩ hcap hlocal
  have hr (y) (l) : 0 ≤ r y l ∧ (0 < r y l ↔ m y ∈ D l) := by
    obtain ⟨V, s, u, hy, _, hu, he, hf⟩ := hlocal y l
    rw [hf.self_of_nhds hy, he _ hy, M.mem_basicOpen s _ hy,
      ← isUnit_map_iff (ε y), isUnit_iff_ne_zero]
    exact ⟨mul_nonneg hu.le (sq_nonneg _), fun h hz => by simp [hz] at h,
      fun h => mul_pos hu (pow_pos (norm_pos_iff.mpr h) 2)⟩
  refine ⟨fun y l => ⟨(hr y l).1, hcap y l⟩, ?_, ?_⟩
  · intro y
    rw [hΩ, ← hD]
    refine ⟨fun h => Finset.prod_pos fun l _ => (hr y l).2.mpr (h l), ?_⟩
    intro h l
    exact (hr y l).2.mp (lt_of_le_of_ne (hr y l).1
      ((Finset.prod_ne_zero_iff (f := r y)).mp h.ne' l (Finset.mem_univ l)).symm)
  intro y
  choose V s u hy hcont hpos he hf using hlocal y
  obtain ⟨b,hb⟩ := (native_disc_proj_cover 𝒜 v hv hgen).1 ((p₀ ≫ i) (m y))
  let W : M.Opens := ⟨⋂ l, (V l : Set M), isOpen_iInter_of_finite fun l => (V l).isOpen⟩
  have hw : m y ∈ W ⊓ (p₀ ≫ i) ⁻¹ᵁ Proj.basicOpen 𝒜 (v b) :=
    ⟨Set.mem_iInter.mpr hy, hb⟩
  obtain ⟨U, hU, hym, hsub⟩ := exists_isAffineOpen_mem_and_subset hw
  have e (l) : U ≤ V l := fun _ hx =>
    Set.mem_iInter.mp (show _ ∈ ⋂ j, (V j : Set M) from (hsub hx).1) l
  let g := fun l => M.presheaf.map (homOfLE (e l)).op (s l)
  let a := fun x => ∏ l, u l x
  have ha : ContinuousAt a y := tendsto_finsetProd _ fun l _ => (hcont l).tendsto
  refine ⟨b, U, hU, fun _ hx => (hsub hx).2, ∏ l, g l, a, hym, ha, ?_, ?_⟩
  · intro t ht
    have htu := M.basicOpen_le _ ht
    rw [M.mem_basicOpen _ t htu, map_prod, IsUnit.prod_univ_iff] at ht
    apply (hD t).mp
    intro l
    rw [he l t (e l htu), M.mem_basicOpen _ _ (e l htu)]
    simpa only [g, M.presheaf.germ_res_apply] using ht l
  have hp : 0 < a y := Finset.prod_pos fun l _ => hpos l
  filter_upwards [eventually_all.mpr hf, ha.eventually (lt_mem_nhds hp)] with x hx hx'
  intro hu
  refine ⟨hx'.le, ?_⟩
  simp only [a, map_prod, g, M.presheaf.germ_res_apply, norm_prod, ← Finset.prod_pow,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun l _ => hx l (e l hu)

end DifferentialGeometry.PDE.RicciFlow
end
