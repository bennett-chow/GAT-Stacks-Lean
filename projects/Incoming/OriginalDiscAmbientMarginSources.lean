/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscAmbientMargin
import OriginalDiscLeviMarginSources

/-! # Uniform comparison for the original ambient background -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

open Set Filter
open scoped _root_.Topology ContDiff

/-- Compare the pulled back ambient background with the
projective form of the original ratios on one finite refinement.
Allow local potentials differing by a pluriharmonic function. -/
def nativeDiscOriginalAmbientContract : Prop :=
  ∀ {M : Scheme.{u}} (i : M ⟶ Proj 𝒜) {β : Type*} [Fintype β]
    (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1),
    ∀ {X E : Type*} [TopologicalSpace X] [CompactSpace X]
      [NormedAddCommGroup E] [NormedSpace ℂ E]
      [FiniteDimensional ℂ E] (m : X → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ)
      [∀ y, IsLocalHom (ε y)] (T : X → OpenPartialHomeomorph X E)
      (U : X → Set E) (k : X → β)
      (P : X → (β → ℂ) → ℝ) (A₀ : X → E → ℝ),
      (∀ p, p ∈ (T p).source ∧ IsOpen (U p) ∧ U p ⊆ (T p).target ∧ T p p ∈ U p) →
      (∀ p q, ∀ x ∈ (T p).source, x ∈ (T q).source →
        DifferentiableAt ℂ (T q ∘ (T p).symm) (T p x)) →
      (∀ p, ∀ z ∈ U p, nativeDiscRegularPatch 𝒜 i v hv (m ∘ (T p).symm)
        (fun y => ε ((T p).symm y)) z (k p)) →
      let Z := fun p z j => nativeDiscPatchEval 𝒜 i (m ∘ (T p).symm)
        (fun y => ε ((T p).symm y)) (v (k p))
        (Away.isLocalizationElem (hv (k p)) (hv j)) z
      (∀ p, ∀ z ∈ U p, ContDiffAt ℝ 2 (P p) (Z p z) ∧
        ∀ w, nativeDiscLevi (P p ∘ Z p) z w = nativeDiscLevi (A₀ p) z w) →
      (∀ p, ∀ w, w (k p) = 0 → w ≠ 0 → 0 < nativeDiscLevi (P p) (Z p (T p p)) w) →
      ∃ (j : X → X) (V : X → Set E) (c : ℝ), (Set.range j).Finite ∧ 0 < c ∧
        ∀ x, x ∈ (T (j x)).source ∧ IsOpen (V x) ∧ V x ⊆ U (j x) ∧ T (j x) x ∈ V x ∧
        ∀ z ∈ V x, ∀ w, c * nativeDiscLevi (fun y => Real.log (∑ l, ‖Z (j x) y l‖ ^ 2)) z w ≤
          nativeDiscLevi (A₀ (j x)) z w

/-- Restrict the original charts once. The ambient
comparison holds over the exceptional points as well. -/
theorem native_disc_original_ambient : nativeDiscOriginalAmbientContract 𝒜 := by
  intro M i β _ v hv X E _ _ _ _ _ m ε _ T U k P A₀ hu _ hr Z hp ht
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  have h (p : X) := native_disc_regular_lifts 𝒜 i v hv (m ∘ (T p).symm)
    (fun y => ε ((T p).symm y)) (U p) (k p) (hu p).2.1 (hr p)
  choose W r hw hx hs hpos he using fun p =>
    native_disc_ambient_margin (Z p) (k p) (P p) (U p) (T p p) (hu p).2.1 (hu p).2.2.2
      (h p).1 (h p).2.1 (fun z hz => (hp p z hz).1) (ht p)
  obtain ⟨J, K, hk, hf⟩ := native_disc_cores T W fun p => ⟨(hu p).1, hw p, hx p⟩
  choose j hj hm using hf
  have hfin : (range j).Finite := J.finite_toSet.subset (range_subset_iff.mpr hj)
  obtain ⟨c, hc, hle⟩ := (hfin.image r).isCompact.exists_forall_le' continuousOn_id
    (a := (0 : ℝ)) (by rintro _ ⟨p, _, rfl⟩; exact hpos p)
  refine ⟨j, W ∘ j, c, hfin, hc, fun x => ?_⟩
  refine ⟨(hm x).1, hw _, hs _, (hk _).2 (hm x).2, ?_⟩
  intro z hz w
  rw [← (hp _ _ (hs _ hz)).2]
  exact he _ c ⟨hc, hle _ (mem_image_of_mem r (mem_range_self x))⟩ _ hz w

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_original_ambient))

end DifferentialGeometry.PDE.RicciFlow
end
