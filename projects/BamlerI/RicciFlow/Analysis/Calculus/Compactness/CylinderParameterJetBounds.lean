/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.Compactness.ProductMixedToFullJetBounds
import RicciFlow.Analysis.Calculus.Compactness.MixedToFullJetBounds

/-! # Joint jet bounds from cylinder estimates with a closed parameter factor -/
set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff NNReal
namespace RicciFlow.Analysis.Calculus.Compactness
variable {E P F α : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Cylinder mixed estimates for all parameter jets control every full joint
jet. The parameter set may have a boundary and the original cylinder endpoints
are retained. -/
theorem exists_uniform_full_jet_bound_of_cylinder_parameter_mixed
    {J : Set ℝ} {U : Set E} {T : Set P} {A : Set (ℝ × E)} {Q : Set P}
    (hJ : UniqueDiffOn ℝ J) (haccJ : J ⊆ closure (interior J)) (hU : IsOpen U)
    (hT : UniqueDiffOn ℝ T) (haccT : T ⊆ closure (interior T))
    (hA : A ⊆ J ×ˢ U) (hQ : Q ⊆ T) (f : α → (ℝ × E) × P → F)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) ((J ×ˢ U) ×ˢ T))
    (hbound : ∀ n k m, ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ∀ z ∈ Q, ∀ p ∈ A,
      ‖iteratedFDeriv ℝ m (fun x => iteratedDerivWithin k
        (fun t => iteratedFDerivWithin ℝ n (fun y => f i ((t, x), y)) T z) J p.1) p.2‖ ≤ B)
    (r : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ∀ p ∈ A ×ˢ Q,
      ‖iteratedFDerivWithin ℝ r (f i) ((J ×ˢ U) ×ˢ T) p‖ ≤ B := by
  have hac : J ×ˢ U ⊆ closure (interior (J ×ˢ U)) := by
    rw [interior_prod_eq, hU.interior_eq, closure_prod_eq]
    intro p hp
    exact ⟨haccJ hp.1, subset_closure hp.2⟩
  apply exists_uniform_full_jet_bound_of_product_mixed
    (hJ.prod hU.uniqueDiffOn) hT hac haccT (Set.prod_mono hA hQ) f hf
  intro m n
  let g (i : α × Q) (t : ℝ) (x : E) :=
    iteratedFDerivWithin ℝ n (fun y => f i.1 ((t, x), y)) T i.2.val
  have hg (i : α × Q) : ContDiffOn ℝ ∞ (Function.uncurry (g i)) (J ×ˢ U) :=
    (contDiffOn_iteratedFDerivWithin_right_slice (hJ.prod hU.uniqueDiffOn) hT (hf i.1) n).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun p hp => ⟨hp, hQ i.2.property⟩)
  have hb : ∀ k j, ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ∀ p ∈ A,
      ‖iteratedFDeriv ℝ j (fun x => iteratedDerivWithin k (fun t => g i t x) J p.1) p.2‖ ≤ B := by
    intro k j
    obtain ⟨B, hB, hb⟩ := hbound n k j
    exact ⟨B, hB, fun i p hp => hb i.1 i.2.val i.2.property p hp⟩
  obtain ⟨B, hB, hb⟩ := exists_uniform_full_jet_bound_of_mixed hJ haccJ hU hA g hg hb m
  refine ⟨B, hB, ?_⟩
  intro i p hp
  exact hb (i, ⟨p.2, hp.2⟩) p.1 hp.1

/-- A fixed envelope for all cylinder/parameter mixed derivatives determines a
full joint-jet bound before the particular function is supplied. This form is
useful when the geometric producers range over different manifold types. -/
theorem exists_full_jet_bound_of_cylinder_parameter_envelope
    {J : Set ℝ} {U : Set E} {T : Set P} {A : Set (ℝ × E)} {Q : Set P}
    (hJ : UniqueDiffOn ℝ J) (haccJ : J ⊆ closure (interior J)) (hU : IsOpen U)
    (hT : UniqueDiffOn ℝ T) (haccT : T ⊆ closure (interior T))
    (hA : A ⊆ J ×ˢ U) (hQ : Q ⊆ T) (B : ℕ → ℕ → ℕ → ℝ≥0) (r : ℕ) :
    ∃ C : ℝ≥0, ∀ f : (ℝ × E) × P → F,
      ContDiffOn ℝ ∞ f ((J ×ˢ U) ×ˢ T) →
      (∀ n k m, ∀ z ∈ Q, ∀ p ∈ A,
        ‖iteratedFDeriv ℝ m (fun x => iteratedDerivWithin k
          (fun t => iteratedFDerivWithin ℝ n (fun y => f ((t, x), y)) T z) J p.1) p.2‖ ≤ B n k m) →
      ∀ p ∈ A ×ˢ Q, ‖iteratedFDerivWithin ℝ r f ((J ×ˢ U) ×ˢ T) p‖ ≤ C := by
  let Family := {f : (ℝ × E) × P → F // ContDiffOn ℝ ∞ f ((J ×ˢ U) ×ˢ T) ∧
    ∀ n k m, ∀ z ∈ Q, ∀ p ∈ A,
      ‖iteratedFDeriv ℝ m (fun x => iteratedDerivWithin k
        (fun t => iteratedFDerivWithin ℝ n (fun y => f ((t, x), y)) T z) J p.1) p.2‖ ≤ B n k m}
  obtain ⟨C, hC, hc⟩ := exists_uniform_full_jet_bound_of_cylinder_parameter_mixed
    hJ haccJ hU hT haccT hA hQ (fun i : Family => i.val) (fun i => i.property.1)
    (fun n k m => ⟨B n k m, (B n k m).coe_nonneg,
      fun i z hz p hp => i.property.2 n k m z hz p hp⟩) r
  exact ⟨⟨C, hC⟩, fun f hf hb p hp => hc ⟨f, hf, hb⟩ p hp⟩

end RicciFlow.Analysis.Calculus.Compactness
