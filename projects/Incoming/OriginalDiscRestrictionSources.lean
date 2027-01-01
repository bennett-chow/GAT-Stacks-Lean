/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscRestriction
import OriginalDiscCompactSources

/-! # Uniform lifts from finite ambient charts -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- One uniform inverse family on the positive locus of an
ambient height. The index may vary arbitrarily with the center.
All chart assumptions concern undivided data on the ambient space. -/
def nativeDiscFiniteContract : Prop :=
  ∀ {X E ι : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E] [Finite ι]
    (O : TopologicalSpace.Opens X) (q : X → ℝ) (y : X → E)
    (T : ι → OpenPartialHomeomorph X E) (K U : ι → Set E)
    (u : ι → E → ℝ) (s : ι → E → ℂ) (b : ι → E → E),
    (∀ p, p ∈ O ↔ 0 < q p) → Continuous q → (∀ p, q p ≤ 1) → ContinuousOn y O →
    (∀ i, U i ⊆ (T i).target ∧
      nativeDiscPatch (K i) (U i) (q ∘ (T i).symm) (u i) (s i) (b i) ∧
      ∀ z ∈ U i, 0 < q ((T i).symm z) → s i z • y ((T i).symm z) = b i z) →
    ∃ A M c : ℝ, 0 < A ∧ 0 < M ∧ c ∈ Ioc (0 : ℝ) 1 ∧
    ∀ j : O → ι, (∀ x, (x : X) ∈ (T (j x)).source ∧ T (j x) x ∈ K (j x)) →
      let Y := fun x : O => y x
      let S := fun x : O => (T (j x)).subtypeRestr (s := O) ⟨x⟩
      let R := fun x : O => c * q x ^ 4
      ∃ I : O → E → O, nativeDiscLifts R Y I ∧ ∀ x,
        (∀ w ∈ ball (Y x) (2 * R x), (I x w : X) ∈ (T (j x)).source ∧
          S x (I x w) ∈ U (j x) ∧ S x (I x w) ∈ ball (S x x) (A * q x) ∧
          q x / 2 ≤ q (I x w)) ∧
        AnalyticOnNhd ℂ (S x ∘ I x) (ball (Y x) (2 * R x)) ∧
        ∃ D : E ≃L[ℂ] E, HasFDerivAt (Y ∘ (S x).symm) (D : E →L[ℂ] E) (S x x) ∧
          HasFDerivAt (S x ∘ I x) (D.symm : E →L[ℂ] E) (Y x) ∧
          ‖(D.symm : E →L[ℂ] E)‖ ≤ M / q x

private theorem common_bounds {ι : Type*} [Finite ι] (a H : ι → ℝ) (ha : ∀ i, 0 < a i) :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ i, A ≤ a i ∧ H i ≤ C := by
  obtain ⟨d, hd⟩ := (finite_range fun i => max (1 / a i) (H i)).bddAbove
  have hc : 0 < max 1 d := lt_max_of_lt_left zero_lt_one
  refine ⟨1 / max 1 d, max 1 d, by positivity, hc, ?_⟩
  intro i
  have hi : max (1 / a i) (H i) ≤ max 1 d :=
    (hd (mem_range_self i)).trans (le_max_right _ _)
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hi
  refine ⟨(div_le_iff₀ hc).mpr ?_, h₂⟩
  rw [mul_comm]
  exact (div_le_iff₀ (ha i)).mp h₁

/-- Apply the patch bound at the ambient coordinate of the
center, then restrict. Keep the half-height estimate at every
actual point of the resulting branch. -/
theorem native_disc_finite : nativeDiscFiniteContract := by
  intro X E ι _ _ _ _ _ _ O q y T K U u s b ho hq hq' hy hp
  choose a H h using fun i => native_disc_patch_bounds (K i) (U i) (q ∘ (T i).symm)
    (u i) (s i) (b i) (hp i).2.1
  obtain ⟨A, C, ha, hc, hu⟩ := common_bounds a H (fun i => (h i).1)
  obtain ⟨M, c, hm, hcr, hproj⟩ := native_disc_projection (E := E) A C ha hc
  refine ⟨A, M, c, ha, hm, hcr, ?_⟩
  intro j hj Y S R
  let Q := fun x : O => q x
  have hQ (x : O) : Q x ∈ Ioc (0 : ℝ) 1 := ⟨(ho x).mp x.property, hq' x⟩
  have hloc (x : O) :
      (∀ z ∈ ball (S x x) (A * Q x), z ∈ U (j x) ∧ Q x / 2 ≤ q ((T (j x)).symm z)) ∧
      x ∈ (S x).source ∧ ball (S x x) (A * Q x) ⊆ (S x).target ∧
      nativeDiscSectionData (s (j x)) (b (j x)) (Y ∘ (S x).symm) (S x x) A C (Q x) := by
    let i := j x
    have he : (q ∘ (T i).symm) (T i x) = Q x := by
      rw [Function.comp_apply, (T i).left_inv (hj x).1]
    have h' := (h i).2.2 A C ha (hu i).1 (hu i).2 (T i x) (hj x).2
    rw [he] at h'
    obtain ⟨hr, hs⟩ := h' (hQ x)
    obtain ⟨hx, ht, heq⟩ := native_disc_restriction O q y x (T i) (U i) (s i) (b i) A
      ho (hj x).1 (hQ x).1 (hp i).1 (hp i).2.2 hr
    exact ⟨hr, hx, ht, hs (Y ∘ (S x).symm) heq⟩
  have hY : Continuous Y := continuousOn_iff_continuous_domRestrict.mp hy
  obtain ⟨I, hl, hi⟩ := hproj Q Y S (s ∘ j) (b ∘ j)
    (hq.comp continuous_subtype_val) hQ hY (fun x => (hloc x).2)
  refine ⟨I, hl, ?_⟩
  intro x
  refine ⟨?_, (hi x).2⟩
  intro w hw
  obtain ⟨hx, hball⟩ := (hi x).1 w hw
  have hsrc : (I x w : X) ∈ (T (j x)).source := by
    change I x w ∈ ((T (j x)).subtypeRestr (s := O) ⟨x⟩).source at hx
    rwa [OpenPartialHomeomorph.subtypeRestr_source] at hx
  obtain ⟨hwU, hwQ⟩ := (hloc x).1 _ hball
  refine ⟨hsrc, hwU, hball, ?_⟩
  change Q x / 2 ≤ q ((T (j x)).symm (T (j x) (I x w))) at hwQ
  rwa [(T (j x)).left_inv hsrc] at hwQ

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_finite))

end DifferentialGeometry.PDE.RicciFlow
end
