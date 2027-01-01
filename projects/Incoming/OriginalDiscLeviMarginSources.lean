/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLeviMargin
import OriginalDiscLeviInjectionSources

/-! # Uniform comparison on the projective immersion charts -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

open Set Filter
open scoped _root_.Topology ContDiff

/-- A single finite refinement both supplies the uniform
reference comparison and carries the immersion atlas. -/
def nativeDiscUniformProjectiveContract : Prop :=
  ∀ {M : Scheme.{u}} (i : M ⟶ Proj 𝒜) {β : Type*} [Fintype β]
    (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1),
    ∀ {X E : Type*} [TopologicalSpace X] [CompactSpace X]
      [NormedAddCommGroup E] [NormedSpace ℂ E]
      [FiniteDimensional ℂ E] (m : X → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ)
      [∀ y, IsLocalHom (ε y)] (T : X → OpenPartialHomeomorph X E)
      (U : X → Set E) (k : X → β) (h : X → E → E →L[ℝ] E →L[ℝ] ℝ),
      (∀ p, ContinuousOn (h p) (U p) ∧ ∀ z ∈ U p, ∀ w, w ≠ 0 → 0 < h p z w w) →
      (∀ p, p ∈ (T p).source ∧ IsOpen (U p) ∧ U p ⊆ (T p).target ∧ T p p ∈ U p) →
      (∀ p q, ∀ x ∈ (T p).source, x ∈ (T q).source →
        DifferentiableAt ℂ (T q ∘ (T p).symm) (T p x)) →
      (∀ p, ∀ z ∈ U p, nativeDiscRegularPatch 𝒜 i v hv (m ∘ (T p).symm)
        (fun y => ε ((T p).symm y)) z (k p)) →
      let W := fun p z j => nativeDiscPatchEval 𝒜 i (m ∘ (T p).symm)
        (fun y => ε ((T p).symm y)) (v (k p))
        (Away.isLocalizationElem (hv (k p)) (hv j)) z
      (∀ p, ∀ w, w ≠ 0 →
        0 < nativeDiscLevi (fun z => Real.log (∑ j, ‖W p z j‖ ^ 2)) (T p p) w) →
      ∃ (j : X → X) (V : X → Set E) (c : ℝ), (Set.range j).Finite ∧ 0 < c ∧
        (∀ x, V x ⊆ U (j x)) ∧ nativeDiscImmersionAtlas (T ∘ j) V (W ∘ j) (k ∘ j) ∧
        ∀ x, ∀ z ∈ V x, ∀ w, c * h (j x) z w w ≤
          nativeDiscLevi (fun y => Real.log (∑ l, ‖W (j x) y l‖ ^ 2)) z w

/-- Reuse the degree-one evaluations under refinement. The
new centers inherit strict positivity from the uniform bound
against the original positive reference metric. -/
theorem native_disc_uniform_projective : nativeDiscUniformProjectiveContract 𝒜 := by
  intro M i β _ v hv X E _ _ _ _ _ m ε _ T U k h hh ht hd hr W hp
  let f := fun p z => Real.log (∑ j, ‖W p z j‖ ^ 2)
  have hf (p) : ContDiffOn ℝ 2 (f p) (U p) := by
    obtain ⟨_, hn, _⟩ := native_disc_regular_lifts 𝒜 i v hv (m ∘ (T p).symm)
      (fun y => ε ((T p).symm y)) (U p) (k p) (ht p).2.1 (hr p)
    intro z hz
    have ha (j) : ContDiffAt ℂ 2 (fun y => W p y j) z :=
      ((hr p z hz).2.2 j).of_le (by simp)
    exact (native_disc_log_sum (fun j y => W p y j) z ha
      ⟨k p, fun H => one_ne_zero ((hn z hz).symm.trans H)⟩).1.contDiffWithinAt
  obtain ⟨j, V, c, hj, hc, hs⟩ :=
    native_disc_levi_margin T U f h ht (fun p => ⟨(hh p).1, hf p, hp p⟩)
  have hsub := fun x => (hs x).2.2.1
  have hm := fun x => (hs x).2.2.2.2
  refine ⟨j, V, c, hj, hc, hsub, ?_, hm⟩
  apply native_disc_projective_immersion 𝒜 i v hv m ε (T ∘ j) V (k ∘ j)
  · exact fun p => ⟨(hs p).1, (hs p).2.1, (hsub p).trans (ht _).2.2.1, (hs p).2.2.2.1⟩
  · exact fun p q => hd (j p) (j q)
  · exact fun p z hz => hr (j p) z (hsub p hz)
  · intro p w hw
    have hz := (hs p).2.2.2.1
    exact (mul_pos hc ((hh _).2 _ (hsub p hz) w hw)).trans_le (hm p _ hz w)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_uniform_projective))

end DifferentialGeometry.PDE.RicciFlow
end
