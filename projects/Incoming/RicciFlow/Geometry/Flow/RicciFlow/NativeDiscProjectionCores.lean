/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscProjectionHeight

/-! # Transfer to projection subtypes -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Both estimates in the coordinates on the positive
subtype, with constants uniform over the selected charts. -/
def nativeDiscCoreEstimates {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (O : TopologicalSpace.Opens X)
    (d q : X → ℝ) (y : X → E) (T : X → OpenPartialHomeomorph X E)
    (V : X → Set E) : Prop :=
  ∀ j : O → X, (range j).Finite →
    let S := fun x : O => (T (j x)).subtypeRestr (s := O) ⟨x⟩
    (∀ x, x ∈ (S x).source ∧ S x x ∈ V (j x) ∩ (S x).target) →
    ∀ δ : ℝ, 0 < δ → ∃ D P : ℝ, 0 ≤ D ∧ 0 < P ∧ ∀ x : O,
      let z := S x x
      let Q := (fun a : O => q a) ∘ (S x).symm
      ContDiffAt ℝ 2 (Real.log ∘ Q) z ∧
      (∀ v, |nativeDiscLevi (Real.log ∘ Q) z v| ≤ D * ‖v‖ ^ 2) ∧
      (δ ≤ d x → ∀ v, ‖fderiv ℂ ((fun a : O => y a) ∘ (S x).symm) z v‖ ^ 2 ≤
        P * ‖v‖ ^ 2)

/-- Transfer ambient compact bounds to every finite selection
on the positive open set, using the same ambient functions. -/
def nativeDiscProjectionCoresContract : Prop :=
  ∀ {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (O : TopologicalSpace.Opens X) (d q : X → ℝ) (y : X → E)
    (T : X → OpenPartialHomeomorph X E) (V K : X → Set E),
    (∀ x, x ∈ O ↔ 0 < q x) → (∀ p, V p ⊆ K p) →
    (∀ p, let Q := q ∘ (T p).symm
      (∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K p, 0 < Q z →
        ContDiffAt ℝ 2 (Real.log ∘ Q) z ∧
        ∀ v, |nativeDiscLevi (Real.log ∘ Q) z v| ≤ C * ‖v‖ ^ 2) ∧
      ∀ δ : ℝ, 0 < δ → ∃ P : ℝ, 0 < P ∧ ∀ z ∈ K p, δ ≤ d ((T p).symm z) →
        ∀ v, ‖fderiv ℂ (y ∘ (T p).symm) z v‖ ^ 2 ≤ P * ‖v‖ ^ 2) →
    nativeDiscCoreEstimates O d q y T V

private theorem finite_ceiling {X Y : Type*} {j : X → Y} (hj : (range j).Finite)
    (C : Y → ℝ) : ∃ D : ℝ, 0 < D ∧ ∀ x, C (j x) ≤ D := by
  obtain ⟨D, hD⟩ := (hj.image C).bddAbove
  exact ⟨max D 1, by positivity, fun x =>
    (hD (mem_image_of_mem C (mem_range_self x))).trans (le_max_left _ _)⟩

/-- Pull the germs back on the open target and use the finite
range only to choose the two constants. -/
theorem native_disc_projection_cores : nativeDiscProjectionCoresContract := by
  intro X E _ _ _ O d q y T V K ho hk h j hj S hs δ hδ
  choose C hc hc' using fun p => (h p).1
  choose P hp hp' using fun p => (h p).2 δ hδ
  obtain ⟨D, hD, hd⟩ := finite_ceiling hj C
  obtain ⟨B, hB, hb⟩ := finite_ceiling hj P
  refine ⟨D, B, hD.le, hB, fun x => ?_⟩
  intro z Q
  let t := T (j x)
  have hz : z ∈ (S x).target := (hs x).2.2
  have hm : z ∈ K (j x) := hk _ (hs x).2.1
  have he (w) (hw : w ∈ (S x).target) : ((S x).symm w : X) = t.symm w :=
    t.subtypeRestr_symm_apply (U := O) ⟨x⟩ hw
  have hx : t.symm z = (x : X) := (he z hz).symm.trans
    (congrArg Subtype.val ((S x).left_inv (hs x).1))
  have hq : Real.log ∘ Q =ᶠ[𝓝 z] Real.log ∘ (q ∘ t.symm) := by
    filter_upwards [(S x).open_target.mem_nhds hz] with w hw
    exact congrArg (Real.log ∘ q) (he w hw)
  have hy : (fun a : O => y a) ∘ (S x).symm =ᶠ[𝓝 z] y ∘ t.symm := by
    filter_upwards [(S x).open_target.mem_nhds hz] with w hw
    exact congrArg y (he w hw)
  have hn : 0 < (q ∘ t.symm) z := by
    rw [Function.comp_apply, hx]
    exact (ho _).mp x.property
  obtain ⟨hh, hl⟩ := hc' _ z hm hn
  refine ⟨hh.congr_of_eventuallyEq hq, fun v => ?_, fun h₀ v => ?_⟩
  · unfold nativeDiscLevi
    rw [(hq.fderiv (𝕜 := ℝ)).fderiv_eq]
    exact (hl v).trans (mul_le_mul_of_nonneg_right (hd x) (sq_nonneg _))
  · have h₁ : δ ≤ d (t.symm z) := by rwa [hx]
    rw [hy.fderiv_eq]
    exact (hp' _ z hm h₁ v).trans (mul_le_mul_of_nonneg_right (hb x) (sq_nonneg _))

end DifferentialGeometry.PDE.RicciFlow
end
