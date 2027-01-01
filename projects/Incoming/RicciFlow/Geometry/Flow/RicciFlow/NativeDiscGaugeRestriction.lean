/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscProjectionCores

/-! # Restricting chart germs for the moving gauge -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Uniform bounds for a finite selection and the two inverse
chart germs needed when passing from X to an open subtype. -/
def nativeDiscGaugeRestrictionContract : Prop :=
  ∀ {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (O : TopologicalSpace.Opens X) (T : X → OpenPartialHomeomorph X E)
    (U K : X → Set E) (P A : X → E → ℝ) (j : O → X),
    (range j).Finite → (∀ p, IsCompact (K p) ∧ K p ⊆ U p) →
    (∀ p, ContinuousOn (P p) (U p) ∧ ContinuousOn (A p) (U p)) →
    let S := fun x : O => (T (j x)).subtypeRestr (s := O) ⟨x⟩
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : O,
      (∀ z ∈ K (j x), |P (j x) z| ≤ B ∧ |A (j x) z| ≤ B) ∧
      ∀ z ∈ (S x).target,
        ((S x).symm z : X) = (T (j x)).symm z ∧
        (∀ f : X → ℝ, (fun a : O => f a) ∘ (S x).symm =ᶠ[𝓝 z] f ∘ (T (j x)).symm) ∧
        ∀ a : O, S a ∘ (S x).symm =ᶠ[𝓝 z] T (j a) ∘ (T (j x)).symm

/-- Bound both functions together on each closed core. The
target is open, so restriction identifies full germs there. -/
theorem native_disc_gauge_restriction : nativeDiscGaugeRestrictionContract := by
  intro X E _ _ _ O T U K P A j hj hk hc S
  have hb (p) : ∃ C : ℝ, ∀ z ∈ K p, |P p z| ≤ C ∧ |A p z| ≤ C := by
    obtain ⟨C, hC⟩ := (hk p).1.exists_bound_of_continuousOn ((hc p).1.mono (hk p).2)
    obtain ⟨D, hD⟩ := (hk p).1.exists_bound_of_continuousOn ((hc p).2.mono (hk p).2)
    refine ⟨max C D, fun z hz => ?_⟩
    rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
    exact ⟨(hC z hz).trans (le_max_left _ _), (hD z hz).trans (le_max_right _ _)⟩
  choose C hC using hb
  obtain ⟨B, hB⟩ := (hj.image C).bddAbove
  refine ⟨max B 0, le_max_right _ _, fun x => ⟨?_, ?_⟩⟩
  · intro z hz
    have hd : C (j x) ≤ max B 0 :=
      (hB (mem_image_of_mem C (mem_range_self x))).trans (le_max_left _ _)
    exact ⟨((hC _ z hz).1.trans hd), (hC _ z hz).2.trans hd⟩
  · have he (z) (hz : z ∈ (S x).target) : ((S x).symm z : X) = (T (j x)).symm z :=
      (T (j x)).subtypeRestr_symm_apply (U := O) ⟨x⟩ hz
    intro z hz
    refine ⟨he _ hz, fun f => ?_, fun a => ?_⟩
    · filter_upwards [(S x).open_target.mem_nhds hz] with w hw
      exact congrArg f (he w hw)
    · filter_upwards [(S x).open_target.mem_nhds hz] with w hw
      exact congrArg (T (j a)) (he w hw)

end DifferentialGeometry.PDE.RicciFlow
end
