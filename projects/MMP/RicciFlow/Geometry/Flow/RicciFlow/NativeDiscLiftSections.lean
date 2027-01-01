/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscBarrierGerm

/-! # The section relation on the original positive sheet -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- In positive height the denominator cannot vanish.
The section equation is only required on the positive part
of this patch. -/
def nativeDiscLiftSectionsContract : Prop :=
  ∀ {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (q : X → ℝ) (y : X → E) (T : OpenPartialHomeomorph X E)
    (K U : Set E) (u : E → ℝ) (s : E → ℂ) (b : E → E)
    (W : Set E) (I : E → X),
    nativeDiscPatch K U (q ∘ T.symm) u s b →
    (∀ p ∈ U, 0 < q (T.symm p) → s p • y (T.symm p) = b p) →
    IsOpen W → AnalyticOnNhd ℂ (T ∘ I) W →
    (∀ w ∈ W, I w ∈ T.source ∧ T (I w) ∈ U ∧ 0 < q (I w) ∧ y (I w) = w) →
    nativeDiscSectionBranch (T ∘ I) s b W

/-- The height factorization is used before division by the
section. The equation then follows at the same lifted point. -/
theorem native_disc_lift_sections : nativeDiscLiftSectionsContract := by
  intro X E _ _ _ q y T K U u s b W I h he ho ha hi
  obtain ⟨_, _, _, _, _, hs, hb, hq⟩ := h
  refine ⟨ho, ha, ?_⟩
  intro w hw
  obtain ⟨ht, hu, hp, hy⟩ := hi w hw
  have hx : T.symm (T (I w)) = I w := T.left_inv ht
  have hpos : 0 < q (T.symm (T (I w))) := by rwa [hx]
  refine ⟨hs _ hu, hb _ hu, ?_, ?_⟩
  · intro hz
    change s (T (I w)) = 0 at hz
    apply hp.ne'
    simpa [hx, hz] using hq _ hu
  · have h₁ := he _ hu hpos
    rw [hx, hy] at h₁
    exact h₁

end DifferentialGeometry.PDE.RicciFlow
end
