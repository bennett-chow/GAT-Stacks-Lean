/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscCoordinateGerm

/-! # Locality of the barrier in the moving disc test -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Switching the extension of a barrier away from the center
does not change either of the two tests at the center. -/
def nativeDiscBarrierGermContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f u U : ℝ → E → ℝ) (x v : E) (t C L d : ℝ),
    u t =ᶠ[𝓝 x] U t → (∀ s, u s x = U s x) →
    nativeDiscChartData f u x v t C L d → nativeDiscChartData f U x v t C L d

/-- The pointwise trace and quadratic test use only the spatial
Hessian germ. The time derivative uses only the center path. -/
theorem native_disc_barrier_germ : nativeDiscBarrierGermContract := by
  intro E _ _ f u U x v t C L d he ht h
  obtain ⟨V, e, D, G, du, ho, hf, hu, hv, hg, h₀, h₁, h₂, hd, hp⟩ := h
  have hlevi : nativeDiscLevi (u t) x = nativeDiscLevi (U t) x := by
    funext w
    unfold nativeDiscLevi
    rw [(he.fderiv (𝕜 := ℝ)).fderiv_eq]
  have hd' : HasDerivAt (fun s => U s x) du t :=
    hd.congr_of_eventuallyEq (Eventually.of_forall fun s => (ht s).symm)
  refine ⟨V, e, D, G, du, ho, hf, hu.congr_of_eventuallyEq he.symm, hv,
    hg, h₀, h₁, h₂, hd', ?_⟩
  rw [← hlevi, ← ht t]
  exact hp

end DifferentialGeometry.PDE.RicciFlow
end
