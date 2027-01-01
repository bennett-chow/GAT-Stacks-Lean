/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPoleInterval

/-! # Continuity of the original shifted barrier -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- The scalar path is continuous in space-time. The two
stationary terms need only be checked in a chart at each
center, with no continuity in the choice of chart. -/
def nativeDiscBarrierContinuityContract : Prop :=
  ∀ {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    (S : X → OpenPartialHomeomorph X E) (I : Set ℝ)
    (φ : ℝ → X → ℝ) (l q : X → ℝ) (b C V κ : ℝ),
    Icc 0 b ⊆ I → ContinuousOn (Function.uncurry φ) (I ×ˢ univ) →
    (∀ x, x ∈ (S x).source ∧ ContinuousAt (l ∘ (S x).symm) (S x x) ∧
      ContinuousAt (Real.log ∘ q ∘ (S x).symm) (S x x)) →
    let u := fun t x => φ t x - (l x + κ * Real.log (q x)) + (1 + C + V * t)
    ContinuousOn (Function.uncurry u) (Ioc 0 b ×ˢ univ)

/-- At each center use just that chart on its open source
to identify the stationary part with a continuous germ. -/
theorem native_disc_barrier_continuity : nativeDiscBarrierContinuityContract := by
  intro X E _ _ S I φ l q b C V κ hi hφ h u
  let B := fun x => l x + κ * Real.log (q x)
  have hB : Continuous B := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨hx, hl, hq⟩ := h x
    have h₁ : ContinuousAt (B ∘ (S x).symm) (S x x) :=
      hl.add (continuousAt_const.mul hq)
    apply (h₁.comp ((S x).continuousAt hx)).congr
    filter_upwards [(S x).open_source.mem_nhds hx] with y hy
    exact congrArg B ((S x).left_inv hy)
  have hs : Ioc 0 b ×ˢ (univ : Set X) ⊆ I ×ˢ univ :=
    fun _ h => ⟨hi (Ioc_subset_Icc_self h.1), h.2⟩
  have ht : Continuous (fun z : ℝ × X => 1 + C + V * z.1) :=
    continuous_const.add (continuous_const.mul continuous_fst)
  exact ((hφ.mono hs).sub (hB.comp continuous_snd).continuousOn).add ht.continuousOn

end DifferentialGeometry.PDE.RicciFlow
end
