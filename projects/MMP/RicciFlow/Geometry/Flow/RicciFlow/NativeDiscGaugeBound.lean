/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscGoodHeight

/-! # Uniform bound in the original affine gauges -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Restrict both original scalar functions to the chart,
keeping the open time interval for differentiation and the
closed shifted window for the uniform bound. -/
def nativeDiscGaugeBoundContract : Prop :=
  ∀ {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    (S : OpenPartialHomeomorph X E) (U : Set E) (I : Set ℝ)
    (φ v : ℝ → X → ℝ) (P A : E → ℝ) (C K b : ℝ),
    U ⊆ S.target → Icc 0 b ⊆ I → 0 ≤ K →
    ContinuousOn (Function.uncurry φ) (I ×ˢ univ) →
    ContinuousOn (Function.uncurry v) (I ×ˢ univ) →
    (∀ t ∈ Icc 0 b, ∀ x, |φ t x| ≤ C) →
    ContinuousOn P U → ContinuousOn A U →
    (∀ z ∈ U, |P z| ≤ K ∧ |A z| ≤ K) →
    let g := fun t => φ t ∘ S.symm
    let f := fun t z => g t z + (P z + t * A z)
    ContinuousOn (Function.uncurry g) (I ×ˢ U) ∧
    ContinuousOn (Function.uncurry (fun t => v t ∘ S.symm)) (I ×ˢ U) ∧
    ContinuousOn (Function.uncurry f) (Icc 0 b ×ˢ U) ∧
    ∀ t ∈ Icc 0 b, ∀ z ∈ U, |f t z| ≤ C + (K + b * K)

/-- Compose with one space-time chart map before restricting
the time interval. Bound the affine terms separately. -/
theorem native_disc_gauge_bound : nativeDiscGaugeBoundContract := by
  intro X E _ _ S U I φ v P A C K b hu hi _ hφ hv hc hp ha hpa g f
  let T : ℝ × E → ℝ × X := fun z => (z.1, S.symm z.2)
  have ht : ContinuousOn T (I ×ˢ U) :=
    continuous_fst.continuousOn.prodMk
      ((S.continuousOn_symm.mono hu).comp continuous_snd.continuousOn (mapsTo_snd_prod))
  have hm : MapsTo T (I ×ˢ U) (I ×ˢ univ) := fun _ h => ⟨h.1, mem_univ _⟩
  have hg : ContinuousOn (Function.uncurry g) (I ×ˢ U) := hφ.comp ht hm
  refine ⟨hg, hv.comp ht hm, ?_, ?_⟩
  · have hs : Icc 0 b ×ˢ U ⊆ I ×ˢ U := fun _ h => ⟨hi h.1, h.2⟩
    have hP := hp.comp continuous_snd.continuousOn (mapsTo_snd_prod (s := Icc 0 b))
    have hA := ha.comp continuous_snd.continuousOn (mapsTo_snd_prod (s := Icc 0 b))
    exact (hg.mono hs).add (hP.add (continuous_fst.continuousOn.mul hA))
  intro t ht z hz
  have h₁ : |t * A z| ≤ b * K := by
    rw [abs_mul, abs_of_nonneg ht.1]
    exact mul_le_mul ht.2 (hpa z hz).2 (abs_nonneg _) (ht.1.trans ht.2)
  exact (abs_add_le _ _).trans (add_le_add (hc t ht (S.symm z))
    ((abs_add_le _ _).trans (add_le_add (hpa z hz).1 h₁)))

end DifferentialGeometry.PDE.RicciFlow
end
