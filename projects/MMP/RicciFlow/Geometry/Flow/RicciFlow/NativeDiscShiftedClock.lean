/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPullbackMetric

/-! # The original scalar clock on the open manifold -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Translate the given scalar path and its derivative by one
interior restart. The ambient representatives are constrained
only on the original open. -/
def nativeDiscShiftedClockContract : Prop :=
  ∀ {X : Type*} [TopologicalSpace X] (Ω : TopologicalSpace.Opens X)
    (f v : ℝ → Ω → ℝ) (a T s b C V : ℝ),
    a < s → s + b < T →
    ContinuousOn (Function.uncurry f) (Ioo a T ×ˢ univ) →
    ContinuousOn (Function.uncurry v) (Ioo a T ×ˢ univ) →
    (∀ r ∈ Ioo a T, ∀ x, HasDerivAt (fun t => f t x) (v r x) r) →
    (∀ r ∈ Icc s (s + b), ∀ x, |f r x| ≤ C ∧ |v r x| ≤ V) →
    let I := Ioo (a - s) (T - s)
    ∃ φ ν : ℝ → X → ℝ, (∀ t, ∀ x : Ω, φ t x = f (s + t) x ∧ ν t x = v (s + t) x) ∧
      Icc 0 b ⊆ I ∧ ContinuousOn (Function.uncurry φ) (I ×ˢ (Ω : Set X)) ∧
      ContinuousOn (Function.uncurry ν) (I ×ˢ (Ω : Set X)) ∧
      (∀ r ∈ I, ∀ x ∈ Ω, HasDerivAt (fun t => φ t x) (ν r x) r) ∧
      (∀ t ∈ Icc 0 b, ∀ x ∈ Ω, |φ t x| ≤ C ∧ |ν t x| ≤ V)

/-- Restrict both paths to exactly the same open product.
Only its first coordinate changes. The translated interior
contains the two ends of the closed testing window. -/
theorem native_disc_shifted_clock : nativeDiscShiftedClockContract := by
  intro X _ Ω f v a T s b C V ha hb hf hv hd hB I
  let L (u : ℝ → Ω → ℝ) (t : ℝ) : X → ℝ :=
    Function.extend (Subtype.val : Ω → X) (u (s + t)) (fun _ => 0)
  have he (u : ℝ → Ω → ℝ) (t) (x : Ω) : L u t x = u (s + t) x :=
    Subtype.val_injective.extend_apply _ _ _
  have hi (t) (ht : t ∈ I) : s + t ∈ Ioo a T :=
    ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
  have hc (u : ℝ → Ω → ℝ) (hu : ContinuousOn (Function.uncurry u) (Ioo a T ×ˢ univ)) :
      ContinuousOn (Function.uncurry (L u)) (I ×ˢ (Ω : Set X)) := by
    let D := I ×ˢ (Ω : Set X)
    let F := fun p : D => (s + p.val.1, (⟨p.val.2, p.property.2⟩ : Ω))
    have hF : Continuous F := by
      exact (continuous_const.add continuous_subtype_val.fst).prodMk
        (continuous_subtype_val.snd.subtype_mk _)
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply (hu.comp_continuous hF (fun p => ⟨hi _ p.property.1, mem_univ _⟩)).congr
    intro p
    exact (he u p.val.1 (F p).2).symm
  refine ⟨L f, L v, fun t x => ⟨he _ t x, he _ t x⟩, ?_, hc f hf, hc v hv, ?_, ?_⟩
  · intro t ht
    exact ⟨by linarith only [ha, ht.1], by linarith only [hb, ht.2]⟩
  · intro t ht x hx
    let y : Ω := ⟨x, hx⟩
    rw [show L v t x = v (s + t) y from he v t y]
    exact ((hd _ (hi _ ht) y).comp_const_add s t).congr_of_eventuallyEq
      (Eventually.of_forall fun r => he f r y)
  intro t ht x hx
  let y : Ω := ⟨x, hx⟩
  rw [show L f t x = f (s + t) y from he f t y, show L v t x = v (s + t) y from he v t y]
  exact hB _ ⟨le_add_of_nonneg_right ht.1, add_le_add_right ht.2 s⟩ y

end DifferentialGeometry.PDE.RicciFlow
end
