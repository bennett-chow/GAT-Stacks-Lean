/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.EuclideanFlow
import RicciFlow.Bamler.MetricFlow.Static
/-! # Static models of the Euclidean flow are not unique
Journal Remark 3.41. For the Euclidean flow on `ℝⁿ` (journal Example 3.48), every drift vector
`a` gives a static model: the slice maps `x ↦ x + t a` and the model kernels `N(y - τ a, 2τ)`,
the heat kernels of `∂_t v = Δ v - a · ∇ v`. Distinct drifts give distinct slice maps at every
nonzero time, so neither the static model nor the slice maps are determined by journal
Definition 3.40.
-/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal Pointwise
noncomputable section
namespace Bamler
variable {n : ℕ}

/-- Translating a heat measure translates its centre. -/
theorem gaussianHeatMeasure_map_add_const (τ : ℝ≥0) (x v : EuclideanSpace ℝ (Fin n)) :
    (gaussianHeatMeasure τ x).map (· + v) = gaussianHeatMeasure τ (x + v) := by
  unfold gaussianHeatMeasure
  rw [Measure.map_map (measurable_add_const v) (by fun_prop)]
  congr 1
  funext z
  simp only [Function.comp_apply]
  abel

variable (n) (I : Set ℝ)

/-- Journal Remark 3.41: the static model of the Euclidean flow with drift `a`, with slice maps
`x ↦ x + t a` and model kernels `N(y - τ a, 2τ)`. -/
def euclideanDriftModel (a : EuclideanSpace ℝ (Fin n)) :
    MetricFlow.StaticModel (euclideanFlow n I) (EuclideanSpace ℝ (Fin n)) where
  slice t := (IsometryEquiv.addRight ((t : ℝ) • a) :
    EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))
  measure τ _ y := ⟨gaussianHeatMeasure (Real.toNNReal τ) (y - τ • a), inferInstance⟩
  map_kernel s t hst x := by
    let x' : EuclideanSpace ℝ (Fin n) := x
    change (gaussianHeatMeasure (Real.toNNReal ((t : ℝ) - s)) x').map (· + (s : ℝ) • a) =
      gaussianHeatMeasure (Real.toNNReal ((t : ℝ) - s)) (x' + (t : ℝ) • a - ((t : ℝ) - s) • a)
    rw [gaussianHeatMeasure_map_add_const, sub_smul]
    congr 1
    abel

/-- The slice maps of the drift model translate by `t a`. -/
@[simp] theorem euclideanDriftModel_slice_apply (a : EuclideanSpace ℝ (Fin n)) (t : I)
    (x : EuclideanSpace ℝ (Fin n)) :
    (euclideanDriftModel n I a).slice t x = x + (t : ℝ) • a := rfl

/-- The model kernels of the drift model are the drift heat measures `N(y - τ a, 2τ)`. -/
theorem euclideanDriftModel_measure (a : EuclideanSpace ℝ (Fin n)) (τ : ℝ) (hτ : τ ∈ I - I)
    (y : EuclideanSpace ℝ (Fin n)) :
    ((euclideanDriftModel n I a).measure τ hτ y : Measure (EuclideanSpace ℝ (Fin n))) =
      gaussianHeatMeasure (Real.toNNReal τ) (y - τ • a) := rfl

/-- The Euclidean flow is static (journal Definition 3.40). -/
theorem isStatic_euclideanFlow : (euclideanFlow n I).IsStatic :=
  (euclideanDriftModel n I 0).isStatic

/-- Drift models with distinct drifts have distinct slice maps at every nonzero time. -/
theorem euclideanDriftModel_slice_ne {a b : EuclideanSpace ℝ (Fin n)} (hab : a ≠ b) (t : I)
    (ht : (t : ℝ) ≠ 0) :
    (euclideanDriftModel n I a).slice t ≠ (euclideanDriftModel n I b).slice t := by
  intro h
  have h0 := congrArg (fun φ : (euclideanFlow n I).Slice t ≃ᵢ EuclideanSpace ℝ (Fin n) =>
    φ (show (euclideanFlow n I).Slice t from (0 : EuclideanSpace ℝ (Fin n)))) h
  have ha := euclideanDriftModel_slice_apply n I a t 0
  have hb := euclideanDriftModel_slice_apply n I b t 0
  simp only at h0
  rw [ha, hb, zero_add, zero_add] at h0
  exact hab (smul_right_injective _ ht h0)

/-- **Journal Remark 3.41.** If `n ≥ 1` and the time set contains a nonzero time, the Euclidean flow
has two static models with different slice maps; the static model is not determined by
journal Definition 3.40. -/
theorem exists_staticModel_slice_ne (hn : 0 < n) (hI : ∃ t ∈ I, t ≠ 0) :
    ∃ S₁ S₂ : MetricFlow.StaticModel (euclideanFlow n I) (EuclideanSpace ℝ (Fin n)),
      ∃ t : I, S₁.slice t ≠ S₂.slice t := by
  obtain ⟨t, ht, ht0⟩ := hI
  refine ⟨euclideanDriftModel n I (EuclideanSpace.single ⟨0, hn⟩ 1),
    euclideanDriftModel n I 0, ⟨t, ht⟩, euclideanDriftModel_slice_ne n I ?_ ⟨t, ht⟩ ht0⟩
  intro h
  have := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v ⟨0, hn⟩) h
  simp at this
end Bamler
