/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineFactorKernel
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Gaussian regularization inherited by the actual factor kernel

The factor datum is lifted through the nonexpanding projection, using the
same initial seed. Native regularization is evaluated on the isometric zero
section. This retains both T=0 and the constant-output alternative. No joint
Gaussian transition law is assumed or concluded.
-/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Bamler
open scoped Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy
variable {I : Set ℝ} (P : MetricFlow.{u} I) (X : I → Type u) [∀ t, MetricSpace (X t)]
  (e : ∀ t, WithLp 2 (X t × ℝ) ≃ᵢ P.Slice t)
private local instance (t : I) : MeasurableSpace (X t) := borel (X t)
private local instance (t : I) : BorelSpace (X t) := ⟨rfl⟩

/-- Exact lifting of a measurable real datum, including its original zero-section seed. -/
theorem closedLineFactor_integral_lift (s t : I) (hst : s ≤ t)
    (u : X s → ℝ) (hu : Measurable u) (x : X t) :
    (∫ y, u y ∂closedLineFactorKernel P X e s t hst x) =
      ∫ y, u (closedLineFactorProjection P X e s y)
        ∂P.kernel s t hst (closedLineFactorZero P X e t x) := by
  rw [closedLineFactorKernel_apply]
  have hp := (closedLineFactorProjection_lipschitz P X e s).continuous.measurable
  exact integral_map hp.aemeasurable hu.aestronglyMeasurable

/-- The full native Gaussian regularization axiom of the projected kernel.
Only the actual product-slice isometries are needed for this analytic axiom. -/
theorem closedLineFactor_gaussian_regularization
    (s t : I) (hst : s < t) (T : ℝ≥0) (u : X s → ℝ)
    (hu : Measurable u) (h01 : ∀ y, u y ∈ Icc (0 : ℝ) 1)
    (hseed : 0 < T → ∃ f : X s → ℝ, LipschitzWith (NNReal.sqrt T)⁻¹ f ∧
      ∀ y, u y = Bamler.gaussianProfile (f y)) :
    (∃ a : ℝ, ∀ x, (∫ y, u y ∂closedLineFactorKernel P X e s t hst.le x) = a) ∨
    ∃ f : X t → ℝ,
      LipschitzWith (NNReal.sqrt (Real.toNNReal ((t:ℝ)-(s:ℝ))+T))⁻¹ f ∧
      ∀ x, (∫ y, u y ∂closedLineFactorKernel P X e s t hst.le x) =
        Bamler.gaussianProfile (f x) := by
  let U := u ∘ closedLineFactorProjection P X e s
  have hU : Measurable U :=
    hu.comp (closedLineFactorProjection_lipschitz P X e s).continuous.measurable
  have hU01 : ∀ y, U y ∈ Icc (0 : ℝ) 1 := fun y => h01 _
  have hUseed : 0 < T → ∃ f : P.Slice s → ℝ, LipschitzWith (NNReal.sqrt T)⁻¹ f ∧
      ∀ y, U y = Bamler.gaussianProfile (f y) := by
    intro hT
    obtain ⟨f,hf,huf⟩ := hseed hT
    refine ⟨f ∘ closedLineFactorProjection P X e s,?_,fun y => huf _⟩
    simpa only [mul_one] using hf.comp (closedLineFactorProjection_lipschitz P X e s)
  rcases P.gaussian_regularization s t hst T U hU hU01 hUseed with ⟨a,ha⟩ | ⟨f,hf,hUf⟩
  · left
    refine ⟨a,fun x => ?_⟩
    rw [closedLineFactor_integral_lift P X e s t hst.le u hu]
    exact ha _
  · right
    refine ⟨f ∘ closedLineFactorZero P X e t,?_,fun x => ?_⟩
    · simpa only [mul_one] using hf.comp (closedLineFactorZero_isometry P X e t).lipschitzWith
    · rw [closedLineFactor_integral_lift P X e s t hst.le u hu]
      exact hUf _

end RicciFlow.VolumeDichotomy
