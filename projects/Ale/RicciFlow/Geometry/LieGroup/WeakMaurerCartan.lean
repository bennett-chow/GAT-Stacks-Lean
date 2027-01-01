/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Convolution.WeakDifference
import RicciFlow.Geometry.LieGroup.RadialVariation
import RicciFlow.Geometry.LieGroup.TangentBracket

/-! # The weak Maurer–Cartan equation and actual mollified defect

The weak equation is the usual compactly supported test-function identity,
with the canonical tangent bracket and its sign fixed by d omega + [omega,omega]
= 0. Its convolution controls the antisymmetric derivative directly.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped Convolution Manifold ContDiff
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [MeasurableSpace P] [BorelSpace P]

/-- The test-function identity for the canonical Maurer–Cartan equation.
Regularity and integrability hypotheses are separate, so this identity can be
used both for continuous weak forms and for smooth coefficients. -/
def HasWeakMaurerCartanEquationOn (omega : P → P →L[ℝ] E) (U : Set P) (μ : Measure P) : Prop :=
  ∀ u v : P, ∀ φ : P → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    (∫ y, (fderiv ℝ φ y u) • omega y v - (fderiv ℝ φ y v) • omega y u ∂μ) =
      ∫ y, φ y • tangentBracket (I := I) (G := G) (omega y u) (omega y v) ∂μ


omit [BorelSpace P] in
/-- The weak equation restricts to any smaller testing domain. -/
theorem HasWeakMaurerCartanEquationOn.mono
    {omega : P → P →L[ℝ] E} {U V : Set P} {μ : Measure P}
    (h : HasWeakMaurerCartanEquationOn (I := I) (G := G) omega U μ) (hVU : V ⊆ U) :
    HasWeakMaurerCartanEquationOn (I := I) (G := G) omega V μ :=
  fun u v φ hφ hc hs => h u v φ hφ hc (hs.trans hVU)

omit [BorelSpace P] in
/-- The weak equation only depends on the coefficient values inside the testing
domain. This permits actual compactly supported local extensions. -/
theorem HasWeakMaurerCartanEquationOn.congr
    {omega eta : P → P →L[ℝ] E} {U : Set P} {μ : Measure P}
    (h : HasWeakMaurerCartanEquationOn (I := I) (G := G) omega U μ)
    (heq : EqOn omega eta U) :
    HasWeakMaurerCartanEquationOn (I := I) (G := G) eta U μ := by
  intro u v φ hφ hc hs
  have hd (y : P) : (fderiv ℝ φ y u) • eta y v - (fderiv ℝ φ y v) • eta y u =
      (fderiv ℝ φ y u) • omega y v - (fderiv ℝ φ y v) • omega y u := by
    by_cases hy : y ∈ U
    · rw [heq hy]
    · rw [fderiv_of_notMem_tsupport ℝ (fun h => hy (hs h))]
      simp
  have hb (y : P) : φ y • tangentBracket (I := I) (G := G) (omega y u) (omega y v) =
      φ y • tangentBracket (I := I) (G := G) (eta y u) (eta y v) := by
    by_cases hy : y ∈ U
    · rw [heq hy]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hs h))]
      simp
  exact (integral_congr_ae (Filter.Eventually.of_forall hd)).trans
    ((h u v φ hφ hc hs).trans (integral_congr_ae (Filter.Eventually.of_forall hb)))

variable {μ : Measure P} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

/-- The actual mollified Maurer–Cartan defect is exactly the bracket of the
mollified form minus the mollified bracket. No individual coefficient derivative
is used as a weak hypothesis. The translated kernel must stay in the weak domain. -/
theorem maurerCartanDefect_convolution_of_weak
    {omega : P → P →L[ℝ] E} (homega : LocallyIntegrable omega μ) {U : Set P}
    (hweak : HasWeakMaurerCartanEquationOn (I := I) (G := G) omega U μ)
    {κ : P → ℝ} (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ) (x u v : P)
    (hsupport : ∀ y, x - y ∈ tsupport κ → y ∈ U) :
    maurerCartanDefect (I := I) (G := G)
        (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] omega) x u v =
      tangentBracket (I := I) (G := G)
        ((κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] omega) x u)
        ((κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] omega) x v) -
      (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ]
        (fun y => tangentBracket (I := I) (G := G) (omega y u) (omega y v))) x := by
  have he := fderiv_convolution_alternating_of_weak_equation homega
    (h := fun y => -tangentBracket (I := I) (G := G) (omega y u) (omega y v)) u v
    (fun φ hφ hφc hφU => by
      simpa only [smul_neg, integral_neg, neg_neg] using hweak u v φ hφ hφc hφU)
    hκ hc x hsupport
  unfold maurerCartanDefect
  rw [he]
  change (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ]
      (fun y => -tangentBracket (I := I) (G := G) (omega y u) (omega y v))) x + _ = _
  simp only [convolution_lsmul, smul_neg, integral_neg]
  change -(∫ y, κ y • tangentBracket (I := I) (G := G)
    (omega (x - y) u) (omega (x - y) v) ∂μ) + _ = _
  abel

end LieGroup
