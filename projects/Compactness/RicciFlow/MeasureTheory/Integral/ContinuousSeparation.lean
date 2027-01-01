/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Integral.WeakConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Continuous integral tests determine continuous real densities

For a finite measure positive on nonempty open sets of a compact space,
continuous test functions determine a continuous real density pointwise.
Nonnegative continuous tests also detect nonnegative densities. Two successive
one-factor tests determine continuous densities on a product of compact spaces.

The proofs use a square test and the negative part of a density. Integrability
is proved from compactness and continuity, so the zero value assigned to an
undefined Bochner integral cannot enter the separation argument. No smooth
tests, density theorem, probability normalization or nonemptiness is required.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped BoundedContinuousFunction

namespace MeasureTheory
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [CompactSpace X] {μ : Measure X}
  [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

private theorem square_test {f : X → ℝ} (hf : Continuous f)
    (hz : (∫ x, f x ^ 2 ∂μ) = 0) : f = 0 := by
  have hsq : Continuous (fun x => f x ^ 2) := hf.pow 2
  have hi := hsq.integrable_of_hasCompactSupport (μ := μ)
    (HasCompactSupport.of_compactSpace _)
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (f x)) hi).mp hz
  have heq := Measure.eq_of_ae_eq hae hsq continuous_const
  funext x
  exact sq_eq_zero_iff.mp (congrFun heq x)

private theorem separate_continuous_tests {f : X → ℝ} (hf : Continuous f)
    (htest : ∀ φ : X → ℝ, Continuous φ → (∫ x, f x * φ x ∂μ) = 0) : f = 0 := by
  apply square_test (μ := μ) hf
  simpa only [pow_two] using htest f hf

/-- Two continuous real densities on a compact space are equal if their integrals
against every continuous real test function agree. The finite measure must give
positive mass to every nonempty open set. -/
theorem eq_of_continuous_integral_tests {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g)
    (htest : ∀ φ : X → ℝ, Continuous φ →
      (∫ x, f x * φ x ∂μ) = ∫ x, g x * φ x ∂μ) : f = g := by
  have hz : (fun x => f x - g x) = 0 := by
    apply separate_continuous_tests (μ := μ) (hf.sub hg)
    intro φ hφ
    simp only [Pi.sub_apply, sub_mul]
    have hs := integral_sub
      ((hf.mul hφ).integrable_of_hasCompactSupport (μ := μ)
        (HasCompactSupport.of_compactSpace _))
      ((hg.mul hφ).integrable_of_hasCompactSupport (μ := μ)
        (HasCompactSupport.of_compactSpace _))
    simpa only [Pi.mul_apply, htest φ hφ, sub_self] using hs
  exact funext fun x => sub_eq_zero.mp (congrFun hz x)

/-- A continuous real density is nonnegative if its integrals against all
nonnegative continuous real test functions are nonnegative. -/
theorem nonneg_of_continuous_integral_tests {f : X → ℝ} (hf : Continuous f)
    (htest : ∀ φ : X → ℝ, Continuous φ → (∀ x, 0 ≤ φ x) →
      0 ≤ (∫ x, f x * φ x ∂μ)) : ∀ x, 0 ≤ f x := by
  let n : X → ℝ := fun x => max (-f x) 0
  have hn : Continuous n := hf.neg.max continuous_const
  have hnn : ∀ x, 0 ≤ n x := fun x => le_max_right _ _
  have hmul : (fun x => f x * n x) = fun x => -(n x ^ 2) := by
    funext x
    by_cases h : f x ≤ 0
    · simp only [n, max_eq_left (neg_nonneg.mpr h)]
      ring
    · simp only [n, max_eq_right (neg_nonpos.mpr (le_of_not_ge h))]
      ring
  have hnonneg := htest n hn hnn
  rw [hmul, integral_neg] at hnonneg
  have hzero : (∫ x, n x ^ 2 ∂μ) = 0 :=
    le_antisymm (neg_nonneg.mp hnonneg) (integral_nonneg (fun x => sq_nonneg _))
  have heq := square_test hn hzero
  intro x
  have hnzero : n x = 0 := congrFun heq x
  have h : - f x ≤ 0 := (le_max_left (-f x) 0).trans_eq hnzero
  exact neg_nonpos.mp h

-- Compact currying gives continuity in the uniform norm for an arbitrary
-- topological parameter space. No countability or local compactness is needed.
omit [μ.IsOpenPosMeasure] in
private theorem continuous_integral_parameter {T : Type*} [TopologicalSpace T]
    {w : T → X → ℝ} (hw : Continuous (Function.uncurry w)) :
    Continuous (fun t => ∫ x, w t x ∂μ) := by
  let W : C(T × X, ℝ) := ⟨Function.uncurry w, hw⟩
  let fs : T → X →ᵇ ℝ :=
    fun t => ContinuousMap.equivBoundedOfCompact X ℝ (W.curry t)
  have hfs : Continuous fs :=
    (ContinuousMap.isometryEquivBoundedOfCompact X ℝ).continuous.comp W.curry.continuous
  let ν : FiniteMeasure X := ⟨μ, inferInstance⟩
  exact FiniteMeasure.continuous_integral.comp
    ((continuous_const : Continuous (fun _ : T => ν)).prodMk hfs)

/-- Continuous real densities on a product of compact spaces are determined by
iterated integrals against products of continuous real functions. Both finite
measures must be positive on nonempty open sets. The conclusion follows by two
successive one-factor separation arguments, without a product-density theorem. -/
theorem eq_of_continuous_product_integral_tests
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [CompactSpace Y] {ν : Measure Y}
    [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]
    {F G : X → Y → ℝ} (hF : Continuous (Function.uncurry F))
    (hG : Continuous (Function.uncurry G))
    (htest : ∀ φ : Y → ℝ, Continuous φ → ∀ ψ : X → ℝ, Continuous ψ →
      (∫ x, (∫ y, F x y * φ y ∂ν) * ψ x ∂μ) =
        ∫ x, (∫ y, G x y * φ y ∂ν) * ψ x ∂μ) : F = G := by
  have hout (φ : Y → ℝ) (hφ : Continuous φ) :
      (fun x => ∫ y, F x y * φ y ∂ν) = fun x => ∫ y, G x y * φ y ∂ν := by
    have hFφ : Continuous (Function.uncurry (fun x y => F x y * φ y)) :=
      hF.mul (hφ.comp continuous_snd)
    have hGφ : Continuous (Function.uncurry (fun x y => G x y * φ y)) :=
      hG.mul (hφ.comp continuous_snd)
    exact eq_of_continuous_integral_tests (μ := μ)
      (continuous_integral_parameter hFφ) (continuous_integral_parameter hGφ) (htest φ hφ)
  funext x
  have hFx : Continuous (F x) := hF.comp (continuous_const.prodMk continuous_id)
  have hGx : Continuous (G x) := hG.comp (continuous_const.prodMk continuous_id)
  exact eq_of_continuous_integral_tests (μ := ν) hFx hGx
    (fun φ hφ => congrFun (hout φ hφ) x)

end MeasureTheory
