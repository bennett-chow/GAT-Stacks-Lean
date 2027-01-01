/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticHeatTests

/-! # From the one-point differential heat inequality to the two-depth comparison

For a stationary presentation, rewrite two heat averages as evaluations of
one forward solution from the earlier initial time. In dimension four the
Li--Yau time inequality gives monotonicity of elapsed time squared times
the solution. This proof uses the PDE regularity of the actual source
and applies to nonnegative compact test data, including zeros.
-/
open Set MeasureTheory Real Bamler MetricFlow
open scoped NNReal ENNReal Topology Manifold ContDiff
namespace BryantBlueprint.SphericalEnd
noncomputable section
universe u

/-- Integrate the four-dimensional one-point differential Harnack inequality. -/
theorem monotoneOn_sq_elapsed_mul_of_differential_harnack
    {a b : ℝ} {u v : ℝ → ℝ} (hu : ContinuousOn u (Icc a b))
    (hd : ∀ r ∈ Ioo a b, HasDerivWithinAt u (v r) (Icc a b) r)
    (h : ∀ r ∈ Ioo a b, 0 ≤ 2 * u r + (r - a) * v r) :
    MonotoneOn (fun r => (r - a) ^ 2 * u r) (Icc a b) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (((continuous_id.sub continuous_const).pow 2).continuousOn.mul hu)
    (f' := fun r => 2 * (r - a) ^ 1 * 1 * u r + (r - a) ^ 2 * v r)
  · rw [interior_Icc]
    intro r hr
    exact (((((hasDerivAt_id r).sub_const a).pow 2).hasDerivWithinAt).mul
      ((hd r hr).mono Ioo_subset_Icc_self))
  rw [interior_Icc]
  intro r hr
  simpa only [pow_one, mul_one] using
    (show 0 ≤ 2 * (r - a) * u r + (r - a) ^ 2 * v r by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hr.1.le) (h r hr)])

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [LocallyCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {F : MetricFlow.{u} (Iio (0 : ℝ))} (e : SliceCoordinates M F)
  {d : Iio (0 : ℝ) → M → M → ℝ≥0∞} {L : (M → ℝ) → M → ℝ}
  (he : IsGeometricPresentation e d (fun φ => ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (fun _ => L))

include he in
/-- The source's stationary heat equation and minimality identify and compare
its two different initial-time rows from a differential estimate at the pole. -/
theorem physicalHeatDepthDomination_of_differential_harnack
    (t : Iio (0 : ℝ)) (p : M)
    (h : ∀ (s : Iio (0 : ℝ)), s < t → ∀ φ : M → ℝ,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ φ → HasCompactSupport φ → (∀ y, 0 ≤ φ y) →
      ∀ r ∈ Ioo (s : ℝ) t, 0 ≤ 2 * kernelEvolutionIn e s φ r p +
        (r - s) * L (kernelEvolutionIn e s φ r) p) : HasPhysicalHeatDepthDomination e t p := by
  apply physicalHeatDepthDomination_of_smooth_test_harnack (I := I)
  intro a b hba
  refine ⟨IsometryEquiv.refl M, ?_⟩
  intro φ hφ hs hn
  change (∫ x, φ x ∂_) ≤ _
  rw [integral_backwardProbabilityIn e t p a hφ.continuous,
    integral_backwardProbabilityIn e t p b hφ.continuous]
  have hA : (a : ℝ) < t := a.property
  have hB : (b : ℝ) < t := b.property
  have ht : (t : ℝ) < 0 := t.property
  have hab : (b : ℝ) ≤ a := hba
  let A : Iio (0 : ℝ) := ⟨a, hA.trans ht⟩
  let B : Iio (0 : ℝ) := ⟨b, hB.trans ht⟩
  let r : Iio (0 : ℝ) := ⟨(b : ℝ) + ((t : ℝ) - a), by
    apply mem_Iio.mpr
    linarith⟩
  have hBr : B < r := by change (b : ℝ) < b + ((t : ℝ) - a); linarith [a.property]
  have hrt : r ≤ t := by change (b : ℝ) + ((t : ℝ) - a) ≤ t; linarith
  have isSlab (x y : Iio (0 : ℝ)) : Icc (x : ℝ) y ⊆ Iio 0 :=
    fun _ hy => hy.2.trans_lt y.property
  have heq := he.kernelEvolution_eq_of_sub_eq A t B r a.property hBr
    (isSlab A t) (isSlab B r) (by dsimp [A, B, r]; ring) hφ hs hn p
  rw [heq]
  have hw := he.solves B t b.property (isSlab B t) φ hφ hs hn
  have hcont := hw.1.comp (continuous_id.prodMk continuous_const).continuousOn
    (show MapsTo (fun τ : ℝ => (τ, p)) (Icc (B : ℝ) t) (Icc (B : ℝ) t ×ˢ univ)
      from fun x hx => ⟨hx, mem_univ _⟩)
  have hmono := monotoneOn_sq_elapsed_mul_of_differential_harnack
    (u := fun τ => kernelEvolutionIn e B φ τ p) hcont
    (fun τ hτ => (hw.2.2 τ ⟨hτ.1, hτ.2.le⟩).2 p) (h B b.property φ hφ hs hn)
  have H := hmono ⟨hBr.le, hrt⟩ (right_mem_Icc.mpr b.property.le) hrt
  change ((r : ℝ) - b) ^ 2 * _ ≤ _ at H
  have har : (r : ℝ) - b = (t : ℝ) - a := by dsimp [r]; ring
  rw [har] at H
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr a.property))]
  linarith only [H]

end
end BryantBlueprint.SphericalEnd
