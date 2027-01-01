/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Variance.CenterTransport
import RicciFlow.MeasureTheory.Integral.MassSelection

/-!
# Comparing centers and selecting points in their concentration sets

The two centers may have different pole times but lie on the same earlier
slice. Closed balls retain their mass at a zero time gap. This closes the
endpoint issue in the use of `Lem_mass_ball_Var` in Bamler III
`Prop_inheriting_bounds`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Variance
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Centers of two conjugate measures on a common slice are separated by at
most their Wasserstein distance plus their two root second moments. -/
theorem IsHnCenter.dist_le_wassersteinOne_add
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t₀ t₁ : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s)
    (ht₀b : t₀ ≤ b) (ht₁b : t₁ ≤ b) {x₀ x₁ z₀ z₁ : M}
    (hz₀ : IsHnCenter g K x₀ t₀ s z₀) (hz₁ : IsHnCenter g K x₁ t₁ s z₁) :
    (riemannianEDistOf (g s) z₀ z₁).toReal ≤
      Real.sqrt (Hn (Module.finrank ℝ E) * (t₀ - s)) +
      (riemannianWassersteinOne (g s)
        (conjugateKernelProbability g K hK has hz₀.1 ht₀b x₀)
        (conjugateKernelProbability g K hK has hz₁.1 ht₁b x₁)).toReal +
      Real.sqrt (Hn (Module.finrank ℝ E) * (t₁ - s)) := by
  let μ := conjugateKernelProbability g K hK has hz₀.1 ht₀b x₀
  let ν := conjugateKernelProbability g K hK has hz₁.1 ht₁b x₁
  have h1 := riemannianWassersteinOne_toReal_triangle (g s)
    (Measure.dirac z₀).toProbabilityMeasure μ (Measure.dirac z₁).toProbabilityMeasure
  have h2 := riemannianWassersteinOne_toReal_triangle (g s)
    μ ν (Measure.dirac z₁).toProbabilityMeasure
  rw [riemannianWassersteinOne_dirac_dirac] at h1
  rw [riemannianWassersteinOne_comm (g s) ν] at h2
  have h3 := hz₀.wassersteinOne_dirac_le hK has ht₀b
  have h4 := hz₁.wassersteinOne_dirac_le hK has ht₁b
  linarith only [h1, h2, h3, h4]

/-- The center's closed concentration ball has mass at least one half,
including the equal-time Dirac case with radius zero. -/
theorem IsHnCenter.half_le_closedBall
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (htb : t ≤ b)
    {x z : M} (hz : IsHnCenter g K x t s z) :
    (1 / 2 : ℝ) ≤ (conjugateKernelMeasure g K t x s).real
      (riemannianClosedBallOf (g s) z
        (Real.sqrt (2 * (Hn (Module.finrank ℝ E) * (t - s))))) := by
  let := hK.isProbabilityMeasure_conjugate has hz.1 htb x
  rcases hz.1.lt_or_eq with hst | rfl
  · have hball := hz.one_sub_inv_le_ball hK has hst htb (A := 2) (by norm_num)
    have hmono : (conjugateKernelMeasure g K t x s).real
        (riemannianBallOf (g s) z (Real.sqrt (2 * (Hn (Module.finrank ℝ E) * (t - s))))) ≤
        (conjugateKernelMeasure g K t x s).real
        (riemannianClosedBallOf (g s) z
          (Real.sqrt (2 * (Hn (Module.finrank ℝ E) * (t - s))))) := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro q hq
      change riemannianEDistOf (g s) z q < _ at hq
      exact hq.le
    rw [show 1 - (2 : ℝ)⁻¹ = 1 / 2 by norm_num] at hball
    exact hball.trans hmono
  · have hz' : z = x := (isHnCenter_same_time_iff g K x z s).mp hz
    subst z
    simp only [sub_self, mul_zero, Real.sqrt_zero, conjugateKernelMeasure_self]
    have hx : x ∈ riemannianClosedBallOf (g s) x 0 := by
      simp [riemannianClosedBallOf, riemannianEDistOf_self]
    rw [measureReal_def, Measure.dirac_apply_of_mem hx, ENNReal.toReal_one]
    norm_num

/-- The same closed concentration ball contains a point controlled by twice
the full integral of every continuous nonnegative test function. -/
theorem IsHnCenter.exists_mem_closedBall_le_two_integral
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (htb : t ≤ b)
    {x z : M} (hz : IsHnCenter g K x t s z) {f : M → ℝ}
    (hf : Continuous f) (hf0 : ∀ y, 0 ≤ f y) :
    ∃ p ∈ riemannianClosedBallOf (g s) z
      (Real.sqrt (2 * (Hn (Module.finrank ℝ E) * (t - s)))),
      f p ≤ 2 * ∫ y, f y ∂conjugateKernelMeasure g K t x s := by
  let := hK.isProbabilityMeasure_conjugate has hz.1 htb x
  have hi : Integrable f (conjugateKernelMeasure g K t x s) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨p, hp, hfp⟩ := exists_mem_le_integral_div_of_mass_le
    (by norm_num : (0 : ℝ) < 1 / 2) (hz.half_le_closedBall hK has htb) hi hf0
  exact ⟨p, hp, by simpa only [div_eq_mul_inv, one_mul, inv_inv, mul_comm] using hfp⟩

end RicciFlow.Analysis.Heat.Evolving
