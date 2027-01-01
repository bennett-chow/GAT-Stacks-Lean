/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Variance.GaussianTail
import RicciFlow.MeasureTheory.Integral.GaussianTail

/-!
# The Gaussian integral comparison at an actual heat-kernel center

This supplies the geometric concentration input to the repaired annular step
of `Prop_inheriting_bounds`. The constant precedes the metric, kernel, times,
points and Lipschitz function. The equal-time Dirac case is included.
-/

noncomputable section

universe u

open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Variance
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace RicciFlow.Bamler.Structure

/-- Explicit constant for the Gaussian integral estimate at a heat-kernel center. -/
def centerGaussianConstant (n : ℕ) (l c D A : ℝ) : ℝ :=
  Real.exp (Hn n / 12) * Real.gaussianAnnularConstant l c (c * D) A

/-- Positivity of the explicit center constant. -/
theorem centerGaussianConstant_pos (n : ℕ) (l c D A : ℝ) :
    0 < centerGaussianConstant n l c D A :=
  mul_pos (Real.exp_pos _) (Real.gaussianAnnularConstant_pos _ _ _ _)

/-- Joint continuity of the center constant on the exponent and Lipschitz domain. -/
theorem continuousOn_centerGaussianConstant (n : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ centerGaussianConstant
      n p.1 p.2.1 p.2.2.1 p.2.2.2) {p | 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2.1} := by
  have hm : Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦
      (p.1, p.2.1, p.2.1 * p.2.2.1, p.2.2.2)) := by fun_prop
  exact continuousOn_const.mul
    (Real.continuousOn_gaussianAnnularConstant.comp hm.continuousOn (fun _ hp ↦ hp))

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Explicit form of the corrected final integral estimate, using the actual
Riemannian metric, conjugate measure and Hn-center. -/
theorem integral_exp_sq_le_at_center_bound
    {l : ℝ} (hl₀ : 0 < l) (hl₁ : l < 1) (c : ℝ≥0) (hc : 0 < c)
    {D A : ℝ} (hD : 0 ≤ D) (hA : 0 ≤ A) :
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [CompactSpace M] [PreconnectedSpace M],
      ∀ (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
      (a b s t : ℝ),
      IsEvolvingHeatKernel g a b K → MetricFamilyLocallySmoothOn g a b →
      a ≤ s → t ≤ b →
      (∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
        -2 * ricciTensor (g q) y V V ≤ deriv (fun u ↦ (g u).inner y V V) q) →
      32 * (l / (1 - l)) * (c : ℝ) ^ 2 * (t - s) ≤ 1 →
      ∀ (x z p : M), IsHnCenter g K x t s z →
      ∀ (w : M → ℝ),
      (∀ y v, edist (w y) (w v) ≤ (c : ℝ≥0∞) * riemannianEDistOf (g s) y v) →
      (∀ y, 0 ≤ w y) → (riemannianEDistOf (g s) p z).toReal ≤ D →
      Integrable (fun y ↦ Real.exp (-(w y) ^ 2 +
        A * (riemannianEDistOf (g s) y z).toReal)) (conjugateKernelMeasure g K t x s) ∧
      (∫ y, Real.exp (-(w y) ^ 2 + A * (riemannianEDistOf (g s) y z).toReal)
        ∂conjugateKernelMeasure g K t x s) ≤
          centerGaussianConstant (Module.finrank ℝ E) l c D A * Real.exp (-l * (w p) ^ 2) := by
  let B := Real.exp (Hn (Module.finrank ℝ E) / 12)
  have hB : 0 < B := Real.exp_pos _
  have hB₁ : 1 ≤ B := Real.one_le_exp
    (div_nonneg (Hn_pos _).le (by norm_num))
  intro M _ _ _ _ _ _ g K a b s t hK hg has htb hSR hsmall x z p hz w hw hw₀ hp
  let : PseudoMetricSpace M := (g s).toPseudoMetricSpace
  let := hK.isProbabilityMeasure_conjugate has hz.1 htb x
  apply integral_exp_sq_le_gaussian_tail_bound hl₀ hl₁ c hc hD hA hB
    (conjugateKernelMeasure g K t x s) z p w hw hw₀ hp
  intro j
  have he : riemannianBallOf (g s) z j = Metric.ball z j := by
    ext y
    change edist z y < ENNReal.ofReal (j : ℝ) ↔ dist y z < j
    rw [edist_lt_ofReal, dist_comm]
  have ht : (conjugateKernelMeasure g K t x s).real (Metric.ball z j)ᶜ ≤
      B * Real.exp (-2 * (l / (1 - l)) * ((c : ℝ) * j) ^ 2) := by
    rcases hz.1.eq_or_lt with hst | hst
    · subst t
      have hzx := (isHnCenter_same_time_iff g K x z s).mp hz
      subst z
      by_cases hj : j = 0
      · subst j
        simpa [conjugateKernelMeasure_self, Measure.real] using hB₁
      · have hjp : 0 < (j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)
        have hm : conjugateKernelMeasure g K s x s (Metric.ball x j)ᶜ = 0 := by
          simp [conjugateKernelMeasure_self, hjp]
        rw [Measure.real, hm, ENNReal.toReal_zero]
        positivity
    · have hh := hz.gaussian_tail_epsilon hK hg has hst htb hSR
        (r := (j : ℝ)) (ε := 12) (Nat.cast_nonneg j) (by norm_num)
      rw [he] at hh
      have hexp : -(j : ℝ) ^ 2 / ((4 + 12) * (t - s)) ≤
          -2 * (l / (1 - l)) * ((c : ℝ) * j) ^ 2 := by
        apply (div_le_iff₀ (by positivity : 0 < (4 + 12) * (t - s))).mpr
        have hm := mul_le_mul_of_nonneg_right hsmall (sq_nonneg (j : ℝ))
        nlinarith
      exact hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hB.le)
  have ht' := ENNReal.ofReal_le_ofReal ht
  change ENNReal.ofReal ((conjugateKernelMeasure g K t x s (Metric.ball z j)ᶜ).toReal) ≤ _ at ht'
  rwa [ENNReal.ofReal_toReal (measure_ne_top _ _)] at ht'

/-- Uniform existential form, with the explicit positive constant selected
before the manifold, metric, kernel, times, points and test function. -/
theorem exists_integral_exp_sq_le_at_center
    {l : ℝ} (hl₀ : 0 < l) (hl₁ : l < 1) (c : ℝ≥0) (hc : 0 < c)
    {D A : ℝ} (hD : 0 ≤ D) (hA : 0 ≤ A) :
    ∃ C > 0, ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [CompactSpace M] [PreconnectedSpace M],
      ∀ (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
      (a b s t : ℝ),
      IsEvolvingHeatKernel g a b K → MetricFamilyLocallySmoothOn g a b →
      a ≤ s → t ≤ b →
      (∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
        -2 * ricciTensor (g q) y V V ≤ deriv (fun u ↦ (g u).inner y V V) q) →
      32 * (l / (1 - l)) * (c : ℝ) ^ 2 * (t - s) ≤ 1 →
      ∀ (x z p : M), IsHnCenter g K x t s z →
      ∀ (w : M → ℝ),
      (∀ y v, edist (w y) (w v) ≤ (c : ℝ≥0∞) * riemannianEDistOf (g s) y v) →
      (∀ y, 0 ≤ w y) → (riemannianEDistOf (g s) p z).toReal ≤ D →
      Integrable (fun y ↦ Real.exp (-(w y) ^ 2 +
        A * (riemannianEDistOf (g s) y z).toReal)) (conjugateKernelMeasure g K t x s) ∧
      (∫ y, Real.exp (-(w y) ^ 2 + A * (riemannianEDistOf (g s) y z).toReal)
        ∂conjugateKernelMeasure g K t x s) ≤ C * Real.exp (-l * (w p) ^ 2) := by
  exact ⟨centerGaussianConstant (Module.finrank ℝ E) l c D A,
    centerGaussianConstant_pos _ _ _ _ _, integral_exp_sq_le_at_center_bound hl₀ hl₁ c hc hD hA⟩

end RicciFlow.Bamler.Structure
