/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.CenterGaussian
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-!
# Scale-independent Gaussian comparison at an actual kernel center

Only the metric on the comparison slice is scaled. The conjugate measure
and its producing flow and heat kernel remain the original geometric objects.
The dimensionless coefficient is exactly the one in `CenterGaussian`.
-/

noncomputable section

open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Variance
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Gaussian integral comparison with length scale `r`. The constant is
independent of `r`, the flow, the center and the test function. Equal pole
and comparison times are allowed. -/
theorem integral_exp_sq_le_at_center_scaled_bound
    {l : ℝ} (hl₀ : 0 < l) (hl₁ : l < 1) (c : ℝ≥0) (hc : 0 < c)
    {D A r : ℝ} (hD : 0 ≤ D) (hA : 0 ≤ A) (hr : 0 < r)
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (htb : t ≤ b)
    (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u ↦ (g u).inner y V V) q)
    (hsmall : 32 * (l / (1 - l)) * (c : ℝ) ^ 2 * (t - s) ≤ r ^ 2)
    (x z p : M) (hz : IsHnCenter g K x t s z) (w : M → ℝ)
    (hw : ∀ y v, edist (w y) (w v) ≤ ENNReal.ofReal ((c : ℝ) / r) *
      riemannianEDistOf (g s) y v)
    (hw₀ : ∀ y, 0 ≤ w y) (hp : (riemannianEDistOf (g s) p z).toReal ≤ D * r) :
    Integrable (fun y ↦ Real.exp (-(w y) ^ 2 +
      (A / r) * (riemannianEDistOf (g s) y z).toReal)) (conjugateKernelMeasure g K t x s) ∧
    (∫ y, Real.exp (-(w y) ^ 2 + (A / r) * (riemannianEDistOf (g s) y z).toReal)
      ∂conjugateKernelMeasure g K t x s) ≤
        centerGaussianConstant (Module.finrank ℝ E) l c D A * Real.exp (-l * (w p) ^ 2) := by
  let B := Real.exp (Hn (Module.finrank ℝ E) / 12)
  have hB : 0 < B := Real.exp_pos _
  have hB₁ : 1 ≤ B := Real.one_le_exp
    (div_nonneg (Hn_pos _).le (by norm_num))
  let gm := scaleMetric (r⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hr)) (g s)
  let : PseudoMetricSpace M := gm.toPseudoMetricSpace
  let := hK.isProbabilityMeasure_conjugate has hz.1 htb x
  have he (y v : M) : riemannianEDistOf gm y v =
      ENNReal.ofReal r⁻¹ * riemannianEDistOf (g s) y v := by
    rw [edistOf_scale, Real.sqrt_sq (inv_nonneg.mpr hr.le)]
  have hd (y v : M) : dist y v = r⁻¹ * (riemannianEDistOf (g s) y v).toReal := by
    change (riemannianEDistOf gm y v).toReal = _
    rw [he, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hr.le)]
  have hw' : LipschitzWith c w := by
    intro y v
    change edist (w y) (w v) ≤ (c : ℝ≥0∞) * riemannianEDistOf gm y v
    rw [he, ← mul_assoc, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul c.coe_nonneg]
    simpa only [div_eq_mul_inv] using hw y v
  have hp' : dist p z ≤ D := by
    rw [hd, mul_comm]
    exact (div_le_iff₀ hr).mpr hp
  have htail (j : ℕ) : conjugateKernelMeasure g K t x s (Metric.ball z j)ᶜ ≤
      ENNReal.ofReal (B * Real.exp (-2 * (l / (1 - l)) * ((c : ℝ) * j) ^ 2)) := by
    have hball : riemannianBallOf (g s) z (r * j) = Metric.ball z j := by
      have hh := riemannianBallOf_scaleMetric (r⁻¹ ^ 2)
        (sq_pos_of_pos (inv_pos.mpr hr)) (g s) z (r * j)
      rw [Real.sqrt_sq (inv_nonneg.mpr hr.le), ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul] at hh
      rw [← hh]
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
          (r := r * j) (ε := 12) (by positivity) (by norm_num)
        rw [hball] at hh
        have hexp : -(r * (j : ℝ)) ^ 2 / ((4 + 12) * (t - s)) ≤
            -2 * (l / (1 - l)) * ((c : ℝ) * j) ^ 2 := by
          apply (div_le_iff₀ (by positivity : 0 < (4 + 12) * (t - s))).mpr
          have hm := mul_le_mul_of_nonneg_right hsmall (sq_nonneg (j : ℝ))
          nlinarith
        exact hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hB.le)
    have ht' := ENNReal.ofReal_le_ofReal ht
    change ENNReal.ofReal ((conjugateKernelMeasure g K t x s (Metric.ball z j)ᶜ).toReal) ≤ _ at ht'
    rwa [ENNReal.ofReal_toReal (measure_ne_top _ _)] at ht'
  have hb := integral_exp_sq_le_gaussian_tail_bound hl₀ hl₁ c hc hD hA hB
    (conjugateKernelMeasure g K t x s) z p w hw' hw₀ hp' htail
  simpa only [hd, div_eq_mul_inv, mul_assoc, centerGaussianConstant, B] using hb

end RicciFlow.Bamler.Structure
