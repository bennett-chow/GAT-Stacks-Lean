/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu and Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CompactFixedPolePairing
import RicciFlow.Analysis.Heat.Evolving.CompactFixedPoleResidual
import RicciFlow.Analysis.Heat.Evolving.CompactFixedPoleLimits
import RicciFlow.Analysis.Integration.Integral.PowerBound

/-! # Fixed-pole compact-parametrix estimate for a heat row of mass at most one

This is the local-chart form of Peng Lu's compact fixed-pole Duhamel argument.
Only the pairing derivative and its two weak endpoint limits are needed. -/
noncomputable section
open Set Filter Manifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Integration.Integral
open scoped ContDiff Topology Manifold
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A locally smooth positive adjoint row with terminal mass at its pole and
past mass bounded by one has the finite-parametrix pointwise error estimate. -/
theorem compact_fixedPole_subprobability_bound
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {u : ℝ → M → ℝ} {a b s t A B α : ℝ} (x y : M)
    (hg : MetricFamilyLocallySmoothOn g a b) (hK : KernelSmoothOn (I := I) K a b)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ioc s b ×ˢ univ))
    {Q : Set M} (hQ : IsCompact Q) (hzero : ∀ r ∈ Ioc s b, ∀ z ∉ Q, u r z = 0)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hadjoint : ∀ r ∈ Ioo s t, ∀ z,
      HasDerivWithinAt (fun q => K x t z q)
        (-sliceLaplacian g r (fun w => K x t w r) z -
          volumeRateWithin g a b r z * K x t z r) (Icc a t) r)
    (hmass : ∀ r ∈ Ioo s t,
      Integrable (fun z => K x t z r) (riemannianVolumeMeasure I M (g r)) ∧
      (∀ z, 0 ≤ K x t z r) ∧ (∫ z, K x t z r ∂riemannianVolumeMeasure I M (g r)) ≤ 1)
    (hweakK : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      Tendsto (fun r => ∫ z, K x t z r * f z ∂riemannianVolumeMeasure I M (g r))
        (𝓝[Ico a t] t) (𝓝 (f x)))
    (hB : 0 ≤ B)
    (huMass : ∀ᶠ r in 𝓝[Ioc s b] s, Integrable (u r) (riemannianVolumeMeasure I M (g r)) ∧
      (∫ z, |u r z| ∂riemannianVolumeMeasure I M (g r)) ≤ B)
    (hweakU : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      Tendsto (fun r => ∫ z, u r z * f z ∂riemannianVolumeMeasure I M (g r))
        (𝓝[Ioc s b] s) (𝓝 (f y)))
    (hα : -1 < α)
    (hR : ∀ r ∈ Ioo s t, ∀ z, |fixedPoleResidual g u s b z r| ≤ A * (r - s) ^ α) :
    |K x t y s - u t x| ≤ A / (α + 1) * (t - s) ^ (α + 1) := by
  let D (r : ℝ) := ∫ z, K x t z r * fixedPoleResidual g u s b z r
    ∂riemannianVolumeMeasure I M (g r)
  have hb (r : ℝ) (hr : r ∈ Ioo s t) : |D r| ≤ A * (r - s) ^ α := by
    have hn := norm_integral_le_of_norm_le
      (f := fun z => K x t z r * fixedPoleResidual g u s b z r)
      ((hmass r hr).1.mul_const (A * (r - s) ^ α)) (Eventually.of_forall fun z => by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg ((hmass r hr).2.1 z), Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hR r hr z) ((hmass r hr).2.1 z))
    rw [Real.norm_eq_abs,integral_mul_const] at hn
    exact hn.trans ((mul_le_mul_of_nonneg_right (hmass r hr).2.2
      ((abs_nonneg _).trans (hR r hr x))).trans_eq (one_mul _))
  have hc : ContinuousOn D (Ioo s t) :=
    compact_fixedPole_residual_pairing_continuousOn hg hK hu has htb x hQ hzero
  obtain ⟨hi, hbound⟩ := integrableOn_and_abs_integral_le_of_power_bound hst.le hα
    (hc.aestronglyMeasurable measurableSet_Ioo) hb
  have hder (r : ℝ) (hr : r ∈ Ioo s t) :
      HasDerivAt (fun q => ∫ z, K x t z q * u q z
        ∂riemannianVolumeMeasure I M (g q)) (D r) r :=
    compact_fixedPole_pairing_hasDerivAt x hg hK hadjoint hu has htb hr hQ hzero
  have hleft := compact_fixedPole_pairing_tendsto_initial hK hQ hzero hB huMass
    hweakU has hst htb x
  have hm : ∀ r ∈ Ioo s t,
      Integrable (fun z => K x t z r) (riemannianVolumeMeasure I M (g r)) ∧
      (∫ z, |K x t z r| ∂riemannianVolumeMeasure I M (g r)) ≤ 1 := by
    intro r hr
    refine ⟨(hmass r hr).1, ?_⟩
    simpa only [abs_of_nonneg ((hmass r hr).2.1 _)] using (hmass r hr).2.2
  have hright := compact_fixedPole_pairing_tendsto_terminal hu hQ hzero has hst htb x hm hweakK
  rw [nhdsWithin_Ioo_eq_nhdsGT hst] at hleft
  rw [nhdsWithin_Ioo_eq_nhdsLT hst] at hright
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hst hder
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hst.le).mpr hi) hleft hright
  rw [intervalIntegral.integral_of_le hst.le, integral_Ioc_eq_integral_Ioo] at hFTC
  have he : K x t y s - u t x = -(∫ r in Ioo s t, D r) := by linarith only [hFTC]
  rw [he, abs_neg]
  exact hbound

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
