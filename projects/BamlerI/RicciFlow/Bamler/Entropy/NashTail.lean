/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.NashMoments
import RicciFlow.Bamler.Variance.Centers
import RicciFlow.MeasureTheory.Integral.SqrtProducts

/-!
# Restricted negative Nash entropy moments

Cauchy–Schwarz and the actual second exponential moment bound control the
negative entropy weight on a set by the square root of its conjugate heat
probability. The reference time remains the original `s`, and `r = t` is
included through the existing Dirac probability and moment theorem.

This is the tail ingredient in Bamler I, arXiv:2008.07093v3,
`Thm_HK_Linfty_bound`. It avoids a separate distance-tail integration argument.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Variance
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Restricting the actual conjugate probability gains the square root of
the set's mass. The scalar lower bound is at the original entropy reference
`s`; both original slab faces and the common-slice endpoint `r = t` remain
available. The measure-restriction argument works for every set. -/
theorem setIntegral_exp_neg_pointedNashEntropy_le
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s r t : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hsr : s < r) (hrt : r ≤ t) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y) (x : M) (A : Set M) :
    (∫ y in A, Real.exp (-pointedNashEntropy S.family.metric K s r y)
      ∂conjugateKernelMeasure S.family.metric K t x r) ≤
      Real.sqrt ((conjugateKernelMeasure S.family.metric K t x r).real A) *
        Real.exp (-pointedNashEntropy S.family.metric K s t x +
          2 * (t - r) * ((Module.finrank ℝ E : ℝ) / (2 * (r - s)) - Rmin)) := by
  let f := pointedNashEntropy S.family.metric K s r
  let ν := conjugateKernelMeasure S.family.metric K t x r
  let L := (Module.finrank ℝ E : ℝ) / (2 * (r - s)) - Rmin
  let c := -pointedNashEntropy S.family.metric K s t x + 2 * (t - r) * L
  let := hK.isProbabilityMeasure_conjugate (has.trans hsr.le) hrt htb x
  have hf := pointedNashEntropy_contMDiff hK has hsr (hrt.trans htb)
  have hi : Integrable (fun y => Real.exp (-2 * f y)) ν :=
    (Real.continuous_exp.comp (continuous_const.mul hf.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hhalf (y : M) : Real.sqrt (Real.exp (-2 * f y)) = Real.exp (-f y) := by
    rw [← Real.exp_half]
    congr 1
    ring
  have hcs := integral_sqrt_mul_sqrt_le (μ := ν.restrict A)
    (integrable_const (1 : ℝ)) (hi.mono_measure Measure.restrict_le_self)
    (fun _ => zero_le_one) (fun y => (Real.exp_pos (-2 * f y)).le)
  have hcs' : (∫ y in A, Real.exp (-f y) ∂ν) ≤
      Real.sqrt (ν.real A) * Real.sqrt (∫ y in A, Real.exp (-2 * f y) ∂ν) := by
    simpa only [Real.sqrt_one, one_mul, hhalf, integral_const,
      measureReal_restrict_apply_univ, smul_eq_mul, mul_one] using hcs
  have hmoment := integral_exp_neg_pointedNashEntropy_le S hS hK hg hflow hcarrier
    has hsr hrt htb hn Rmin hR x (p := 2) (by norm_num)
  change (∫ y, Real.exp (-2 * f y) ∂ν) ≤
    Real.exp (-2 * pointedNashEntropy S.family.metric K s t x + (t - r) * 2 ^ 2 * L)
      at hmoment
  have hmoment' : (∫ y, Real.exp (-2 * f y) ∂ν) ≤ Real.exp (2 * c) :=
    hmoment.trans_eq (congrArg Real.exp (by dsimp [c]; ring))
  have hset : (∫ y in A, Real.exp (-2 * f y) ∂ν) ≤
      ∫ y, Real.exp (-2 * f y) ∂ν :=
    setIntegral_le_integral hi (Filter.Eventually.of_forall
      (fun y => (Real.exp_pos (-2 * f y)).le))
  have hsqrt := Real.sqrt_le_sqrt (hset.trans hmoment')
  rw [← Real.exp_half, show 2 * c / 2 = c by ring] at hsqrt
  exact hcs'.trans (mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _))

/-- Outside an actual `H_n`-center ball at the intermediate metric, the
negative entropy weight gains `sqrt (A⁻¹)`. The positive gap `r < t` is
essential for the open-ball mass estimate. Entropy remains referenced to `s`. -/
theorem setIntegral_compl_exp_neg_pointedNashEntropy_le_of_isHnCenter
    [PreconnectedSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s r t A : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hsr : s < r) (hrt : r < t) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y) {x z : M}
    (hz : IsHnCenter S.family.metric K x t r z) (hA : 0 < A) :
    (∫ y in (riemannianBallOf (S.family.metric r) z
        (Real.sqrt (A * (Hn (Module.finrank ℝ E) * (t - r)))))ᶜ,
      Real.exp (-pointedNashEntropy S.family.metric K s r y)
        ∂conjugateKernelMeasure S.family.metric K t x r) ≤
      Real.sqrt (A⁻¹) * Real.exp (-pointedNashEntropy S.family.metric K s t x +
        2 * (t - r) * ((Module.finrank ℝ E : ℝ) / (2 * (r - s)) - Rmin)) := by
  let ν := conjugateKernelMeasure S.family.metric K t x r
  let Ω := riemannianBallOf (S.family.metric r) z
    (Real.sqrt (A * (Hn (Module.finrank ℝ E) * (t - r))))
  let := hK.isProbabilityMeasure_conjugate (has.trans hsr.le) hrt.le htb x
  let : PseudoMetricSpace M := (S.family.metric r).toPseudoMetricSpace
  let : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
  have hball (R : ℝ) : riemannianBallOf (S.family.metric r) z R = Metric.ball z R := by
    ext y
    change edist z y < ENNReal.ofReal R ↔ dist y z < R
    rw [edist_lt_ofReal, dist_comm]
  have hΩ : MeasurableSet Ω := by
    dsimp only [Ω]
    rw [hball]
    exact measurableSet_ball
  have hmass := hz.one_sub_inv_le_ball hK (has.trans hsr.le) hrt htb hA
  change 1 - A⁻¹ ≤ ν.real Ω at hmass
  have htail : ν.real Ωᶜ ≤ A⁻¹ := by
    rw [measureReal_compl hΩ, probReal_univ]
    linarith
  have h := setIntegral_exp_neg_pointedNashEntropy_le S hS hK hg hflow hcarrier
    has hsr hrt.le htb hn Rmin hR x Ωᶜ
  exact h.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt htail)
    (Real.exp_pos _).le)

end RicciFlow.Bamler.Entropy
