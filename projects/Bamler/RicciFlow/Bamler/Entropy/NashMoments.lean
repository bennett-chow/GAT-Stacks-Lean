/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.NashRicci
import RicciFlow.Analysis.Heat.Evolving.Concentration

/-!
# Exponential Nash entropy moments

The spatial Nash gradient bound and heat-kernel concentration control the
exponential of earlier Nash entropy under a later conjugate probability.
The subsolution inequality replaces the earlier expectation by later entropy.
This supplies the entropy-weighted moment used in Bamler I's proof of
`Thm_HK_Linfty_bound`, without any background-dependent Gaussian constant.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Exponential oscillation between later entropy and earlier entropy sampled
by its conjugate kernel. The common-slice endpoint is the Dirac identity. -/
theorem pointedNashEntropy_exponential_oscillation_le
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s r t : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hsr : s < r) (hrt : r ≤ t) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y) (x : M)
    {p : ℝ} (hp : 0 ≤ p) :
    (∫ y, Real.exp (p * (pointedNashEntropy S.family.metric K s t x -
      pointedNashEntropy S.family.metric K s r y))
      ∂conjugateKernelMeasure S.family.metric K t x r) ≤
      Real.exp ((t - r) * p ^ 2 *
        ((Module.finrank ℝ E : ℝ) / (2 * (r - s)) - Rmin)) := by
  by_cases hrt' : r = t
  · subst t
    simp [conjugateKernelMeasure_self]
  have hrt0 := lt_of_le_of_ne hrt hrt'
  let f := pointedNashEntropy S.family.metric K s r
  let ν := conjugateKernelMeasure S.family.metric K t x r
  let := hK.isProbabilityMeasure_conjugate (has.trans hsr.le) hrt htb x
  let A := (Module.finrank ℝ E : ℝ) / (2 * (r - s)) - Rmin
  have hf := pointedNashEntropy_contMDiff hK has hsr (hrt.trans htb)
  have hgrad (y : M) : (S.family.metric r).inner y
      (gradientFun (S.family.metric r) f y) (gradientFun (S.family.metric r) f y) ≤ A :=
    pointedNashEntropy_gradient_sq_le S hS hK hg hflow hcarrier
      has hsr (hrt.trans htb) hn y Rmin hR
  have hA : 0 ≤ A :=
    (metric_inner_self_nonneg (S.family.metric r) x _).trans (hgrad x)
  have hSR (q : ℝ) (hq : q ∈ Ioo a b) (y : M) (v : TangentSpace I y) :
      -2 * ricciTensor (S.family.metric q) y v v ≤
        deriv (fun u => (S.family.metric u).inner y v v) q := by
    have h := metricDerivAt S hS ⟨q, hflow hq⟩ y v v
    change HasDerivAt _ (-2 * metricRicciAt (S.family.metric q) y (vec2 v v)) q at h
    simpa only [metricRicciAt_apply_eq_ricciTensor] using h.deriv.ge
  have hm := pointedNashEntropy_le_expectation hK has hg hsr hrt htb
    (fun q hq => hSR q ⟨has.trans_lt hq.1, hq.2.trans_le htb⟩) x
  have hc := conjugateKernel_centered_exp_le_of_gradient_bound hK hg
    (has.trans hsr.le) hrt0 htb
    (fun q hq => hSR q ⟨(has.trans hsr.le).trans_lt hq.1, hq.2.trans_le htb⟩)
    f hf (L := Real.sqrt A)
    (fun y => by simpa only [Real.sq_sqrt hA] using hgrad y) x (-p)
  rw [Real.sq_sqrt hA, neg_sq] at hc
  have hi₁ : Integrable (fun y => Real.exp
      (p * (pointedNashEntropy S.family.metric K s t x - f y))) ν :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub hf.continuous))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi₂ : Integrable (fun y => Real.exp (-p * (f y - ∫ z, f z ∂ν))) ν :=
    (Real.continuous_exp.comp
      (continuous_const.mul (hf.continuous.sub continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∫ y, Real.exp (-p * (f y - ∫ z, f z ∂ν)) ∂ν := by
      apply integral_mono hi₁ hi₂
      intro y
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_left hm hp
      change p * pointedNashEntropy S.family.metric K s t x ≤
        p * (∫ z, f z ∂ν) at hh
      linarith
    _ ≤ Real.exp ((t - r) * A * p ^ 2) := hc
    _ = _ := congrArg Real.exp (by dsimp [A]; ring)

/-- The unnormalized negative entropy moment, with explicit dimensional and
earlier-slice scalar dependence. -/
theorem integral_exp_neg_pointedNashEntropy_le
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s r t : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hsr : s < r) (hrt : r ≤ t) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y) (x : M)
    {p : ℝ} (hp : 0 ≤ p) :
    (∫ y, Real.exp (-p * pointedNashEntropy S.family.metric K s r y)
      ∂conjugateKernelMeasure S.family.metric K t x r) ≤
      Real.exp (-p * pointedNashEntropy S.family.metric K s t x +
        (t - r) * p ^ 2 * ((Module.finrank ℝ E : ℝ) / (2 * (r - s)) - Rmin)) := by
  have h := pointedNashEntropy_exponential_oscillation_le S hS hK hg hflow hcarrier
    has hsr hrt htb hn Rmin hR x hp
  calc
    _ = Real.exp (-p * pointedNashEntropy S.family.metric K s t x) *
        (∫ y, Real.exp (p * (pointedNashEntropy S.family.metric K s t x -
          pointedNashEntropy S.family.metric K s r y))
          ∂conjugateKernelMeasure S.family.metric K t x r) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq
      (Real.exp_add _ _).symm

end RicciFlow.Bamler.Entropy
