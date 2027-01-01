/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.PointedScaledPotential
import RicciFlow.Bamler.Entropy.PointedScalarSolitonIntegral
import RicciFlow.Analysis.Heat.Evolving.KernelExpectationLocal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Cross-pole evolution and propagation of the scaled potential mean -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The scaled potential from the U-pole differentiates against the actual
T-pole measure to the negative U-pole bracket minus n/2. The terminal times
need not be ordered. Smoothness is used only before both poles. -/
theorem integral_scaled_cross_potential_hasDerivAt
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b t T U : ℝ} (hflow : Ioo a U ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hat : a < t) (htT : t < T) (htU : t < U) (hTb : T ≤ b) (hUb : U ≤ b)
    (p q : M) :
    HasDerivAt (fun s => (U - s) * (∫ x, kernelPotential S.base.metric K s U q x
      ∂conjugateKernelMeasure S.base.metric K T p s))
      (∫ x, -perelmanDifferentialBracket (S.base.metric t) (U - t)
        (kernelPotential S.base.metric K t U q) x - (Module.finrank ℝ E : ℝ) / 2
          ∂conjugateKernelMeasure S.base.metric K T p t) t := by
  let V := Ioo a (min T U)
  have hVT : V ⊆ Ioo a T := fun s hs => ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
  have hVU : V ⊆ Ico a U := fun s hs => ⟨hs.1.le, hs.2.trans_le (min_le_right _ _)⟩
  have htV : t ∈ V := ⟨hat, lt_min htT htU⟩
  have hf := (kernelPotential_contMDiffOn_earlier hK hUb q).mono
    (prod_mono hVU Subset.rfl)
  have hψ : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun z : ℝ × M => (U - z.1) * kernelPotential S.base.metric K z.1 U q z.2)
      (V ×ˢ univ) := (contMDiffOn_const.sub contMDiff_fst.contMDiffOn).mul hf
  have hd := conjugateKernelMeasure_integral_hasDerivAt_on hg hK isOpen_Ioo hVT htV hTb p
    (ψ := fun s x => (U - s) * kernelPotential S.base.metric K s U q x) hψ
  simp only [integral_const_mul] at hd
  apply hd.congr_deriv
  apply integral_congr_ae
  filter_upwards with x
  exact scaled_kernelPotential_heat_eq_bracket S hS hflow hg hK ⟨hat, htU⟩ hUb q x

/-- Weighted scalar-soliton errors from one pole have continuous means
against another pole before both terminal times. This proves time
integrability for both the bracket and scalar-trace error consumers. -/
theorem integral_exp_cross_potential_scalar_soliton_error_continuousOn
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b T U : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b) (hTb : T ≤ b) (hUb : U ≤ b)
    (hcarrier : Ioo a U ⊆ J.carrier) (p q : M) (W c α : ℝ) :
    ContinuousOn (fun t =>
      let f := kernelPotential S.base.metric K t U q
      ∫ x, |perelmanDifferentialBracket (S.base.metric t) (U - t) f x - W -
        c * kernelSolitonTrace S.base.metric K t U q x| * Real.exp (α * f x)
          ∂conjugateKernelMeasure S.base.metric K T p t) (Ioo a (min T U)) := by
  by_cases ha : a < min T U
  · let V := Ioo a (min T U)
    have hVU : V ⊆ Ioo a U := fun s hs => ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩
    have hVT : V ⊆ Icc a T := fun s hs => ⟨hs.1.le, (hs.2.trans_le (min_le_left _ _)).le⟩
    have hf := ((kernelPotential_contMDiffOn_earlier hK hUb q).mono
      (prod_mono (hVU.trans Ioo_subset_Ico_self) Subset.rfl)).continuousOn
    have hw := (kernelPotential_bracket_continuousOn S hS hK hg hUb hcarrier q).mono
      (prod_mono hVU Subset.rfl)
    have ht := (kernelSolitonTrace_continuousOn S hS hK hg hUb hcarrier q).mono
      (prod_mono hVU Subset.rfl)
    let F : ℝ → M → ℝ := fun t x =>
      |perelmanDifferentialBracket (S.base.metric t) (U - t)
        (kernelPotential S.base.metric K t U q) x - W -
          c * kernelSolitonTrace S.base.metric K t U q x| *
            Real.exp (α * kernelPotential S.base.metric K t U q x)
    have hF : ContinuousOn (Function.uncurry F) (V ×ˢ univ) :=
      ((hw.sub continuousOn_const).sub (continuousOn_const.mul ht)).abs.mul
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hf))
    exact hK.continuousOn_conjugate_moving_integral hg
      (ha.trans_le (min_le_left _ _)) hTb p hVT F hF
  · simp only [Ioo_eq_empty_of_le (not_lt.mp ha), continuousOn_empty]

/-- The scaled cross-potential mean grows by at most the exact anchor
term plus the actual time integral of the absolute bracket error.
Spatial and time integrability are derived, not assumed. -/
theorem integral_scaled_cross_potential_le_add_error
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b u v T U W : ℝ} (hflow : Ioo a U ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hau : a < u) (huv : u ≤ v) (hvT : v < T) (hvU : v < U)
    (hTb : T ≤ b) (hUb : U ≤ b) (p q : M) :
    (U - v) * (∫ x, kernelPotential S.base.metric K v U q x
      ∂conjugateKernelMeasure S.base.metric K T p v) ≤
    (U - u) * (∫ x, kernelPotential S.base.metric K u U q x
      ∂conjugateKernelMeasure S.base.metric K T p u) +
    (v - u) * (-(Module.finrank ℝ E : ℝ) / 2 - W) +
    (∫ t in u..v, ∫ x,
      |perelmanDifferentialBracket (S.base.metric t) (U - t)
        (kernelPotential S.base.metric K t U q) x - W|
          ∂conjugateKernelMeasure S.base.metric K T p t) := by
  let P := fun t => (U - t) * (∫ x, kernelPotential S.base.metric K t U q x
    ∂conjugateKernelMeasure S.base.metric K T p t)
  let G := fun t => ∫ x,
    |perelmanDifferentialBracket (S.base.metric t) (U - t)
      (kernelPotential S.base.metric K t U q) x - W|
        ∂conjugateKernelMeasure S.base.metric K T p t
  let A := -(Module.finrank ℝ E : ℝ) / 2 - W
  have ht (t : ℝ) (h : t ∈ Icc u v) : t ∈ Ioo a (min T U) :=
    ⟨hau.trans_le h.1, lt_min (h.2.trans_lt hvT) (h.2.trans_lt hvU)⟩
  have hGc : ContinuousOn G (Icc u v) := by
    have hc := (integral_exp_cross_potential_scalar_soliton_error_continuousOn
      S hS hK hg hTb hUb (hflow.trans J.regular_subset) p q W 0 0).mono
        (fun t h => ht t h)
    simpa only [zero_mul, sub_zero, Real.exp_zero, mul_one] using hc
  have hGi := hGc.integrableOn_Icc (μ := volume)
  have hPd (t : ℝ) (h : t ∈ Icc u v) : DifferentiableAt ℝ P t :=
    (integral_scaled_cross_potential_hasDerivAt S hS hflow hg hK
      (ht t h).1 (h.2.trans_lt hvT) (h.2.trans_lt hvU) hTb hUb p q).differentiableAt
  have hbound (t : ℝ) (h : t ∈ Icc u v) : deriv P t ≤ A + G t := by
    let ν := conjugateKernelMeasure S.base.metric K T p t
    let w := fun x => perelmanDifferentialBracket (S.base.metric t) (U - t)
      (kernelPotential S.base.metric K t U q) x
    let : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate
      (ht t h).1.le (h.2.trans_lt hvT).le hTb p
    have hwc : Continuous w := (perelmanDifferentialBracket_contMDiff _ _
      (kernelPotential_contMDiff hK (ht t h).1.le (h.2.trans_lt hvU) hUb q)).continuous
    have hi {f : M → ℝ} (hf : Continuous f) : Integrable f ν :=
      hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hd := integral_scaled_cross_potential_hasDerivAt S hS hflow hg hK
      (ht t h).1 (h.2.trans_lt hvT) (h.2.trans_lt hvU) hTb hUb p q
    rw [hd.deriv]
    change (∫ x, -w x - (Module.finrank ℝ E : ℝ) / 2 ∂ν) ≤
      A + ∫ x, |w x - W| ∂ν
    calc
      _ ≤ ∫ x, A + |w x - W| ∂ν := by
        apply integral_mono (hi (hwc.neg.sub continuous_const))
          (hi (continuous_const.add ((hwc.sub continuous_const).abs)))
        intro x
        change -w x - (Module.finrank ℝ E : ℝ) / 2 ≤ A + |w x - W|
        have hh := neg_le_abs (w x - W)
        dsimp only [A]
        linarith only [hh]
      _ = _ := by
        erw [integral_add (integrable_const A) (hi ((hwc.sub continuous_const).abs))]
        simp only [integral_const, probReal_univ, one_smul, Pi.sub_apply]
  have hFTC := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le huv
    (fun t h => (hPd t h).continuousAt.continuousWithinAt)
    (fun t h => (hPd t (Ioo_subset_Icc_self h)).hasDerivAt.hasDerivWithinAt)
    ((integrable_const A).add hGi) (fun t h => hbound t (Ioo_subset_Icc_self h))
  simp only [Pi.add_apply] at hFTC
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (hGc.intervalIntegrable_of_Icc huv), intervalIntegral.integral_const, smul_eq_mul] at hFTC
  change P v ≤ P u + (v - u) * A + ∫ t in u..v, G t
  linarith only [hFTC]

end RicciFlow.Bamler.Entropy
