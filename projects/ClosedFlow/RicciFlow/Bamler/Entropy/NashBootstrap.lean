/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.NashMoments
import RicciFlow.Analysis.Heat.Evolving.Poincare
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelEvolution
import RicciFlow.Analysis.Heat.Evolving.KernelUniformBound
import RicciFlow.Bamler.Entropy.Signs

/-!
# Entropy-weighted gradient estimates

An entropy-weighted bound on an earlier heat slice gives the corresponding
gradient bound at a later time. Reverse Poincare and the negative exponential
Nash moment supply the estimate, with the same original entropy reference.
This is the gradient step in the proof of Bamler I, `Thm_HK_Linfty_bound`.
The bootstrap coefficient remains an input here; its universal bound is a
separate theorem.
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

/-- Reverse Poincare with an entropy-weighted earlier-data bound. All metric
gradients are at the later time; the entropy reference remains `s`. -/
theorem kernelEvolution_gradient_sq_le_of_entropy_bound
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s r t : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hsr : s < r) (hrt : r < t) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y)
    (φ : M → ℝ) (hφ : Continuous φ) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ y, |φ y| ≤ B *
      Real.exp (-pointedNashEntropy S.family.metric K s r y)) (x : M) :
    2 * (t - r) * (S.family.metric t).inner x
      (gradientFun (S.family.metric t) (kernelEvolution S.family.metric K r φ t) x)
      (gradientFun (S.family.metric t) (kernelEvolution S.family.metric K r φ t) x) ≤
      B ^ 2 * Real.exp (-2 * pointedNashEntropy S.family.metric K s t x +
        4 * (t - r) * ((Module.finrank ℝ E : ℝ) / (2 * (r - s)) - Rmin)) := by
  let ν := conjugateKernelMeasure S.family.metric K t x r
  let := hK.isProbabilityMeasure_conjugate (has.trans hsr.le) hrt.le htb x
  have hSR (q : ℝ) (hq : q ∈ Ioo r t) (y : M) (v : TangentSpace I y) :
      -2 * ricciTensor (S.family.metric q) y v v ≤
        deriv (fun u => (S.family.metric u).inner y v v) q := by
    have h := metricDerivAt S hS
      ⟨q, hflow ⟨(has.trans hsr.le).trans_lt hq.1, hq.2.trans_le htb⟩⟩ y v v
    change HasDerivAt _ (-2 * metricRicciAt (S.family.metric q) y (vec2 v v)) q at h
    simpa only [metricRicciAt_apply_eq_ricciTensor] using h.deriv.ge
  have hp := kernelEvolution_reverse_poincare hK hg (has.trans hsr.le)
    hrt htb φ hφ hSR x
  have hv := ProbabilityTheory.variance_le_expectation_sq (μ := ν)
    hφ.aestronglyMeasurable
  have hf := (pointedNashEntropy_contMDiff hK has hsr (hrt.le.trans htb)).continuous
  have hi₁ : Integrable (fun y => (φ y) ^ 2) ν :=
    (hφ.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi₂ : Integrable (fun y => B ^ 2 *
      Real.exp (-2 * pointedNashEntropy S.family.metric K s r y)) ν :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul hf))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hb : (∫ y, (φ y) ^ 2 ∂ν) ≤
      B ^ 2 * ∫ y, Real.exp (-2 * pointedNashEntropy S.family.metric K s r y) ∂ν := by
    rw [← integral_const_mul]
    apply integral_mono hi₁ hi₂
    intro y
    have hh := (sq_le_sq₀ (abs_nonneg (φ y))
      (mul_nonneg hB (Real.exp_pos _).le)).mpr (hbound y)
    rw [sq_abs, mul_pow] at hh
    have he : Real.exp (-pointedNashEntropy S.family.metric K s r y) ^ 2 =
        Real.exp (-2 * pointedNashEntropy S.family.metric K s r y) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rwa [he] at hh
  have hm := integral_exp_neg_pointedNashEntropy_le S hS hK hg hflow hcarrier
    has hsr hrt.le htb hn Rmin hR x (p := 2) (by norm_num)
  have hm' := mul_le_mul_of_nonneg_left hm (sq_nonneg B)
  rw [show (t - r) * (2 : ℝ) ^ 2 = 4 * (t - r) by ring] at hm'
  exact (hp.trans (hv.trans hb)).trans hm'

/-- Applying the previous estimate to an actual fixed-pole heat slice gives
the entropy-weighted gradient of that same original kernel. -/
theorem kernel_gradient_sq_le_of_entropy_bound
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s r t : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hsr : s < r) (hrt : r < t) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y)
    (z : M) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ y, |K y r z s| ≤ B *
      Real.exp (-pointedNashEntropy S.family.metric K s r y)) (x : M) :
    2 * (t - r) * (S.family.metric t).inner x
      (gradientFun (S.family.metric t) (fun y => K y t z s) x)
      (gradientFun (S.family.metric t) (fun y => K y t z s) x) ≤
      B ^ 2 * Real.exp (-2 * pointedNashEntropy S.family.metric K s t x +
        4 * (t - r) * ((Module.finrank ℝ E : ℝ) / (2 * (r - s)) - Rmin)) := by
  have h := kernelEvolution_gradient_sq_le_of_entropy_bound S hS hK hg hflow hcarrier
    has hsr hrt htb hn Rmin hR (fun y => K y r z s)
    (hK.classicalCore.spatialSmooth s r has hsr (hrt.le.trans htb) z).continuous hB hbound x
  have he : kernelEvolution S.family.metric K r (fun y => K y r z s) t =
      fun y => K y t z s := by
    funext y
    exact hK.classicalCore.evolution_fixed_pole has hsr hrt.le htb z y
  rwa [he] at h

/-- A finite positive starting coefficient for the entropy-normalized kernel
bootstrap, chosen before all times and poles. This coefficient may depend on
the fixed metric slab; no dimensional bound is asserted here. -/
theorem exists_entropy_normalized_kernel_bound [NeZero (Module.finrank ℝ E)]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K) (hab : a < b)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier) :
    ∃ Z > 0, ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x y : M,
      (t - s) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (pointedNashEntropy S.family.metric K s t x) * |K x t y s| ≤ Z := by
  obtain ⟨C, hC, hbound⟩ := hK.exists_uniform_normalized_bound hab hg
  refine ⟨C + 1, by linarith, ?_⟩
  intro s t has hst htb x y
  have hN := pointedNashEntropy_nonpos S hS hK hg htb
    (fun q hq => hflow ⟨hq.1, hq.2.trans_le htb⟩)
    (fun q hq => hcarrier ⟨hq.1, hq.2.trans htb⟩)
    (τ := t - s) ⟨sub_pos.mpr hst, by linarith⟩ x
  have hts : t - (t - s) = s := by ring
  rw [hts] at hN
  have he : Real.exp (pointedNashEntropy S.family.metric K s t x) ≤ 1 := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hN
  have hp : 0 ≤ (t - s) ^ ((Module.finrank ℝ E : ℝ) / 2) :=
    (Real.rpow_pos_of_pos (sub_pos.mpr hst) _).le
  calc
    _ ≤ (t - s) ^ ((Module.finrank ℝ E : ℝ) / 2) * 1 * |K x t y s| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hp) (abs_nonneg _)
    _ = (t - s) ^ ((Module.finrank ℝ E : ℝ) / 2) * |K x t y s| := by rw [mul_one]
    _ ≤ C := hbound s t has hst htb x y
    _ ≤ C + 1 := by linarith

end RicciFlow.Bamler.Entropy
