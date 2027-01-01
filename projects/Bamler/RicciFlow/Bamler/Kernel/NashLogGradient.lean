/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Kernel.NashColumnL2
import RicciFlow.Analysis.Heat.Evolving.EntropyDerivative
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelCompletion
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelEvolution

/-!
# Entropy-normalized logarithmic gradient of the actual heat kernel

The midpoint column has a dimension-and-scaled-scalar `L²` bound. The
reverse logarithmic Sobolev estimate for its actual heat evolution then
controls the later-pole logarithmic gradient. Composition identifies that
evolution with the same original kernel as a function of the later pole.

This proves the gradient estimate in Bamler I, arXiv:2008.07093v3,
`Thm_HK_gradient_bound`, in the compact connected boundaryless
positive-dimensional setting. The original entropy reference is unchanged,
the norm uses the terminal metric, and both outer slab endpoints are allowed.
The nonnegativity of the displayed logarithm is derived from the geometry.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.HeatKernelBootstrap

/-- The coefficient inside the source logarithm depends only on dimension
and the dimensionless initial scalar lower bound `u = Rmin * (t-s)`.
The lower envelope `2` enforces the paper's large-constant convention. -/
def logGradientKernelBound (n : ℕ) (u : ℝ) : ℝ :=
  max 2 ((2 : ℝ) ^ ((n : ℝ) / 2) * kernelBound n (max 0 (-u / 2)) *
    Real.exp ((n : ℝ) - u))

/-- The chosen coefficient is a large constant for every parameter value,
without imposing any geometric admissibility condition on that value. -/
theorem one_lt_logGradientKernelBound (n : ℕ) (u : ℝ) :
    1 < logGradientKernelBound n u :=
  lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _)

theorem logGradientKernelBound_pos (n : ℕ) (u : ℝ) :
    0 < logGradientKernelBound n u :=
  zero_lt_one.trans (one_lt_logGradientKernelBound n u)

/-- The source coefficient varies continuously with its signed scaled
scalar parameter, including across zero and across the lower envelope. -/
theorem continuous_logGradientKernelBound {n : ℕ} (hn : 0 < n) :
    Continuous (logGradientKernelBound n) := by
  have hc : Continuous (fun u : ℝ => kernelBound n (max 0 (-u / 2))) :=
    (continuousOn_kernelBound hn).comp_continuous
      (continuous_const.max (continuous_id.neg.div_const 2))
      (fun u => le_max_left 0 (-u / 2))
  exact continuous_const.max ((continuous_const.mul hc).mul
    (Real.continuous_exp.comp (continuous_const.sub continuous_id)))

end RicciFlow.Bamler.HeatKernelBootstrap

namespace RicciFlow.Bamler.Entropy

open RicciFlow.Bamler.HeatKernelBootstrap

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem kernel_log_gradient_sq_bound
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s t : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y) (x w : M) :
    let L := Real.log
      (logGradientKernelBound (Module.finrank ℝ E) (Rmin * (t - s)) *
        Real.exp (-pointedNashEntropy S.family.metric K s t x) /
          ((t - s) ^ ((Module.finrank ℝ E : ℝ) / 2) * K x t w s))
    0 ≤ L ∧
      (t - s) * normGradSqFun (S.family.metric t)
        (fun y => Real.log (K y t w s)) x ≤ 4 * L := by
  let r := (s + t) / 2
  let φ := fun y => K y r w s
  let ν := conjugateKernelMeasure S.family.metric K t x r
  have hsr : s < r := by dsimp [r]; linarith only [hst]
  have hrt : r < t := by dsimp [r]; linarith only [hst]
  have hrs : r - s = (t - s) / 2 := by dsimp [r]; ring
  have htr : t - r = (t - s) / 2 := by dsimp [r]; ring
  have hΔ : 0 < t - s := sub_pos.mpr hst
  let := hK.isProbabilityMeasure_conjugate (has.trans hsr.le) hrt.le htb x
  have hφ : Continuous φ :=
    (hK.classicalCore.spatialSmooth s r has hsr (hrt.le.trans htb) w).continuous
  have hφpos (y : M) : 0 < φ y :=
    hK.positive s r has hsr (hrt.le.trans htb) y w
  have hk : 0 < K x t w s := hK.positive s t has hst htb x w
  have hevol : kernelEvolution S.family.metric K r φ t = fun y => K y t w s := by
    funext y
    exact hK.classicalCore.evolution_fixed_pole has hsr hrt.le htb w y
  have hmass : (∫ y, φ y ∂ν) = K x t w s := by
    calc
      _ = kernelEvolution S.family.metric K r φ t x :=
        (hK.kernelEvolution_eq_integral (has.trans hsr.le) hrt.le htb x φ).symm
      _ = K x t w s := congrFun hevol x
  have hmem : MemLp φ 2 ν :=
    hφ.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnorm : 0 < lpNorm φ 2 ν := by
    have hne : lpNorm φ 2 ν ≠ 0 := by
      intro hz
      have hzero := (lpNorm_eq_zero hmem (by norm_num)).mp hz
      have hi : (∫ y, φ y ∂ν) = 0 := by
        rw [integral_congr_ae hzero]
        simp
      exact hk.ne' (hmass.symm.trans hi)
    exact lt_of_le_of_ne lpNorm_nonneg (Ne.symm hne)
  have hL₂ := lpNorm_kernel_two_le_entropy_normalized S hS hK hg hflow hcarrier
    has hsr hrt.le htb hn Rmin hR x w
  have hRmid : -Rmin * (r - s) = -(Rmin * (t - s)) / 2 := by dsimp [r]; ring
  have htime : 2 * (t - r) *
      ((Module.finrank ℝ E : ℝ) / (2 * (r - s)) - Rmin) =
        (Module.finrank ℝ E : ℝ) - Rmin * (t - s) := by
    rw [hrs, htr]
    field_simp [hΔ.ne']
  have hL₂raw : lpNorm φ 2 ν ≤
      ((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        kernelBound (Module.finrank ℝ E) (max 0 (-(Rmin * (t - s)) / 2)) *
        Real.exp ((Module.finrank ℝ E : ℝ) - Rmin * (t - s))) *
        Real.exp (-pointedNashEntropy S.family.metric K s t x) /
          (t - s) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
    apply hL₂.trans_eq
    rw [hRmid, htime, hrs, Real.div_rpow hΔ.le (by norm_num),
      div_div_eq_mul_div, Real.exp_add]
    ring
  have hL₂normalized : lpNorm φ 2 ν ≤
      logGradientKernelBound (Module.finrank ℝ E) (Rmin * (t - s)) *
        Real.exp (-pointedNashEntropy S.family.metric K s t x) /
          (t - s) ^ ((Module.finrank ℝ E : ℝ) / 2) :=
    hL₂raw.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
      (Real.rpow_pos_of_pos hΔ _).le)
  have hSR (q : ℝ) (hq : q ∈ Ioo r t) (y : M) (v : TangentSpace I y) :
      -2 * ricciTensor (S.family.metric q) y v v ≤
        deriv (fun u => (S.family.metric u).inner y v v) q := by
    have h := metricDerivAt S hS
      ⟨q, hflow ⟨(has.trans hsr.le).trans_lt hq.1, hq.2.trans_le htb⟩⟩ y v v
    change HasDerivAt _ (-2 * metricRicciAt (S.family.metric q) y (vec2 v v)) q at h
    simpa only [metricRicciAt_apply_eq_ricciTensor] using h.deriv.ge
  have he := kernelEvolution_entropy_derivative hK hg (has.trans hsr.le) hrt htb
    φ hφ hφpos hSR (p := 2) (by norm_num) x
  have he' : (t - r) * normGradSqFun (S.family.metric t)
      (fun y => Real.log (K y t w s)) x ≤
        2 * Real.log (lpNorm φ 2 ν / K x t w s) := by
    have hh := he.2.2.1.trans he.2.2.2
    change (t - r) * (S.family.metric t).inner x
      (gradientFun (S.family.metric t) (fun y => Real.log (K y t w s)) x)
      (gradientFun (S.family.metric t) (fun y => Real.log (K y t w s)) x) ≤
        2 * Real.log (lpNorm φ 2 (conjugateKernelMeasure S.family.metric K t x r) /
          K x t w s)
    simpa only [hevol, show (2 : ℝ) / (2 - 1) = 2 by norm_num,
      show ENNReal.ofReal (2 : ℝ) = 2 by norm_num] using hh
  have hratio : lpNorm φ 2 ν / K x t w s ≤
      logGradientKernelBound (Module.finrank ℝ E) (Rmin * (t - s)) *
        Real.exp (-pointedNashEntropy S.family.metric K s t x) /
          ((t - s) ^ ((Module.finrank ℝ E : ℝ) / 2) * K x t w s) := by
    simpa only [div_div] using div_le_div_of_nonneg_right hL₂normalized hk.le
  have hlog := Real.log_le_log (div_pos hnorm hk) hratio
  have hbound := he'.trans (mul_le_mul_of_nonneg_left hlog (by norm_num))
  have hnonneg : 0 ≤ (t - r) * normGradSqFun (S.family.metric t)
      (fun y => Real.log (K y t w s)) x :=
    mul_nonneg (sub_pos.mpr hrt).le (normGradSqFun_nonneg _ _ _)
  refine ⟨by linarith only [hnonneg, hbound], ?_⟩
  rw [htr] at hbound
  linarith only [hbound]

/-- The source logarithm is nonnegative for the actual heat kernel.
This is a consequence of the entropy estimate, not a hypothesis. -/
theorem kernel_log_entropy_ratio_nonneg
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s t : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y) (x w : M) :
    0 ≤ Real.log
      (logGradientKernelBound (Module.finrank ℝ E) (Rmin * (t - s)) *
        Real.exp (-pointedNashEntropy S.family.metric K s t x) /
          ((t - s) ^ ((Module.finrank ℝ E : ℝ) / 2) * K x t w s)) :=
  (kernel_log_gradient_sq_bound S hS hK hg hflow hcarrier has hst htb hn Rmin hR x w).1

/-- The later-pole gradient divided by the same positive kernel has the
source logarithmic bound with universal leading constant `2`. The scalar
lower bound is needed only at the original entropy reference `s`. -/
theorem kernel_gradient_div_le_entropy_normalized
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s t : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y) (x w : M) :
    Real.sqrt (normGradSqFun (S.family.metric t) (fun y => K y t w s) x) /
        K x t w s ≤
      (2 / Real.sqrt (t - s)) * Real.sqrt (Real.log
        (logGradientKernelBound (Module.finrank ℝ E) (Rmin * (t - s)) *
          Real.exp (-pointedNashEntropy S.family.metric K s t x) /
            ((t - s) ^ ((Module.finrank ℝ E : ℝ) / 2) * K x t w s))) := by
  let L := Real.log
    (logGradientKernelBound (Module.finrank ℝ E) (Rmin * (t - s)) *
      Real.exp (-pointedNashEntropy S.family.metric K s t x) /
        ((t - s) ^ ((Module.finrank ℝ E : ℝ) / 2) * K x t w s))
  let G := normGradSqFun (S.family.metric t) (fun y => K y t w s) x
  let J := normGradSqFun (S.family.metric t) (fun y => Real.log (K y t w s)) x
  have hbound := kernel_log_gradient_sq_bound S hS hK hg hflow hcarrier
    has hst htb hn Rmin hR x w
  have hL : 0 ≤ L := hbound.1
  have hΔ : 0 < t - s := sub_pos.mpr hst
  have hk : 0 < K x t w s := hK.positive s t has hst htb x w
  have hf := hK.classicalCore.spatialSmooth s t has hst htb w
  have hgrad := norm_gradient_sq_div_eq_mul_log (S.family.metric t)
    (hf.mdifferentiable (by simp) x) hk.ne'
  change G / K x t w s = K x t w s * J at hgrad
  have hG : G = (K x t w s) ^ 2 * J := by
    calc
      G = (K x t w s * J) * K x t w s := (div_eq_iff hk.ne').mp hgrad
      _ = _ := by ring
  have hJ : J ≤ 4 * L / (t - s) := by
    have hb : (t - s) * J ≤ 4 * L := hbound.2
    apply (le_div_iff₀ hΔ).mpr
    nlinarith only [hb]
  calc
    _ = Real.sqrt J := by
      change Real.sqrt G / K x t w s = Real.sqrt J
      rw [hG, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hk.le]
      exact mul_div_cancel_left₀ _ hk.ne'
    _ ≤ Real.sqrt (4 * L / (t - s)) := Real.sqrt_le_sqrt hJ
    _ = _ := by
      rw [Real.sqrt_div (mul_nonneg (by norm_num) hL),
        Real.sqrt_mul (show 0 ≤ (4 : ℝ) by norm_num),
        show Real.sqrt (4 : ℝ) = 2 by norm_num]
      ring

/-- The whole-slab scalar variant printed in `Thm_HK_gradient_bound`.
The norm is intrinsic to the terminal metric and entropy still refers to
the original time `s`; neither a Gaussian estimate nor log positivity is
supplied by the caller. -/
theorem kernel_gradient_div_le_entropy_normalized_of_scalar_lower_slab
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s t : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ q ∈ Icc s t, ∀ y, Rmin ≤ metricScalarAt (S.family.metric q) y)
    (x w : M) :
    Real.sqrt (normGradSqFun (S.family.metric t) (fun y => K y t w s) x) /
        K x t w s ≤
      (2 / Real.sqrt (t - s)) * Real.sqrt (Real.log
        (logGradientKernelBound (Module.finrank ℝ E) (Rmin * (t - s)) *
          Real.exp (-pointedNashEntropy S.family.metric K s t x) /
            ((t - s) ^ ((Module.finrank ℝ E : ℝ) / 2) * K x t w s))) :=
  kernel_gradient_div_le_entropy_normalized S hS hK hg hflow hcarrier has hst htb hn
    Rmin (hR s ⟨le_rfl, hst.le⟩) x w

end RicciFlow.Bamler.Entropy
