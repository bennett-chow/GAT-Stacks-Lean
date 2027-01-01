/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.NashCutoffLipschitz
import RicciFlow.Bamler.Entropy.NashWaitingOscillation
import RicciFlow.Bamler.Entropy.NashDoubling
import RicciFlow.Geometry.Comparison.DyadicVolume
import RicciFlow.Geometry.Metric.Distance.EntropyBallCutoff

/-!
# Scalar-controlled balls and pointed Nash entropy

The metric produces the cutoff, its mass and energy estimates, and the
smaller radius with controlled normalized volume. The actual Ricci flow
produces the scalar waiting-time and pointed entropy comparisons. The
result retains the original radius and entropy reference and assumes no
volume doubling or global scalar upper bound.

Source: Bamler I, arXiv:2008.07093v3, `Thm_NLC` (Theorem 6.1).
The explicit constant is not optimized. The ambient connected,
positive-dimensional compact boundaryless setting is recorded explicitly.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Volume

/-- A dimensional logarithmic loss for the cutoff proof of noncollapse. -/
def noncollapseLogLoss (n : ℕ) : ℝ :=
  66 * (3 : ℝ) ^ n + 1 + 2 * Real.sqrt (2 * (n : ℝ) / 3) + (n : ℝ) * Real.log 2

/-- A positive dimensional volume coefficient, independent of the flow. -/
def noncollapseVolumeConstant (n : ℕ) : ℝ :=
  Real.exp (-noncollapseLogLoss n / 2) / (2 : ℝ) ^ n

/-- The dimensional coefficient is strictly positive in every dimension. -/
theorem noncollapseVolumeConstant_pos (n : ℕ) : 0 < noncollapseVolumeConstant n := by
  unfold noncollapseVolumeConstant
  positivity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem volume_lower_at_doubling_radius
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b t ρ : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (hρ : 0 < ρ) (hpast : a ≤ t - 4 * ρ ^ 2) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) (x : M)
    (hR : ∀ y ∈ riemannianBallOf (S.family.metric t) x ρ,
      metricScalarAt (S.family.metric t) y ≤ ρ⁻¹ ^ 2)
    (hdoubling : (sliceVolume S.family.metric t).real
        (riemannianBallOf (S.family.metric t) x ρ) ≤
      (3 : ℝ) ^ Module.finrank ℝ E * (sliceVolume S.family.metric t).real
        (riemannianBallOf (S.family.metric t) x (ρ / 2))) :
    Real.exp (-noncollapseLogLoss (Module.finrank ℝ E) / 2) *
      Real.exp (pointedNashEntropy S.family.metric K (t - ρ ^ 2) t x) *
        ρ ^ Module.finrank ℝ E ≤
      (sliceVolume S.family.metric t).real (riemannianBallOf (S.family.metric t) x ρ) := by
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  let g := S.family.metric t
  let μ := sliceVolume S.family.metric t
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let n := Module.finrank ℝ E
  let V := μ.real (riemannianBallOf g x ρ)
  let N := pointedNashEntropy S.family.metric K (t - ρ ^ 2) t
  let L := Real.sqrt (2 * (n : ℝ) / 3)
  obtain ⟨w, _hw, _hone, _hclosed, hs, _hc, hlip, _hgrad, hm, hml, hmu, he, hH⟩ :=
    RicciFlow.Geometry.Metric.exists_entropy_ball_cutoff g x hρ
  let m := ∫ y, w y ^ 2 ∂μ
  change 0 < m at hm
  have hwc := RicciFlow.Analysis.Sobolev.continuous_of_chart_locallyLipschitz hlip
  have hmi : Integrable (fun y => w y ^ 2) μ :=
    (hwc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hNc : Continuous N :=
    (pointedNashEntropy_contMDiff hK (by nlinarith [sq_pos_of_pos hρ])
      (by nlinarith [sq_pos_of_pos hρ]) htb).continuous
  have hNi : Integrable (fun y => N y * w y ^ 2) μ :=
    (hNc.mul (hwc.pow 2)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hV : 0 < V := hm.trans_le hmu
  have hratio : V / m ≤ (3 : ℝ) ^ n :=
    (div_le_iff₀ hm).mpr (hdoubling.trans (mul_le_mul_of_nonneg_left hml (by positivity)))
  have hpoint : (N x - L) * m ≤ ∫ y, N y * w y ^ 2 ∂μ := by
    rw [show m = ∫ y, w y ^ 2 ∂μ from rfl, ← integral_const_mul]
    apply integral_mono (hmi.const_mul _) hNi
    intro y
    by_cases hy : y ∈ riemannianBallOf g x ρ
    · have ho := abs_pointedNashEntropy_sub_le_on_ball_of_waiting_time S hS hK hg
        hflow hcarrier hρ hpast htb hn hy
      have hnlow : N x - L ≤ N y := by
        have hh := (abs_le.mp ho).1
        dsimp only [N, L, n]
        linarith only [hh]
      exact mul_le_mul_of_nonneg_right hnlow (sq_nonneg _)
    · have hz : w y = 0 := by
        by_contra hne
        exact hy (hs (subset_tsupport w hne))
      simp only [hz, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, le_refl]
  have hpoint' : 2 * (N x - L) ≤
      (2 / m) * ∫ y, N y * w y ^ 2 ∂μ := by
    have hh := mul_le_mul_of_nonneg_left hpoint (by positivity : 0 ≤ 2 / m)
    have hc : (2 / m) * ((N x - L) * m) = 2 * (N x - L) := by field_simp [hm.ne']
    rwa [hc] at hh
  have he' : (4 * ρ ^ 2 / m) * (∫ y, normGradSqFun g w y ∂μ) ≤
      64 * (3 : ℝ) ^ n := calc
    _ ≤ (4 * ρ ^ 2 / m) * ((16 / ρ ^ 2) * V) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = 64 * (V / m) := by
      field_simp [hρ.ne', hm.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hratio (by norm_num)
  have hscalar := RicciFlow.Geometry.Metric.integral_scalar_mul_sq_le_of_tsupport_ball
    g x hwc hs hR
  have hscalar' : (ρ ^ 2 / m) * (∫ y, metricScalarAt g y * w y ^ 2 ∂μ) ≤ 1 := calc
    _ ≤ (ρ ^ 2 / m) * (ρ⁻¹ ^ 2 * m) :=
      mul_le_mul_of_nonneg_left hscalar (by positivity)
    _ = 1 := by field_simp [hρ.ne', hm.ne']
  have hH' : -(2 / m) * (∫ y, w y ^ 2 * Real.log (w y ^ 2) ∂μ) ≤
      2 * (3 : ℝ) ^ n := calc
    _ = (2 / m) * (-(∫ y, w y ^ 2 * Real.log (w y ^ 2) ∂μ)) := by ring
    _ ≤ (2 / m) * V := mul_le_mul_of_nonneg_left hH (by positivity)
    _ = 2 * (V / m) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hratio (by norm_num)
  have hcut := pointedNashEntropy_square_average_le_of_chart_locallyLipschitz
    S hS hK hg hflow hcarrier (sq_pos_of_pos hρ) (by nlinarith [sq_pos_of_pos hρ])
    htb hlip hm
  have hlogm : Real.log m ≤ Real.log V := Real.log_le_log hm hmu
  have hlogρ : Real.log (4 * Real.pi * ρ ^ 2) =
      Real.log (4 * Real.pi) + 2 * Real.log ρ := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  have hlog4π : 0 ≤ Real.log (4 * Real.pi) :=
    Real.log_nonneg (by nlinarith [Real.pi_gt_three])
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hlog : N x + (n : ℝ) * Real.log ρ - noncollapseLogLoss n / 2 ≤ Real.log V := by
    change (2 / m) * (∫ y, N y * w y ^ 2 ∂μ) - (n : ℝ) * Real.log 2 ≤
      (4 * ρ ^ 2 / m) * (∫ y, normGradSqFun g w y ∂μ) +
        (ρ ^ 2 / m) * (∫ y, metricScalarAt g y * w y ^ 2 ∂μ) -
        (2 / m) * (∫ y, w y ^ 2 * Real.log (w y ^ 2) ∂μ) +
        2 * Real.log m - (n : ℝ) * Real.log (4 * Real.pi * ρ ^ 2) -
        3 * (n : ℝ) / 2 at hcut
    rw [hlogρ] at hcut
    dsimp only [noncollapseLogLoss, L] at *
    nlinarith only [hpoint', he', hscalar', hH', hcut, hlogm,
      mul_nonneg hn0 hlog4π, hn0]
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log hV] at hexp
  calc
    _ = Real.exp (N x + (n : ℝ) * Real.log ρ - noncollapseLogLoss n / 2) := by
      change Real.exp (-noncollapseLogLoss n / 2) * Real.exp (N x) * ρ ^ n = _
      have hp : ρ ^ n = Real.exp ((n : ℝ) * Real.log ρ) := by
        rw [Real.exp_nat_mul, Real.exp_log hρ]
      rw [hp, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ V := hexp

/-- Bamler's scalar-controlled slice-volume lower bound, with an explicit
positive constant depending only on dimension. The same actual kernel and
original entropy reference `t-r²` are used. The sole curvature assumption
is the final-slice upper scalar bound on the specified ball. -/
theorem volume_ball_ge_entropy_of_scalar_le
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b t r : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (hr : 0 < r) (hpast : a ≤ t - r ^ 2) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) (x : M)
    (hR : ∀ y ∈ riemannianBallOf (S.family.metric t) x r,
      metricScalarAt (S.family.metric t) y ≤ r⁻¹ ^ 2) :
    noncollapseVolumeConstant (Module.finrank ℝ E) *
      Real.exp (pointedNashEntropy S.family.metric K (t - r ^ 2) t x) *
        r ^ Module.finrank ℝ E ≤
      (sliceVolume S.family.metric t).real (riemannianBallOf (S.family.metric t) x r) := by
  let g := S.family.metric t
  let μ := sliceVolume S.family.metric t
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let n := Module.finrank ℝ E
  obtain ⟨ρ, hρ, hρr, hdouble, hratio⟩ :=
    DifferentialGeometry.Geometry.Riemannian.VolumeComparison.exists_volume_doubling_radius
      g hn x (half_pos hr)
  have hρr' : ρ ≤ r := hρr.trans (by linarith)
  have hsquares : ρ ^ 2 ≤ r ^ 2 := sq_le_sq₀ hρ.le hr.le |>.mpr hρr'
  have hfour : 4 * ρ ^ 2 ≤ r ^ 2 := by
    have htwo : 2 * ρ ≤ r := by linarith only [hρr]
    have hs := (sq_le_sq₀ (by positivity : 0 ≤ 2 * ρ) hr.le).mpr htwo
    nlinarith only [hs]
  have hball (u v : ℝ) (huv : u ≤ v) :
      riemannianBallOf g x u ⊆ riemannianBallOf g x v :=
    fun _ hy => hy.trans_le (ENNReal.ofReal_le_ofReal huv)
  have hRρ (y : M) (hy : y ∈ riemannianBallOf g x ρ) :
      metricScalarAt g y ≤ ρ⁻¹ ^ 2 := by
    refine (hR y (hball ρ r hρr' hy)).trans ?_
    exact (sq_le_sq₀ (inv_nonneg.mpr hr.le) (inv_nonneg.mpr hρ.le)).mpr
      (inv_anti₀ hρ hρr')
  have hlocal := volume_lower_at_doubling_radius S hS hK hg hflow hcarrier
    hρ (by linarith only [hpast, hfour]) htb hn x hRρ hdouble
  have hmono := pointedNashEntropy_antitoneOn_scale S hS hK hg htb
    (fun q hq => hflow ⟨hq.1, hq.2.trans_le htb⟩)
    (fun q hq => hcarrier ⟨hq.1, hq.2.trans htb⟩) hn x
  have hN := hmono
    (show ρ ^ 2 ∈ Ioc 0 (t - a) from ⟨sq_pos_of_pos hρ, by linarith only [hpast, hsquares]⟩)
    (show r ^ 2 ∈ Ioc 0 (t - a) from ⟨sq_pos_of_pos hr, by linarith only [hpast]⟩)
    hsquares
  have hbase : Real.exp (-noncollapseLogLoss n / 2) *
      Real.exp (pointedNashEntropy S.family.metric K (t - r ^ 2) t x) ≤
      μ.real (riemannianBallOf g x (r / 2)) / (r / 2) ^ n := by
    apply le_trans _ hratio
    apply (le_div_iff₀ (pow_pos hρ n)).mpr
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hN) (Real.exp_pos _).le)
      (pow_pos hρ n).le).trans hlocal
  have hhalf := (le_div_iff₀ (pow_pos (half_pos hr) n)).mp hbase
  have hvol : μ.real (riemannianBallOf g x (r / 2)) ≤ μ.real (riemannianBallOf g x r) :=
    ENNReal.toReal_mono (measure_ne_top μ _)
      (measure_mono (hball (r / 2) r (by linarith)))
  calc
    _ = (Real.exp (-noncollapseLogLoss n / 2) *
        Real.exp (pointedNashEntropy S.family.metric K (t - r ^ 2) t x)) * (r / 2) ^ n := by
      unfold noncollapseVolumeConstant
      rw [div_pow]
      ring
    _ ≤ _ := hhalf.trans hvol

end RicciFlow.Bamler.Volume
