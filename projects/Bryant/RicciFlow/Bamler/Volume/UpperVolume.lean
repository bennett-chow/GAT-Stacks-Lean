/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Kernel.WaitingLower
import RicciFlow.Bamler.Kernel.ForwardMass
import RicciFlow.Bamler.Entropy.NashDoubling

/-!
# Upper slice volume from the original pointed Nash entropy

A single actual kernel pole gives a lower bound throughout the terminal
ball. Integrating in the actual terminal volume and using the forward
kernel mass gives the quarter-scale bound. The two-scale entropy theorem
restores the original reference `t-r²`.

Source: Bamler I, arXiv:2008.07093v3, `Thm_upper_volume_bound` (Theorem 8.1).
The radius exponent is dimension-only. Signed scalar-time dependence occurs
only in the continuous prefactor. The constants are not optimized.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.HeatKernelBootstrap
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Volume

/-- Only the dimension and original signed scalar-time product enter this
prefactor. The factor four avoids an unnecessary optimization of constants. -/
def upperVolumeConstant (n : ℕ) (u : ℝ) : ℝ :=
  Real.exp ((n : ℝ) / 6) *
    (4 * (1 + 3 * max 0 (-u) / (2 * (n : ℝ)))) ^ ((n : ℝ) / 2)

/-- The coefficient of the squared radius multiple is dimension-only. -/
def upperVolumeRadiusExponent (n : ℕ) : ℝ := 4 * waitingKernelLogLoss n

theorem upperVolumeRadiusExponent_pos (n : ℕ) : 0 < upperVolumeRadiusExponent n :=
  mul_pos (by norm_num) (waitingKernelLogLoss_pos n)

theorem one_lt_upperVolumeRadiusExponent (n : ℕ) : 1 < upperVolumeRadiusExponent n := by
  unfold upperVolumeRadiusExponent waitingKernelLogLoss
  have h := Real.sqrt_nonneg
    (1 + |Real.log (logGradientKernelBound n (-(n : ℝ) / 6) /
      ((4 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(n : ℝ) / 2)))| +
      Real.sqrt (2 * (n : ℝ) / 3))
  nlinarith only [h, sq_nonneg (Real.sqrt
    (1 + |Real.log (logGradientKernelBound n (-(n : ℝ) / 6) /
      ((4 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(n : ℝ) / 2)))| +
      Real.sqrt (2 * (n : ℝ) / 3)))]

theorem one_lt_upperVolumeConstant {n : ℕ} (hn : 0 < n) (u : ℝ) :
    1 < upperVolumeConstant n u := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hbase : 1 ≤ 4 * (1 + 3 * max 0 (-u) / (2 * (n : ℝ))) := by
    have h : 0 ≤ 3 * max 0 (-u) / (2 * (n : ℝ)) := by positivity
    linarith only [h]
  have hp : 1 ≤ (4 * (1 + 3 * max 0 (-u) / (2 * (n : ℝ)))) ^ ((n : ℝ) / 2) := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow (by norm_num) hbase
      (by positivity : 0 ≤ (n : ℝ) / 2)
  exact (Real.one_lt_exp_iff.mpr (by positivity : 0 < (n : ℝ) / 6)).trans_le
    (by simpa only [upperVolumeConstant, mul_one] using!
      mul_le_mul_of_nonneg_left hp (Real.exp_pos ((n : ℝ) / 6)).le)

theorem continuous_upperVolumeConstant (n : ℕ) : Continuous (upperVolumeConstant n) := by
  have hc : Continuous (fun u : ℝ =>
      4 * (1 + 3 * max 0 (-u) / (2 * (n : ℝ)))) :=
    continuous_const.mul (continuous_const.add
      ((continuous_const.mul (continuous_const.max continuous_id.neg)).div_const _))
  exact continuous_const.mul (hc.rpow_const (fun _ => Or.inr (by positivity)))

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem volume_upper_of_waiting_time
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b t ρ B : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (hρ : 0 < ρ) (hpast : a ≤ t - 4 * ρ ^ 2) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) (x : M) (hB : 1 ≤ B) :
    (sliceVolume S.family.metric t).real (riemannianBallOf (S.family.metric t) x (B * ρ)) ≤
      Real.exp ((Module.finrank ℝ E : ℝ) / 6) *
        Real.exp (pointedNashEntropy S.family.metric K (t - ρ ^ 2) t x) *
        Real.exp (waitingKernelLogLoss (Module.finrank ℝ E) * B ^ 2) *
        ρ ^ Module.finrank ℝ E := by
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  let g := S.family.metric t
  let μ := sliceVolume S.family.metric t
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let n := Module.finrank ℝ E
  let Ω := riemannianBallOf g x (B * ρ)
  let N := pointedNashEntropy S.family.metric K (t - ρ ^ 2) t x
  let c := (ρ ^ n)⁻¹ * Real.exp (-N) * Real.exp (-waitingKernelLogLoss n * B ^ 2)
  have hc : 0 < c := by dsimp only [c]; positivity
  have hΩ : MeasurableSet Ω := by
    have he : Ω = Metric.ball x (B * ρ) := by
      ext z
      change edist x z < ENNReal.ofReal (B * ρ) ↔ dist z x < B * ρ
      rw [dist_comm]
      exact edist_lt_ofReal
    rw [he]
    exact measurableSet_ball
  obtain ⟨y, hy⟩ := exists_kernel_lower_on_ball_of_waiting_time
    S hS hK hg hflow hcarrier hρ hpast htb hn x hB
  have hsq : 0 < ρ ^ 2 := sq_pos_of_pos hρ
  have hwait : t - 4 * ρ ^ 2 < t - ρ ^ 2 := by linarith only [hsq]
  have hst : t - ρ ^ 2 < t := by linarith only [hsq]
  have has : a ≤ t - ρ ^ 2 := hpast.trans hwait.le
  have hR (z : M) :
      -(n : ℝ) / (6 * ρ ^ 2) ≤ metricScalarAt (S.family.metric (t - ρ ^ 2)) z := by
    have h := scalar_lower_bound_from_earlier_slice S hS hwait
      (fun q hq => hcarrier ⟨hpast.trans hq.1, hq.2.trans (hst.le.trans htb)⟩)
      (fun q hq => hflow ⟨hpast.trans_lt hq.1, hq.2.trans_le (hst.le.trans htb)⟩) z
    rw [show 2 * ((t - ρ ^ 2) - (t - 4 * ρ ^ 2)) = 6 * ρ ^ 2 by ring] at h
    exact h.le
  have hm := RicciFlow.Bamler.kernel_later_mass_le_exp_of_initial_scalar_lower
    S hS hK hg hflow hcarrier has hst htb hR y
  have hscale : -(-(n : ℝ) / (6 * ρ ^ 2)) * (t - (t - ρ ^ 2)) = (n : ℝ) / 6 := by
    rw [sub_sub_cancel]
    field_simp [hρ.ne']
  rw [hscale] at hm
  have hi : Integrable (fun z => K z t y (t - ρ ^ 2)) μ :=
    (hK.classicalCore.spatialSmooth _ _ has hst htb y).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmul : c * μ.real Ω ≤ Real.exp ((n : ℝ) / 6) :=
    (setIntegral_ge_of_const_le_real hΩ (measure_ne_top μ Ω) hy hi.integrableOn).trans
      ((setIntegral_le_integral hi (Filter.Eventually.of_forall
        (fun z => (hK.positive _ _ has hst htb z y).le))).trans hm)
  calc
    _ ≤ Real.exp ((n : ℝ) / 6) / c :=
      (le_div_iff₀ hc).mpr (by
        change μ.real Ω * c ≤ _
        exact (mul_comm _ _).trans_le hmul)
    _ = _ := by
      dsimp only [c, N, n]
      rw [Real.exp_neg, show -waitingKernelLogLoss (Module.finrank ℝ E) * B ^ 2 =
        -(waitingKernelLogLoss (Module.finrank ℝ E) * B ^ 2) by ring, Real.exp_neg]
      field_simp

/-- The upper volume bound at the original entropy reference. The scalar
lower bound is needed only at the original earliest slice. The radius
exponent has no scalar or flow dependence. -/
theorem volume_ball_le_entropy_of_initial_scalar_lower
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b t r A : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (hr : 0 < r) (hpast : a ≤ t - r ^ 2) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) (x : M) (hA : 1 ≤ A) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric (t - r ^ 2)) y) :
    (sliceVolume S.family.metric t).real (riemannianBallOf (S.family.metric t) x (A * r)) ≤
      upperVolumeConstant (Module.finrank ℝ E) (Rmin * r ^ 2) *
        Real.exp (pointedNashEntropy S.family.metric K (t - r ^ 2) t x) *
        Real.exp (upperVolumeRadiusExponent (Module.finrank ℝ E) * A ^ 2) *
        r ^ Module.finrank ℝ E := by
  let n := Module.finrank ℝ E
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let d := 4 * (1 + 3 * max 0 (-(Rmin * r ^ 2)) / (2 * (n : ℝ)))
  have hd : 0 < d := by dsimp only [d]; positivity
  have hv := volume_upper_of_waiting_time S hS hK hg hflow hcarrier
    (half_pos hr) (by nlinarith only [hpast]) htb hn x (show 1 ≤ 2 * A by linarith only [hA])
  rw [show 2 * A * (r / 2) = A * r by ring] at hv
  have htwo := pointedNashEntropy_two_scale S hS hK hg htb
    (fun q hq => hflow ⟨hq.1, hq.2.trans_le htb⟩)
    (fun q hq => hcarrier ⟨hq.1, hq.2.trans htb⟩) hn
    (sq_pos_of_pos (half_pos hr))
    (show (r / 2) ^ 2 ≤ r ^ 2 by nlinarith only [sq_nonneg r])
    (show r ^ 2 ≤ t - a by linarith only [hpast]) x hR
  have hden : r ^ 2 / (r / 2) ^ 2 *
      (1 - (2 * Rmin / (n : ℝ)) * (r ^ 2 - (r / 2) ^ 2)) =
        4 * (1 + 3 * (-(Rmin * r ^ 2)) / (2 * (n : ℝ))) := by
    field_simp [hr.ne', hn'.ne']
    ring
  have hdenle : r ^ 2 / (r / 2) ^ 2 *
      (1 - (2 * Rmin / (n : ℝ)) * (r ^ 2 - (r / 2) ^ 2)) ≤ d := by
    rw [hden]
    dsimp only [d]
    gcongr
    exact le_max_right _ _
  have hlog := Real.log_le_log htwo.1 hdenle
  have hN : pointedNashEntropy S.family.metric K (t - (r / 2) ^ 2) t x ≤
      pointedNashEntropy S.family.metric K (t - r ^ 2) t x +
        (n : ℝ) / 2 * Real.log d := by
    have hh := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (n : ℝ) / 2)
    linarith only [htwo.2.1, hh]
  have heN : Real.exp (pointedNashEntropy S.family.metric K (t - (r / 2) ^ 2) t x) ≤
      Real.exp (pointedNashEntropy S.family.metric K (t - r ^ 2) t x) *
        d ^ ((n : ℝ) / 2) := by
    convert Real.exp_le_exp.mpr hN using 1
    rw [Real.exp_add, Real.rpow_def_of_pos hd]
    congr 2
    ring
  have hp : (r / 2) ^ n ≤ r ^ n :=
    pow_le_pow_left₀ (half_pos hr).le (by linarith only [hr]) n
  have hcoeff : waitingKernelLogLoss n * (2 * A) ^ 2 =
      upperVolumeRadiusExponent n * A ^ 2 := by unfold upperVolumeRadiusExponent; ring
  rw [hcoeff] at hv
  calc
    _ ≤ _ := hv
    _ ≤ Real.exp ((n : ℝ) / 6) *
        (Real.exp (pointedNashEntropy S.family.metric K (t - r ^ 2) t x) *
          d ^ ((n : ℝ) / 2)) *
        Real.exp (upperVolumeRadiusExponent n * A ^ 2) * r ^ n := by
      gcongr
    _ = _ := by
      dsimp only [upperVolumeConstant, d, n]
      ring

/-- Theorem 8.1 with its printed whole-slab scalar assumption. The same
actual terminal volume, radius and original-reference entropy are used. -/
theorem volume_ball_le_entropy_of_scalar_lower_slab
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b t r A : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (hr : 0 < r) (hpast : a ≤ t - r ^ 2) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) (x : M) (hA : 1 ≤ A) (Rmin : ℝ)
    (hR : ∀ q ∈ Icc (t - r ^ 2) t, ∀ y, Rmin ≤ metricScalarAt (S.family.metric q) y) :
    (sliceVolume S.family.metric t).real (riemannianBallOf (S.family.metric t) x (A * r)) ≤
      upperVolumeConstant (Module.finrank ℝ E) (Rmin * r ^ 2) *
        Real.exp (pointedNashEntropy S.family.metric K (t - r ^ 2) t x) *
        Real.exp (upperVolumeRadiusExponent (Module.finrank ℝ E) * A ^ 2) *
        r ^ Module.finrank ℝ E :=
  volume_ball_le_entropy_of_initial_scalar_lower S hS hK hg hflow hcarrier
    hr hpast htb hn x hA Rmin
      (hR _ ⟨le_rfl, sub_le_self _ (sq_nonneg r)⟩)

end RicciFlow.Bamler.Volume
