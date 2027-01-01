/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Volume.TransportSliceMass
import RicciFlow.Bamler.Volume.UpperVolume
import RicciFlow.Bamler.Entropy.CenterWaitingComparison

/-!
# Entropy-normalized transport-slice volume on an actual Ricci flow

A common source ball controls the slice mass. Actual waiting time supplies
the scalar bound for the upper-volume theorem, and center entropy comparison
restores the original reference. The coefficient depends only on dimension,
the three dimensionless neighborhood parameters, and the relative past buffer.

This is the actual-Ricci version of Bamler I, arXiv:2008.07093v3,
`Thm_parab_time_slice_vol` (Theorem 9.8). The printed Section 9 super-Ricci
scope is an unresolved source discrepancy; this module does not alter that
source contract or assert its closure. Zero past duration uses the continuous
zero-scale entropy extension. Every actual slice time is covered.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.Transport RicciFlow.Bamler.Variance
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Volume

/-- A continuous coefficient for the actual-Ricci transport-slice bound.
Only the past-duration parameter is clamped outside its geometric domain:
this makes the logarithm continuous on every positive-buffer parameter set. -/
def transportSliceVolumeConstant (n : ℕ) (A Tminus Tplus α : ℝ) : ℝ :=
  1 + 2 * Real.exp ((n : ℝ) * (max 0 Tminus + Tplus) / (2 * α)) *
    upperVolumeConstant n (-(n : ℝ) / 2) *
    Real.exp (upperVolumeRadiusExponent n *
      (max 1 (2 * (1 + A + Real.sqrt (Hn n * max 0 Tminus)) /
        Real.sqrt (α / 2))) ^ 2) *
    (Real.sqrt (α / 2)) ^ n *
    Real.exp (Real.sqrt (2 * (n : ℝ) / α) * Real.sqrt (Hn n * max 0 Tminus) +
      (n : ℝ) / 2 * Real.log (1 + 2 * max 0 Tminus / α))

theorem one_lt_transportSliceVolumeConstant (n : ℕ) (A Tminus Tplus : ℝ)
    {α : ℝ} (hα : 0 < α) :
    1 < transportSliceVolumeConstant n A Tminus Tplus α := by
  have hU : 0 < upperVolumeConstant n (-(n : ℝ) / 2) := by
    unfold upperVolumeConstant
    positivity
  have hq : 0 < Real.sqrt (α / 2) := Real.sqrt_pos.2 (half_pos hα)
  unfold transportSliceVolumeConstant
  have hp : 0 <
      2 * Real.exp ((n : ℝ) * (max 0 Tminus + Tplus) / (2 * α)) *
        upperVolumeConstant n (-(n : ℝ) / 2) *
        Real.exp (upperVolumeRadiusExponent n *
          (max 1 (2 * (1 + A + Real.sqrt (Hn n * max 0 Tminus)) /
            Real.sqrt (α / 2))) ^ 2) *
        (Real.sqrt (α / 2)) ^ n *
        Real.exp (Real.sqrt (2 * (n : ℝ) / α) * Real.sqrt (Hn n * max 0 Tminus) +
          (n : ℝ) / 2 * Real.log (1 + 2 * max 0 Tminus / α)) := by positivity
  linarith only [hp]

/-- Joint continuity includes zero past duration. The radius and future
duration parameters need no sign restriction for this numerical statement. -/
theorem continuousOn_transportSliceVolumeConstant (n : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ =>
      transportSliceVolumeConstant n p.1 p.2.1 p.2.2.1 p.2.2.2)
      {p | 0 < p.2.2.2} := by
  intro p hp
  have hα : 0 < p.2.2.2 := hp
  have hA : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ => q.1) p := by fun_prop
  have hTm : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ => max 0 q.2.1) p := by fun_prop
  have hTp : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ => q.2.2.1) p := by fun_prop
  have ha : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ => q.2.2.2) p := by fun_prop
  have hq : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ =>
      Real.sqrt (q.2.2.2 / 2)) p := (ha.div_const _).sqrt
  have hqpos : 0 < Real.sqrt (p.2.2.2 / 2) := Real.sqrt_pos.2 (half_pos hα)
  have hH : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ =>
      Real.sqrt (Hn n * max 0 q.2.1)) p := (continuousAt_const.mul hTm).sqrt
  have hV : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ =>
      max 1 (2 * (1 + q.1 + Real.sqrt (Hn n * max 0 q.2.1)) /
        Real.sqrt (q.2.2.2 / 2))) p :=
    continuousAt_const.max
      ((continuousAt_const.mul ((continuousAt_const.add hA).add hH)).div hq hqpos.ne')
  have hrate : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ =>
      Real.sqrt (2 * (n : ℝ) / q.2.2.2)) p :=
    (continuousAt_const.div ha hα.ne').sqrt
  have harg : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ =>
      1 + 2 * max 0 q.2.1 / q.2.2.2) p :=
    continuousAt_const.add ((continuousAt_const.mul hTm).div ha hα.ne')
  have hargpos : 0 < 1 + 2 * max 0 p.2.1 / p.2.2.2 := by positivity
  have hlog := harg.log hargpos.ne'
  have hmass : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ =>
      Real.exp ((n : ℝ) * (max 0 q.2.1 + q.2.2.1) / (2 * q.2.2.2))) p :=
    ((continuousAt_const.mul (hTm.add hTp)).div
      (continuousAt_const.mul ha) (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hα.ne')).rexp
  change ContinuousWithinAt (fun q : ℝ × ℝ × ℝ × ℝ =>
    1 + 2 * Real.exp ((n : ℝ) * (max 0 q.2.1 + q.2.2.1) / (2 * q.2.2.2)) *
      upperVolumeConstant n (-(n : ℝ) / 2) *
      Real.exp (upperVolumeRadiusExponent n *
        (max 1 (2 * (1 + q.1 + Real.sqrt (Hn n * max 0 q.2.1)) /
          Real.sqrt (q.2.2.2 / 2))) ^ 2) *
      (Real.sqrt (q.2.2.2 / 2)) ^ n *
      Real.exp (Real.sqrt (2 * (n : ℝ) / q.2.2.2) * Real.sqrt (Hn n * max 0 q.2.1) +
        (n : ℝ) / 2 * Real.log (1 + 2 * max 0 q.2.1 / q.2.2.2))) _ p
  exact (continuousAt_const.add
    (((((continuousAt_const.mul hmass).mul continuousAt_const).mul
      (continuousAt_const.mul (hV.pow 2)).rexp).mul (hq.pow n)).mul
      ((hrate.mul hH).add (continuousAt_const.mul hlog)).rexp)).continuousWithinAt

private theorem waiting_error_scale (n : ℕ) {α r Tminus : ℝ}
    (hα : 0 < α) (hr : 0 < r) (hTm : 0 ≤ Tminus) :
    Real.sqrt ((n : ℝ) / (α * r ^ 2 / 2)) *
        Real.sqrt (Hn n * (Tminus * r ^ 2)) =
      Real.sqrt (2 * (n : ℝ) / α) * Real.sqrt (Hn n * Tminus) := by
  have he : (n : ℝ) / (α * r ^ 2 / 2) = (2 * (n : ℝ) / α) / r ^ 2 := by
    field_simp [hα.ne', hr.ne']
  rw [he, Real.sqrt_div (by positivity : 0 ≤ 2 * (n : ℝ) / α),
    show Hn n * (Tminus * r ^ 2) = (Hn n * Tminus) * r ^ 2 by ring,
    Real.sqrt_mul (mul_nonneg (Hn_pos n).le hTm), Real.sqrt_sq hr.le]
  field_simp [hr.ne']

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : ℝ → SmoothRiemannianMetric I M) (s : ℝ) :
    IsFiniteMeasure (sliceVolume g s) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)

/-- On an actual Ricci flow a positive past buffer controls every transport
slice by the original closed-scale Nash entropy. The actual center, scalar
bound, forward mass and volume estimates are all constructed in the proof.
The future parameter may be any real number; in particular this includes
all printed nonnegative future durations. -/
theorem volume_transportNeighborhood_slice_le_entropy
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (p : SlabPoint M a b) {r A Tminus Tplus α : ℝ}
    (hr : 0 < r) (hA : 0 ≤ A) (hTm : 0 ≤ Tminus) (hα : 0 < α)
    (hpast : a ≤ p.2.1 - (Tminus + α) * r ^ 2)
    (hn : 0 < Module.finrank ℝ E) (t : Icc a b) :
    (sliceVolume S.family.metric t.1).real
        {y : M | (y, t) ∈ transportNeighborhood S.family.metric K hK p
          (A * r) (Tminus * r ^ 2) (Tplus * r ^ 2)} ≤
      transportSliceVolumeConstant (Module.finrank ℝ E) A Tminus Tplus α *
        Real.exp ((Function.update
          (fun τ => pointedNashEntropy S.family.metric K (p.2.1 - τ) p.2.1 p.1) 0 0)
          (Tminus * r ^ 2)) * r ^ Module.finrank ℝ E := by
  classical
  let : ConnectedSpace M :=
    { toPreconnectedSpace := ‹PreconnectedSpace M›, toNonempty := ⟨p.1⟩ }
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  let n := Module.finrank ℝ E
  let s := p.2.1 - Tminus * r ^ 2
  let δ := α * r ^ 2 / 2
  let q := Real.sqrt (α / 2)
  let ρ := q * r
  let d := 2 * (1 + A + Real.sqrt (Hn n * Tminus))
  let V := max 1 (d / q)
  let N := (Function.update
    (fun τ => pointedNashEntropy S.family.metric K (p.2.1 - τ) p.2.1 p.1) 0 0)
    (Tminus * r ^ 2)
  let e := Real.sqrt (2 * (n : ℝ) / α) * Real.sqrt (Hn n * Tminus) +
    (n : ℝ) / 2 * Real.log (1 + 2 * Tminus / α)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hq : 0 < q := Real.sqrt_pos.2 (half_pos hα)
  have hρ : 0 < ρ := mul_pos hq hr
  have hρsq : ρ ^ 2 = δ := by
    dsimp only [ρ, q, δ]
    rw [mul_pow, Real.sq_sqrt (half_pos hα).le]
    ring
  have hwait : a ≤ s - 2 * δ := by dsimp only [s, δ]; nlinarith only [hpast]
  have has : a ≤ s := by linarith only [hwait, hδ]
  have hsp : s ≤ p.2.1 := sub_le_self _ (mul_nonneg hTm (sq_nonneg r))
  have hsb : s ≤ b := hsp.trans p.2.2.2
  have hSR (u : ℝ) (hu : u ∈ Ioo a b) (y : M) (v : TangentSpace I y) :
      -2 * ricciTensor (S.family.metric u) y v v ≤
        deriv (fun v' => (S.family.metric v').inner y v v) u := by
    have hd := metricDerivAt S hS ⟨u, hflow hu⟩ y v v
    change HasDerivAt _ (-2 * metricRicciAt (S.family.metric u) y (vec2 v v)) u at hd
    simpa only [metricRicciAt_apply_eq_ricciTensor] using hd.deriv.ge
  obtain ⟨z, hz⟩ := hK.exists_isHnCenter hg hSR has hsp p.2.2.2 p.1
  have hm := volume_transportNeighborhood_slice_le_source_ball S hS hK hg
    hflow hcarrier p (Tplus := Tplus * r ^ 2) (mul_nonneg hA hr.le) hr
    (show 0 < α * r ^ 2 by positivity)
    (show a ≤ p.2.1 - Tminus * r ^ 2 - α * r ^ 2 by nlinarith only [hpast])
    hn hz t
  have hrad : 2 * (r + A * r + Real.sqrt (Hn n * (Tminus * r ^ 2))) = d * r := by
    rw [show Hn n * (Tminus * r ^ 2) = (Hn n * Tminus) * r ^ 2 by ring,
      Real.sqrt_mul (mul_nonneg (Hn_pos n).le hTm), Real.sqrt_sq hr.le]
    dsimp only [d]
    ring
  have hmassscale :
      (n : ℝ) * (Tminus * r ^ 2 + Tplus * r ^ 2) / (2 * (α * r ^ 2)) =
        (n : ℝ) * (Tminus + Tplus) / (2 * α) := by
    field_simp [hr.ne', hα.ne']
  change (sliceVolume S.family.metric t.1).real _ ≤
    2 * Real.exp ((n : ℝ) * (Tminus * r ^ 2 + Tplus * r ^ 2) / (2 * (α * r ^ 2))) *
      (sliceVolume S.family.metric s).real
        (riemannianBallOf (S.family.metric s) z
          (2 * (r + A * r + Real.sqrt (Hn n * (Tminus * r ^ 2))))) at hm
  rw [hrad, hmassscale] at hm
  have hV : 1 ≤ V := le_max_left _ _
  have hradius : d * r ≤ V * ρ := by
    have hdq : d / q ≤ V := le_max_right _ _
    have hd : d ≤ V * q := (div_le_iff₀ hq).mp hdq
    simpa only [ρ, mul_assoc] using mul_le_mul_of_nonneg_right hd hr.le
  have hball := measureReal_mono (μ := sliceVolume S.family.metric s)
    (riemannianBallOf_mono (S.family.metric s) z hradius)
  have haρ : a ≤ s - ρ ^ 2 := by rw [hρsq]; linarith only [hwait, hδ]
  have hR (y : M) : -(n : ℝ) / (2 * δ) ≤
      metricScalarAt (S.family.metric (s - ρ ^ 2)) y := by
    have hh := scalar_lower_bound_from_earlier_slice S hS
      (show s - 2 * δ < s - δ by linarith only [hδ])
      (fun u hu => hcarrier ⟨hwait.trans hu.1, hu.2.trans (by linarith only [hsb, hδ])⟩)
      (fun u hu => hflow ⟨hwait.trans_lt hu.1, hu.2.trans_le
        (by linarith only [hsb, hδ])⟩) y
    rw [show (s - δ) - (s - 2 * δ) = δ by ring] at hh
    rw [hρsq]
    exact hh.le
  have hu := volume_ball_le_entropy_of_initial_scalar_lower S hS hK hg
    hflow hcarrier hρ haρ hsb hn z hV (-(n : ℝ) / (2 * δ)) hR
  have hscalarfactor : (-(n : ℝ) / (2 * δ)) * ρ ^ 2 = -(n : ℝ) / 2 := by
    rw [hρsq]
    field_simp [hδ.ne']
  rw [hscalarfactor] at hu
  have hN := pointedNashEntropy_center_le_of_waiting_time S hS hK hg
    hflow hcarrier hδ hwait p.2.2.2 hn hz
  have hgap : p.2.1 - s = Tminus * r ^ 2 := by dsimp only [s]; ring
  have hratio : (Tminus * r ^ 2) / δ = 2 * Tminus / α := by
    dsimp only [δ]
    field_simp [hr.ne', hα.ne']
  rw [hgap, hratio] at hN
  have he := waiting_error_scale n hα hr hTm
  change Real.sqrt ((n : ℝ) / δ) * Real.sqrt (Hn n * (Tminus * r ^ 2)) =
    Real.sqrt (2 * (n : ℝ) / α) * Real.sqrt (Hn n * Tminus) at he
  rw [he] at hN
  have hNe : Real.exp (pointedNashEntropy S.family.metric K (s - ρ ^ 2) s z) ≤
      Real.exp N * Real.exp e := by
    rw [hρsq, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by simpa only [N, e, add_assoc] using hN)
  have hU : 0 < upperVolumeConstant n (-(n : ℝ) / 2) :=
    zero_lt_one.trans (one_lt_upperVolumeConstant hn _)
  have hballentropy :
      (sliceVolume S.family.metric s).real (riemannianBallOf (S.family.metric s) z (d * r)) ≤
        upperVolumeConstant n (-(n : ℝ) / 2) * (Real.exp N * Real.exp e) *
          Real.exp (upperVolumeRadiusExponent n * V ^ 2) * ρ ^ n := by
    refine hball.trans (hu.trans ?_)
    gcongr
  let c := 2 * Real.exp ((n : ℝ) * (Tminus + Tplus) / (2 * α)) *
    upperVolumeConstant n (-(n : ℝ) / 2) *
    Real.exp (upperVolumeRadiusExponent n * V ^ 2) * q ^ n * Real.exp e
  have hC : transportSliceVolumeConstant n A Tminus Tplus α = 1 + c := by
    simp only [transportSliceVolumeConstant, max_eq_right hTm, c, V, d, q, e]
  calc
    _ ≤ _ := hm
    _ ≤ 2 * Real.exp ((n : ℝ) * (Tminus + Tplus) / (2 * α)) *
        (upperVolumeConstant n (-(n : ℝ) / 2) * (Real.exp N * Real.exp e) *
          Real.exp (upperVolumeRadiusExponent n * V ^ 2) * ρ ^ n) :=
      mul_le_mul_of_nonneg_left hballentropy (by positivity)
    _ = c * Real.exp N * r ^ n := by
      dsimp only [c, ρ]
      rw [mul_pow]
      ring
    _ ≤ transportSliceVolumeConstant n A Tminus Tplus α * Real.exp N * r ^ n := by
      rw [hC]
      gcongr
      linarith

/-- Thickening uses the actual metric at the slice time and keeps the
original entropy reference. Any real thickening parameter is allowed;
its positive part only enlarges the coefficient's radius parameter. -/
theorem volume_thickening_transportNeighborhood_slice_le_entropy
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (p : SlabPoint M a b) {r A Tminus Tplus α : ℝ}
    (hr : 0 < r) (hA : 0 ≤ A) (hTm : 0 ≤ Tminus) (hα : 0 < α)
    (hpast : a ≤ p.2.1 - (Tminus + α) * r ^ 2)
    (hn : 0 < Module.finrank ℝ E) (t : Icc a b) (A' : ℝ) :
    letI : PseudoMetricSpace M := (S.family.metric t.1).toPseudoMetricSpace
    (sliceVolume S.family.metric t.1).real
        (Metric.thickening (A' * r)
          {y : M | (y, t) ∈ transportNeighborhood S.family.metric K hK p
            (A * r) (Tminus * r ^ 2) (Tplus * r ^ 2)}) ≤
      transportSliceVolumeConstant (Module.finrank ℝ E) (A + max 0 A') Tminus Tplus α *
        Real.exp ((Function.update
          (fun τ => pointedNashEntropy S.family.metric K (p.2.1 - τ) p.2.1 p.1) 0 0)
          (Tminus * r ^ 2)) * r ^ Module.finrank ℝ E := by
  let : PseudoMetricSpace M := (S.family.metric t.1).toPseudoMetricSpace
  have hSR (u : ℝ) (hu : u ∈ Ioo a b) (y : M) (v : TangentSpace I y) :
      -2 * ricciTensor (S.family.metric u) y v v ≤
        deriv (fun v' => (S.family.metric v').inner y v v) u := by
    have hd := metricDerivAt S hS ⟨u, hflow hu⟩ y v v
    change HasDerivAt _ (-2 * metricRicciAt (S.family.metric u) y (vec2 v v)) u at hd
    simpa only [metricRicciAt_apply_eq_ricciTensor] using hd.deriv.ge
  have hsub := thickening_transportNeighborhood_slice_subset hK hg p
    (A * r) (Tminus * r ^ 2) (Tplus * r ^ 2) (max 0 A' * r) t hSR
  rw [← add_mul] at hsub
  have hmono := Metric.thickening_mono
    (mul_le_mul_of_nonneg_right (le_max_right 0 A') hr.le)
    {y : M | (y, t) ∈ transportNeighborhood S.family.metric K hK p
      (A * r) (Tminus * r ^ 2) (Tplus * r ^ 2)}
  exact (measureReal_mono (hmono.trans hsub)).trans
    (volume_transportNeighborhood_slice_le_entropy S hS hK hg hflow hcarrier p
      hr (add_nonneg hA (le_max_left _ _)) hTm hα hpast hn t)

/-- At positive past duration, the closed-scale entropy in the slice
theorem is exactly the original pointed Nash entropy printed in the source. -/
theorem volume_transportNeighborhood_slice_le_entropy_of_pos_past
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (p : SlabPoint M a b) {r A Tminus Tplus α : ℝ}
    (hr : 0 < r) (hA : 0 ≤ A) (hTm : 0 < Tminus) (hα : 0 < α)
    (hpast : a ≤ p.2.1 - (Tminus + α) * r ^ 2)
    (hn : 0 < Module.finrank ℝ E) (t : Icc a b) :
    (sliceVolume S.family.metric t.1).real
        {y : M | (y, t) ∈ transportNeighborhood S.family.metric K hK p
          (A * r) (Tminus * r ^ 2) (Tplus * r ^ 2)} ≤
      transportSliceVolumeConstant (Module.finrank ℝ E) A Tminus Tplus α *
        Real.exp (pointedNashEntropy S.family.metric K (p.2.1 - Tminus * r ^ 2)
          p.2.1 p.1) * r ^ Module.finrank ℝ E := by
  have h := volume_transportNeighborhood_slice_le_entropy S hS hK hg hflow hcarrier p
    (Tplus := Tplus) hr hA hTm.le hα hpast hn t
  simpa only [Function.update_of_ne (mul_pos hTm (sq_pos_of_pos hr)).ne'] using h

/-- The positive-past thickening estimate uses the same original entropy
and actual slice metric as the unthickened estimate. -/
theorem volume_thickening_transportNeighborhood_slice_le_entropy_of_pos_past
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (p : SlabPoint M a b) {r A Tminus Tplus α : ℝ}
    (hr : 0 < r) (hA : 0 ≤ A) (hTm : 0 < Tminus) (hα : 0 < α)
    (hpast : a ≤ p.2.1 - (Tminus + α) * r ^ 2)
    (hn : 0 < Module.finrank ℝ E) (t : Icc a b) (A' : ℝ) :
    letI : PseudoMetricSpace M := (S.family.metric t.1).toPseudoMetricSpace
    (sliceVolume S.family.metric t.1).real
        (Metric.thickening (A' * r)
          {y : M | (y, t) ∈ transportNeighborhood S.family.metric K hK p
            (A * r) (Tminus * r ^ 2) (Tplus * r ^ 2)}) ≤
      transportSliceVolumeConstant (Module.finrank ℝ E) (A + max 0 A') Tminus Tplus α *
        Real.exp (pointedNashEntropy S.family.metric K (p.2.1 - Tminus * r ^ 2)
          p.2.1 p.1) * r ^ Module.finrank ℝ E := by
  let : PseudoMetricSpace M := (S.family.metric t.1).toPseudoMetricSpace
  have h := volume_thickening_transportNeighborhood_slice_le_entropy S hS hK hg
    hflow hcarrier p (Tplus := Tplus) hr hA hTm.le hα hpast hn t A'
  simpa only [Function.update_of_ne (mul_pos hTm (sq_pos_of_pos hr)).ne'] using h

end RicciFlow.Bamler.Volume
