/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Volume.CenterReference
import RicciFlow.Bamler.Entropy.NashRicci
import RicciFlow.Bamler.Transport.Neighborhoods
import RicciFlow.Geometry.Flow.RicciFlow.ScalarLowerBound

/-!
# Lower volume of active center balls in a transport neighborhood

The actual past buffer produces a scalar lower bound at a common original
entropy reference. Ordered Nash comparison at the neighborhood's common
slice controls the entropy of each packing pole. The original-reference
center-volume theorem then bounds its active center ball from below.

This is actual-Ricci support for Bamler I, arXiv:2008.07093v3,
`Thm_covering`. It does not resolve the printed Section 9 super-Ricci
scope discrepancy or assert the covering theorem. The active time fraction
is explicit so geometric packing arguments can choose it separately.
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

/-- The lower-volume coefficient depends only on dimension and the
dimensionless neighborhood, maximum-scale and active-time parameters. -/
def packingBallVolumeConstant (n : ℕ) (A Tminus Tplus Λ β : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (4 * Real.pi * Real.exp 1 * β) ^ ((n : ℝ) / 2) *
    Real.exp (-Real.sqrt (3 * (n : ℝ)) - A * Real.sqrt (2 * (n : ℝ)) / Λ -
      (n : ℝ) / 2 * Real.log (1 + 2 * (Tminus + Tplus) / Λ ^ 2))

theorem packingBallVolumeConstant_pos (n : ℕ) (A Tminus Tplus Λ : ℝ)
    {β : ℝ} (hβ : 0 < β) :
    0 < packingBallVolumeConstant n A Tminus Tplus Λ β := by
  unfold packingBallVolumeConstant
  positivity

/-- Joint continuity holds on the natural positive-scale, positive-time
domain with nonnegative total neighborhood duration. -/
theorem continuousOn_packingBallVolumeConstant (n : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ × ℝ =>
      packingBallVolumeConstant n p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      {p | 0 < p.2.2.2.1 ∧ 0 < p.2.2.2.2 ∧ 0 ≤ p.2.1 + p.2.2.1} := by
  intro p hp
  have hΛ : 0 < p.2.2.2.1 := hp.1
  have hβ : 0 < p.2.2.2.2 := hp.2.1
  have hsum : 0 ≤ p.2.1 + p.2.2.1 := hp.2.2
  have hA : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ × ℝ => q.1) p := by fun_prop
  have hT : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ × ℝ => q.2.1 + q.2.2.1) p := by
    fun_prop
  have hL : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ × ℝ => q.2.2.2.1) p := by fun_prop
  have hb : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ × ℝ => q.2.2.2.2) p := by fun_prop
  have hbase : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ × ℝ =>
      4 * Real.pi * Real.exp 1 * q.2.2.2.2) p := continuousAt_const.mul hb
  have hbasepos : 0 < 4 * Real.pi * Real.exp 1 * p.2.2.2.2 := by positivity
  have hpower := hbase.rpow_const (p := (n : ℝ) / 2) (Or.inl hbasepos.ne')
  have hspace : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ × ℝ =>
      q.1 * Real.sqrt (2 * (n : ℝ)) / q.2.2.2.1) p :=
    (hA.mul continuousAt_const).div hL hΛ.ne'
  have harg : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ × ℝ =>
      1 + 2 * (q.2.1 + q.2.2.1) / q.2.2.2.1 ^ 2) p :=
    continuousAt_const.add
      ((continuousAt_const.mul hT).div (hL.pow 2) (pow_ne_zero _ hΛ.ne'))
  have hargpos : 0 < 1 + 2 * (p.2.1 + p.2.2.1) / p.2.2.2.1 ^ 2 := by positivity
  have he : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ × ℝ =>
      Real.exp (-Real.sqrt (3 * (n : ℝ)) -
        q.1 * Real.sqrt (2 * (n : ℝ)) / q.2.2.2.1 -
        (n : ℝ) / 2 * Real.log (1 + 2 * (q.2.1 + q.2.2.1) / q.2.2.2.1 ^ 2))) p :=
    ((continuousAt_const.sub hspace).sub
      (continuousAt_const.mul (harg.log hargpos.ne'))).rexp
  exact ((continuousAt_const.mul hpower).mul he).continuousWithinAt

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

/-- A packing pole in the actual transport neighborhood has a uniformly
positive volume at each active center ball. The entropy is at the fixed
original common reference `t₀-Tminus*r²-Λ²*r²/2`. Scalar bounds, recent
entropy replacement and the center-volume estimate are all derived from
the actual flow. No active-time slice-admissibility premise is needed. -/
theorem
    _root_.RicciFlow.Analysis.Heat.Evolving.IsHnCenter.volume_lower_bound_of_transport_membership
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (p₀ p : SlabPoint M a b) {r A Tminus Tplus Λ β ℓ u : ℝ}
    (hr : 0 < r) (hA : 0 ≤ A) (hTm : 0 ≤ Tminus) (hTp : 0 ≤ Tplus)
    (hΛ : 0 < Λ) (hpast : a ≤ p₀.2.1 - (Tminus + Λ ^ 2) * r ^ 2)
    (hp : p ∈ transportNeighborhood S.family.metric K hK p₀
      (A * r) (Tminus * r ^ 2) (Tplus * r ^ 2))
    (hℓ : 0 < ℓ) (hℓmax : ℓ ≤ Λ * r / 3)
    (hβ : 0 < β) (hβquarter : β ≤ 1 / 4)
    (hβcenter : 64 * Hn (Module.finrank ℝ E) * β ≤ 1)
    (hactive : β * ℓ ^ 2 ≤ p.2.1 - u ∧ p.2.1 - u ≤ 2 * β * ℓ ^ 2)
    (hn : 0 < Module.finrank ℝ E) {z : M}
    (hz : IsHnCenter S.family.metric K p.1 p.2.1 u z) :
    packingBallVolumeConstant (Module.finrank ℝ E) A Tminus Tplus Λ β *
        Real.exp (pointedNashEntropy S.family.metric K
          (p₀.2.1 - Tminus * r ^ 2 - Λ ^ 2 * r ^ 2 / 2) p₀.2.1 p₀.1) *
        ℓ ^ Module.finrank ℝ E ≤
      (riemannianVolumeMeasure I M (S.family.metric u)).real
        (riemannianBallOf (S.family.metric u) z (ℓ / 4)) := by
  classical
  let : ConnectedSpace M :=
    { toPreconnectedSpace := ‹PreconnectedSpace M›, toNonempty := ⟨p₀.1⟩ }
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  let n := Module.finrank ℝ E
  let w := Λ ^ 2 * r ^ 2
  let b₀ := p₀.2.1 - Tminus * r ^ 2
  let σ := b₀ - w / 2
  let q := b₀ - w
  let Δ := p.2.1 - u
  let e := A * Real.sqrt (2 * (n : ℝ)) / Λ +
    (n : ℝ) / 2 * Real.log (1 + 2 * (Tminus + Tplus) / Λ ^ 2)
  let N := pointedNashEntropy S.family.metric K σ p₀.2.1 p₀.1
  have hw : 0 < w := by dsimp only [w]; positivity
  have hΔ : 0 < Δ := (mul_pos hβ (sq_pos_of_pos hℓ)).trans_le hactive.1
  have hup : u < p.2.1 := sub_pos.mp hΔ
  have hℓsq : ℓ ^ 2 ≤ (Λ * r / 3) ^ 2 := by gcongr
  have hΔhalf : Δ ≤ ℓ ^ 2 / 2 := by
    have h := mul_le_mul_of_nonneg_right hβquarter (sq_nonneg ℓ)
    linarith only [hactive.2, h]
  have hΔsmall : Δ ≤ w / 18 := by
    dsimp only [w]
    nlinarith only [hΔhalf, hℓsq]
  obtain ⟨hab₀, _, hb₀p, hptop, hdist⟩ := hp
  have hb₀p₀ : b₀ ≤ p₀.2.1 := sub_le_self _ (mul_nonneg hTm (sq_nonneg r))
  have hσb₀ : σ < b₀ := sub_lt_self b₀ (half_pos hw)
  have hqσ : q < σ := by dsimp only [q, σ]; linarith only [hw]
  have haq : a ≤ q := by dsimp only [q, b₀, w]; nlinarith only [hpast]
  have haσ : a ≤ σ := haq.trans hqσ.le
  have hσu : σ < u := by
    change b₀ ≤ p.2.1 at hb₀p
    dsimp only [σ]
    dsimp only [Δ] at hΔsmall
    linarith only [hb₀p, hΔsmall, hw]
  have hσb : σ ≤ b := hσb₀.le.trans (hb₀p₀.trans p₀.2.2.2)
  have hR (y : M) : -(n : ℝ) / w ≤ metricScalarAt (S.family.metric σ) y := by
    have hh := scalar_lower_bound_from_earlier_slice S hS hqσ
      (fun v hv => hcarrier ⟨haq.trans hv.1, hv.2.trans hσb⟩)
      (fun v hv => hflow ⟨haq.trans_lt hv.1, hv.2.trans_le hσb⟩) y
    rw [show 2 * (σ - q) = w by dsimp only [σ, q]; ring] at hh
    exact hh.le
  let : PseudoMetricSpace M := (S.family.metric b₀).toPseudoMetricSpace
  have hc := pointedNashEntropy_comparison S hS hK hg hflow hcarrier
    haσ hσb₀ hb₀p₀ hb₀p p₀.2.2.2 p.2.2.2 hn (-(n : ℝ) / w) hR p₀.1 p.1
  change N - pointedNashEntropy S.family.metric K σ p.2.1 p.1 ≤
    Real.sqrt ((n : ℝ) / (2 * (b₀ - σ)) - (-(n : ℝ) / w)) *
      distanceAt S.family.metric K hK p₀ p hab₀ hb₀p₀ hb₀p +
      (n : ℝ) / 2 * Real.log ((p.2.1 - σ) / (b₀ - σ)) at hc
  have hspan : b₀ - σ = w / 2 := by dsimp only [σ]; ring
  have hcoeff : Real.sqrt ((n : ℝ) / (2 * (b₀ - σ)) - (-(n : ℝ) / w)) =
      Real.sqrt (2 * (n : ℝ)) / (Λ * r) := by
    rw [hspan, show (n : ℝ) / (2 * (w / 2)) - (-(n : ℝ) / w) =
      2 * (n : ℝ) / w by field_simp [hw.ne']; ring]
    rw [show w = (Λ * r) ^ 2 by dsimp only [w]; ring,
      Real.sqrt_div (by positivity : 0 ≤ 2 * (n : ℝ)), Real.sqrt_sq (mul_pos hΛ hr).le]
  have hspace :
      Real.sqrt ((n : ℝ) / (2 * (b₀ - σ)) - (-(n : ℝ) / w)) *
        distanceAt S.family.metric K hK p₀ p hab₀ hb₀p₀ hb₀p ≤
      A * Real.sqrt (2 * (n : ℝ)) / Λ := by
    have hmul := mul_le_mul hdist.le hcoeff.le (Real.sqrt_nonneg _)
      (mul_nonneg hA hr.le)
    calc
      _ = distanceAt S.family.metric K hK p₀ p hab₀ hb₀p₀ hb₀p *
          Real.sqrt ((n : ℝ) / (2 * (b₀ - σ)) - (-(n : ℝ) / w)) := mul_comm _ _
      _ ≤ (A * r) * (Real.sqrt (2 * (n : ℝ)) / (Λ * r)) := hmul
      _ = _ := by field_simp [hr.ne', hΛ.ne']
  have hratpos : 0 < (p.2.1 - σ) / (b₀ - σ) :=
    div_pos (sub_pos.mpr (hσb₀.trans_le hb₀p)) (sub_pos.mpr hσb₀)
  have hrattop : (p₀.2.1 + Tplus * r ^ 2 - σ) / (b₀ - σ) =
      1 + 2 * (Tminus + Tplus) / Λ ^ 2 := by
    rw [hspan]
    dsimp only [σ, b₀, w]
    field_simp [hr.ne', hΛ.ne']
    ring
  have hratle : (p.2.1 - σ) / (b₀ - σ) ≤ 1 + 2 * (Tminus + Tplus) / Λ ^ 2 := by
    rw [← hrattop]
    exact div_le_div_of_nonneg_right (sub_le_sub_right hptop σ) (sub_pos.mpr hσb₀).le
  have htoppos : 0 < 1 + 2 * (Tminus + Tplus) / Λ ^ 2 := by
    have hsum := add_nonneg hTm hTp
    positivity
  have hlog := Real.strictMonoOn_log.monotoneOn hratpos htoppos hratle
  have hN : N - e ≤ pointedNashEntropy S.family.metric K σ p.2.1 p.1 := by
    have ht := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (n : ℝ) / 2)
    dsimp only [e]
    linarith only [hc, hspace, ht]
  have hv := hz.volume_lower_bound_original_reference S hS hK hg hflow hcarrier
    haσ hσu hup p.2.2.2 hn (show (1 : ℝ) < 2 by norm_num) (-(n : ℝ) / w) hR
  norm_num only [show (2 : ℝ) - 1 = 1 by norm_num, div_one,
    show (1 : ℝ) - (2 : ℝ)⁻¹ = 1 / 2 by norm_num] at hv
  have hΔw : Δ ≤ w := hΔsmall.trans (by linarith only [hw])
  have hloss : Real.sqrt ((n : ℝ) - 2 * Δ * (-(n : ℝ) / w)) ≤
      Real.sqrt (3 * (n : ℝ)) := by
    apply Real.sqrt_le_sqrt
    have hm := mul_le_mul_of_nonneg_right hΔw
      (by positivity : 0 ≤ 2 * (n : ℝ) / w)
    have he : (n : ℝ) - 2 * Δ * (-(n : ℝ) / w) =
        (n : ℝ) + Δ * (2 * (n : ℝ) / w) := by ring
    rw [he]
    have hew : w * (2 * (n : ℝ) / w) = 2 * (n : ℝ) := by field_simp [hw.ne']
    rw [hew] at hm
    linarith only [hm]
  have hentropy : Real.exp (N - e - Real.sqrt (3 * (n : ℝ))) ≤
      Real.exp (pointedNashEntropy S.family.metric K σ p.2.1 p.1 -
        Real.sqrt ((n : ℝ) - 2 * Δ * (-(n : ℝ) / w))) :=
    Real.exp_le_exp.mpr (sub_le_sub hN hloss)
  have hpower :
      (4 * Real.pi * Real.exp 1 * β) ^ ((n : ℝ) / 2) * ℓ ^ n ≤
        (4 * Real.pi * Real.exp 1 * Δ) ^ ((n : ℝ) / 2) := by
    have he : (ℓ ^ 2) ^ ((n : ℝ) / 2) = ℓ ^ n := by
      rw [← Real.rpow_two, ← Real.rpow_mul hℓ.le,
        show (2 : ℝ) * ((n : ℝ) / 2) = (n : ℝ) by ring, Real.rpow_natCast]
    rw [← he, ← Real.mul_rpow (by positivity) (sq_nonneg ℓ)]
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    have hm := mul_le_mul_of_nonneg_left hactive.1
      (by positivity : 0 ≤ 4 * Real.pi * Real.exp 1)
    simpa only [mul_assoc] using hm
  have hrad : Real.sqrt (2 * (Hn n * Δ)) ≤ ℓ / 4 := by
    apply (Real.sqrt_le_left (by positivity : 0 ≤ ℓ / 4)).mpr
    have hfirst := mul_le_mul_of_nonneg_left hactive.2
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Hn_pos n).le)
    have hsecond := mul_le_mul_of_nonneg_right hβcenter (sq_nonneg ℓ)
    nlinarith only [hfirst, hsecond]
  have hvolume := measureReal_mono (μ := riemannianVolumeMeasure I M (S.family.metric u))
    (riemannianBallOf_mono (S.family.metric u) z hrad)
  calc
    _ = (1 / 2 : ℝ) * ((4 * Real.pi * Real.exp 1 * β) ^ ((n : ℝ) / 2) * ℓ ^ n) *
        Real.exp (N - e - Real.sqrt (3 * (n : ℝ))) := by
      dsimp only [packingBallVolumeConstant, N, e, σ, b₀, w, n]
      rw [show pointedNashEntropy S.family.metric K
            (p₀.2.1 - Tminus * r ^ 2 - Λ ^ 2 * r ^ 2 / 2) p₀.2.1 p₀.1 -
          (A * Real.sqrt (2 * (Module.finrank ℝ E : ℝ)) / Λ +
            (Module.finrank ℝ E : ℝ) / 2 * Real.log (1 + 2 * (Tminus + Tplus) / Λ ^ 2)) -
          Real.sqrt (3 * (Module.finrank ℝ E : ℝ)) =
        (-Real.sqrt (3 * (Module.finrank ℝ E : ℝ)) -
          A * Real.sqrt (2 * (Module.finrank ℝ E : ℝ)) / Λ -
          (Module.finrank ℝ E : ℝ) / 2 * Real.log (1 + 2 * (Tminus + Tplus) / Λ ^ 2)) +
          pointedNashEntropy S.family.metric K
            (p₀.2.1 - Tminus * r ^ 2 - Λ ^ 2 * r ^ 2 / 2) p₀.2.1 p₀.1 by ring,
        Real.exp_add]
      ring
    _ ≤ (1 / 2 : ℝ) * (4 * Real.pi * Real.exp 1 * Δ) ^ ((n : ℝ) / 2) *
        Real.exp (pointedNashEntropy S.family.metric K σ p.2.1 p.1 -
          Real.sqrt ((n : ℝ) - 2 * Δ * (-(n : ℝ) / w))) := by
      gcongr
    _ ≤ _ := hv.trans hvolume

end RicciFlow.Bamler.Volume
