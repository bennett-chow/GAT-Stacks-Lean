/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Volume.PackingLower
import RicciFlow.Bamler.Volume.TransportSliceVolume
import RicciFlow.Bamler.Transport.CenterEnclosure

/-!
# Counting active transport-packing poles

Actual center balls of simultaneously active packing poles are disjoint
and lie in one enlarged transport slice. Their volume lower bounds and
the slice-volume upper bound use exactly the same original entropy
reference, so entropy cancels from the spatial count.

This is an actual-Ricci dependency of Bamler I, arXiv:2008.07093v3,
`Thm_covering`. It does not assert the full covering theorem or resolve
the printed Section 9 super-Ricci scope discrepancy.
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

/-- The ratio of the enclosing-slice upper coefficient and the active
center-ball lower coefficient. It has no flow, kernel or entropy input. -/
def spatialPackingCountConstant (n : ℕ) (A Tminus Tplus Λ : ℝ) : ℝ :=
  transportSliceVolumeConstant n (A + Λ) (Tminus + Λ ^ 2 / 2) Tplus (Λ ^ 2 / 2) /
    packingBallVolumeConstant n A Tminus Tplus Λ (centerPackingTimeScale n)

theorem spatialPackingCountConstant_pos (n : ℕ) (A Tminus Tplus : ℝ)
    {Λ : ℝ} (hΛ : 0 < Λ) :
    0 < spatialPackingCountConstant n A Tminus Tplus Λ := by
  apply div_pos
  · exact zero_lt_one.trans
      (one_lt_transportSliceVolumeConstant n (A + Λ) (Tminus + Λ ^ 2 / 2) Tplus
        (by positivity))
  · exact packingBallVolumeConstant_pos n A Tminus Tplus Λ
      (centerPackingTimeScale_pos n)

/-- Joint continuity on positive maximum scales and nonnegative total
neighborhood duration, including either duration equal to zero. -/
theorem continuousOn_spatialPackingCountConstant (n : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ =>
      spatialPackingCountConstant n p.1 p.2.1 p.2.2.1 p.2.2.2)
      {p | 0 < p.2.2.2 ∧ 0 ≤ p.2.1 + p.2.2.1} := by
  let f : (ℝ × ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ × ℝ) :=
    fun p => (p.1 + p.2.2.2, p.2.1 + p.2.2.2 ^ 2 / 2, p.2.2.1, p.2.2.2 ^ 2 / 2)
  let g : (ℝ × ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ × ℝ × ℝ) :=
    fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2, centerPackingTimeScale n)
  have hf : Continuous f := by dsimp only [f]; fun_prop
  have hg : Continuous g := by dsimp only [g]; fun_prop
  have hfm : MapsTo f {p | 0 < p.2.2.2 ∧ 0 ≤ p.2.1 + p.2.2.1}
      {p | 0 < p.2.2.2} := by
    intro p hp
    change 0 < p.2.2.2 ^ 2 / 2
    exact half_pos (sq_pos_of_pos hp.1)
  have hgm : MapsTo g {p | 0 < p.2.2.2 ∧ 0 ≤ p.2.1 + p.2.2.1}
      {p | 0 < p.2.2.2.1 ∧ 0 < p.2.2.2.2 ∧ 0 ≤ p.2.1 + p.2.2.1} := by
    intro p hp
    exact ⟨hp.1, centerPackingTimeScale_pos n, hp.2⟩
  exact ((continuousOn_transportSliceVolumeConstant n).comp hf.continuousOn hfm).div
    ((continuousOn_packingBallVolumeConstant n).comp hg.continuousOn hgm)
    (fun p _ => (packingBallVolumeConstant_pos n p.1 p.2.1 p.2.2.1 p.2.2.2
      (centerPackingTimeScale_pos n)).ne')

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

open Classical in
/-- A finite disjoint transport packing has uniformly bounded active
cardinality at every real time. Each center, volume estimate and scalar
bound is produced from the actual flow. The active set is empty whenever
its time is outside the original slab. -/
theorem card_active_transportPacking_le
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (p₀ : SlabPoint M a b) {r A Tminus Tplus Λ ℓ : ℝ}
    (hr : 0 < r) (hA : 0 ≤ A) (hTm : 0 ≤ Tminus) (hTp : 0 ≤ Tplus)
    (hΛ : 0 < Λ) (hpast : a ≤ p₀.2.1 - (Tminus + Λ ^ 2) * r ^ 2)
    (hℓ : 0 < ℓ) (hℓmax : ℓ ≤ Λ * r / 3)
    (hn : 0 < Module.finrank ℝ E) (F : Finset (SlabPoint M a b))
    (hF : (F : Set (SlabPoint M a b)) ⊆ transportNeighborhood S.family.metric K hK p₀
      (A * r) (Tminus * r ^ 2) (Tplus * r ^ 2))
    (hdis : Set.PairwiseDisjoint (F : Set (SlabPoint M a b))
      (fun p => transportBall S.family.metric K hK p ℓ)) (u : ℝ) :
    ((F.filter (fun p => u ∈ Icc
      (p.2.1 - 2 * centerPackingTimeScale (Module.finrank ℝ E) * ℓ ^ 2)
      (p.2.1 - centerPackingTimeScale (Module.finrank ℝ E) * ℓ ^ 2))).card : ℝ) ≤
      spatialPackingCountConstant (Module.finrank ℝ E) A Tminus Tplus Λ *
        (r / ℓ) ^ Module.finrank ℝ E := by
  classical
  let : ConnectedSpace M :=
    { toPreconnectedSpace := ‹PreconnectedSpace M›, toNonempty := ⟨p₀.1⟩ }
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  let n := Module.finrank ℝ E
  let β := centerPackingTimeScale n
  let J := F.filter (fun p => u ∈ Icc (p.2.1 - 2 * β * ℓ ^ 2) (p.2.1 - β * ℓ ^ 2))
  change (J.card : ℝ) ≤ spatialPackingCountConstant n A Tminus Tplus Λ * (r / ℓ) ^ n
  have hβ : 0 < β := centerPackingTimeScale_pos n
  have hβquarter : β ≤ 1 / 4 := centerPackingTimeScale_le_quarter n
  have hβcenter : 64 * Hn n * β ≤ 1 := mul_centerPackingTimeScale_le_one n
  have hactive {p : SlabPoint M a b} (hp : p ∈ J) :
      β * ℓ ^ 2 ≤ p.2.1 - u ∧ p.2.1 - u ≤ 2 * β * ℓ ^ 2 := by
    have ht := (Finset.mem_filter.mp hp).2
    constructor <;> linarith only [ht.1, ht.2]
  have hmem {p : SlabPoint M a b} (hp : p ∈ J) :
      p ∈ transportNeighborhood S.family.metric K hK p₀
        (A * r) (Tminus * r ^ 2) (Tplus * r ^ 2) :=
    hF (Finset.mem_filter.mp hp).1
  have hℓsq : ℓ ^ 2 ≤ (Λ * r / 3) ^ 2 := by gcongr
  have hw : 0 < Λ ^ 2 * r ^ 2 := by positivity
  have hgapSmall {p : SlabPoint M a b} (hp : p ∈ J) :
      p.2.1 - u ≤ Λ ^ 2 * r ^ 2 / 18 := by
    have h := mul_le_mul_of_nonneg_right hβquarter (sq_nonneg ℓ)
    have hhalf : p.2.1 - u ≤ ℓ ^ 2 / 2 := by linarith only [(hactive hp).2, h]
    nlinarith only [hhalf, hℓsq]
  have hpastF {p : SlabPoint M a b} (hp : p ∈ J) : a ≤ p.2.1 - ℓ ^ 2 := by
    obtain ⟨_, _, hb₀p, _, _⟩ := hmem hp
    nlinarith only [hpast, hb₀p, hℓsq, hw]
  by_cases hJ : J.Nonempty
  · obtain ⟨p, hp⟩ := hJ
    have hau : a ≤ u := by
      obtain ⟨_, _, hb₀p, _, _⟩ := hmem hp
      nlinarith only [hpast, hb₀p, hgapSmall hp, hw]
    have hup {q : SlabPoint M a b} (hq : q ∈ J) : u < q.2.1 :=
      sub_pos.mp ((mul_pos hβ (sq_pos_of_pos hℓ)).trans_le (hactive hq).1)
    have hub : u ≤ b := (hup hp).le.trans p.2.2.2
    let ū : Icc a b := ⟨u, hau, hub⟩
    have hSR (v : ℝ) (hv : v ∈ Ioo a b) (x : M) (w : TangentSpace I x) :
        -2 * ricciTensor (S.family.metric v) x w w ≤
          deriv (fun v' => (S.family.metric v').inner x w w) v := by
      have hd := metricDerivAt S hS ⟨v, hflow hv⟩ x w w
      change HasDerivAt _ (-2 * metricRicciAt (S.family.metric v) x (vec2 w w)) v at hd
      simpa only [metricRicciAt_apply_eq_ricciTensor] using hd.deriv.ge
    let ι := ↥J
    have hcenter (i : ι) : ∃ z : M,
        IsHnCenter S.family.metric K i.1.1 i.1.2.1 u z :=
      hK.exists_isHnCenter hg hSR hau (hup i.2).le i.1.2.2.2 i.1.1
    choose z hz using hcenter
    let Ω (i : ι) := riemannianBallOf (S.family.metric u) (z i) (ℓ / 4)
    let μ := riemannianVolumeMeasure I M (S.family.metric u)
    let U := {y : M | (y, ū) ∈ transportNeighborhood S.family.metric K hK p₀
      ((A + Λ) * r) ((Tminus + Λ ^ 2 / 2) * r ^ 2) (Tplus * r ^ 2)}
    let N := pointedNashEntropy S.family.metric K
      (p₀.2.1 - Tminus * r ^ 2 - Λ ^ 2 * r ^ 2 / 2) p₀.2.1 p₀.1
    let c := packingBallVolumeConstant n A Tminus Tplus Λ β
    let C := transportSliceVolumeConstant n (A + Λ)
      (Tminus + Λ ^ 2 / 2) Tplus (Λ ^ 2 / 2)
    have hc : 0 < c := packingBallVolumeConstant_pos n A Tminus Tplus Λ hβ
    have hΩdis : Pairwise (fun i j => Disjoint (Ω i) (Ω j)) := by
      intro i j hij
      exact disjoint_center_balls_of_disjoint_transportBalls hK hg hSR i.1 j.1 hℓ
        (hpastF i.2) (hpastF j.2) (hactive i.2).2 (hactive j.2).2 (hz i) (hz j)
        (hdis (Finset.mem_filter.mp i.2).1 (Finset.mem_filter.mp j.2).1
          (fun he => hij (Subtype.ext he)))
    have hΩmeas (i : ι) : MeasurableSet (Ω i) := by
      let : PseudoMetricSpace M := (S.family.metric u).toPseudoMetricSpace
      have he : Ω i = Metric.ball (z i) (ℓ / 4) := by
        ext y
        change edist (z i) y < ENNReal.ofReal (ℓ / 4) ↔ dist y (z i) < ℓ / 4
        rw [edist_lt_ofReal, dist_comm]
      rw [he]
      exact measurableSet_ball
    have hΩsub (i : ι) : Ω i ⊆ U :=
      (hz i).ball_subset_transportNeighborhood_slice_of_membership hK hg hSR p₀ i.1 ū
        hr hΛ hpast (hmem i.2) hℓ hℓmax (hactive i.2).2
    have hΩlower (i : ι) : c * Real.exp N * ℓ ^ n ≤ μ.real (Ω i) :=
      (hz i).volume_lower_bound_of_transport_membership S hS hK hg hflow hcarrier
        p₀ i.1 hr hA hTm hTp hΛ hpast (hmem i.2) hℓ hℓmax hβ hβquarter
        hβcenter (hactive i.2) hn
    have hα : 0 < Λ ^ 2 / 2 := half_pos (sq_pos_of_pos hΛ)
    have henlarged : a ≤ p₀.2.1 - (Tminus + Λ ^ 2 / 2 + Λ ^ 2 / 2) * r ^ 2 := by
      convert hpast using 1
      ring
    have hupper : μ.real U ≤ C * Real.exp N * r ^ n := by
      have h := volume_transportNeighborhood_slice_le_entropy_of_pos_past
        S hS hK hg hflow hcarrier p₀ (Tplus := Tplus) hr (add_nonneg hA hΛ.le)
        (add_pos_of_nonneg_of_pos hTm hα) hα henlarged hn ū
      have href : p₀.2.1 - (Tminus + Λ ^ 2 / 2) * r ^ 2 =
          p₀.2.1 - Tminus * r ^ 2 - Λ ^ 2 * r ^ 2 / 2 := by ring
      simpa only [μ, U, C, N, n, ū, sliceVolume, href] using! h
    have hsum : (J.card : ℝ) * (c * Real.exp N * ℓ ^ n) ≤ C * Real.exp N * r ^ n := by
      calc
        _ = ∑ _i : ι, c * Real.exp N * ℓ ^ n := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [show Fintype.card ι = J.card from Fintype.card_coe J]
        _ ≤ ∑ i : ι, μ.real (Ω i) := Finset.sum_le_sum (fun i _ => hΩlower i)
        _ = μ.real (⋃ i : ι, Ω i) := (measureReal_iUnion_fintype hΩdis hΩmeas).symm
        _ ≤ μ.real U := measureReal_mono (iUnion_subset hΩsub)
        _ ≤ C * Real.exp N * r ^ n := hupper
    have hden : 0 < c * Real.exp N * ℓ ^ n := by positivity
    have hcount := (le_div_iff₀ hden).mpr hsum
    calc
      (J.card : ℝ) ≤ (C * Real.exp N * r ^ n) / (c * Real.exp N * ℓ ^ n) := hcount
      _ = spatialPackingCountConstant n A Tminus Tplus Λ * (r / ℓ) ^ n := by
        change (C * Real.exp N * r ^ n) / (c * Real.exp N * ℓ ^ n) =
          (C / c) * (r / ℓ) ^ n
        rw [div_pow]
        field_simp [hc.ne', (Real.exp_pos N).ne', hℓ.ne']
  · have he : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJ
    rw [he, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (spatialPackingCountConstant_pos n A Tminus Tplus hΛ).le
      (pow_nonneg (div_pos hr hℓ).le n)

end RicciFlow.Bamler.Volume
