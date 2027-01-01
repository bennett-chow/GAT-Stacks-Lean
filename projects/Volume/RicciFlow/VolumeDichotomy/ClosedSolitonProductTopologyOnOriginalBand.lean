/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSolitonPhysicalProductConvergence
import RicciFlow.VolumeDichotomy.ClosedSolitonParabolicBallProjection

/-! # The natural topology in the original soliton coordinates on an open time band -/
noncomputable section
open Set Filter Metric MeasureTheory Bamler Bamler.MetricFlow
open scoped ENNReal NNReal Topology
namespace RicciFlow.VolumeDichotomy
universe u v
variable {I : Set ℝ} {hI : IsSolitonTimes I} {F : MetricFlow.{u} I}
  {μ : F.ConjugateHeatFlow} {X : Type v} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  (A : SolitonModel hI F μ X)

/-- Continuous projection to the model on the interior of the normalized negative-time
band. The only radius chosen for a neighborhood depends on its center and tolerance. -/
theorem soliton_model_projection_continuousAt_of_affine_drift (o : X) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (drift : ∀ (s t : I) (st : s ≤ t), (s : ℝ) ∈ Icc (-3) (-1) →
      (t : ℝ) ∈ Icc (-2) (-1) → ∀ x : X,
      (∫⁻ z, edist (A.phiInv s x) z ∂F.kernel s t st (A.phiInv t x)) ≤
        ENNReal.ofReal ((a + b * dist o x) * Real.sqrt ((t : ℝ) - s)))
    (p : F.SpaceTime) (left : IsLeftAccumulationTime I p.time)
    (band : (p.time : ℝ) ∈ Ioo (-2) (-1)) :
    ContinuousAt (fun q : F.SpaceTime => A.phi q.time q.point) p := by
  let x := A.phi p.time p.point
  let C := 2 + 8 * (a + b * dist o x)
  have cp : 0 < C := by dsimp only [C]; positivity
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro δ hδ
  let d := min 1 (min (1 / (4 * (b+1))) (δ / (2 * C)))
  have dp : 0 < d := by dsimp only [d]; positivity
  obtain ⟨r,rp,sm,base⟩ := F.exists_parabolicRadius_le p left ⟨d,dp.le⟩ dp
  have rd : (r : ℝ) ≤ d := sm
  have one := rd.trans (min_le_left _ _)
  have square : (r : ℝ)^2 ≤ 1 := by simpa using pow_le_pow_left₀ r.coe_nonneg one 2
  have absorb : 2 * b * r ≤ 1/2 := by
    have q := (le_div_iff₀ (show 0 < 4 * (b+1) by positivity)).mp
      ((rd.trans (min_le_right _ _)).trans (min_le_left _ _))
    nlinarith only [q,r.coe_nonneg]
  have size := (le_div_iff₀ (show 0 < 2*C by positivity)).mp
    ((rd.trans (min_le_right _ _)).trans (min_le_right _ _))
  have sb : (p.time : ℝ) - (r : ℝ)^2 ∈ Icc (-3) (-1) :=
    ⟨by linarith only [square,band.1],(sub_le_self _ (sq_nonneg _)).trans band.2.le⟩
  filter_upwards [F.parabolicBall_mem_nhds p r rp base,
    F.continuous_time.continuousAt (x := p) |>.eventually (isOpen_Ioo.mem_nhds band)]
    with q near live
  have hit : q ∈ F.parabolicBall ⟨p.time,A.phiInv p.time x⟩ r base := by
    rw [show A.phiInv p.time x = p.point from A.phiInv_phi _ _]
    exact near
  have width := soliton_model_projection_of_parabolic_ball_with_linear_drift A o a b ha hb
    drift p.time x r base (Ioo_subset_Icc_self band) sb absorb q (Ioo_subset_Icc_self live) hit
  rw [dist_comm]
  change dist x (A.phi q.time q.point) < δ
  apply width.trans_lt
  change C * r < δ
  linarith only [size,hδ]

/-- On the actual space and physical clock, convergence is precisely convergence
of both model coordinates. The same drift bound gives both implications. -/
theorem soliton_model_tendsto_iff_time_and_space_of_affine_drift (o : X) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (drift : ∀ (s t : I) (st : s ≤ t), (s : ℝ) ∈ Icc (-3) (-1) →
      (t : ℝ) ∈ Icc (-2) (-1) → ∀ x : X,
      (∫⁻ z, edist (A.phiInv s x) z ∂F.kernel s t st (A.phiInv t x)) ≤
        ENNReal.ofReal ((a + b * dist o x) * Real.sqrt ((t : ℝ) - s)))
    {α : Type*} (l : Filter α) (q : α → F.SpaceTime) (p : F.SpaceTime)
    (left : IsLeftAccumulationTime I p.time) (band : (p.time : ℝ) ∈ Ioo (-2) (-1)) :
    Tendsto q l (𝓝 p) ↔ Tendsto (fun i => ((q i).time : ℝ)) l (𝓝 (p.time : ℝ)) ∧
      Tendsto (fun i => A.phi (q i).time (q i).point) l (𝓝 (A.phi p.time p.point)) := by
  constructor
  · intro h
    have proj :=
      soliton_model_projection_continuousAt_of_affine_drift A o a b ha hb drift p left band
    exact ⟨F.continuous_time.continuousAt.tendsto.comp h,proj.tendsto.comp h⟩
  · rintro ⟨time,space⟩
    let x := A.phi p.time p.point
    have back := soliton_model_realization_tendsto_of_point_drift A l (fun i => (q i).time)
      (fun i => A.phi (q i).time (q i).point) p.time x left band time space (a + b * dist o x)
      (fun s t st hs ht => drift s t st ⟨(by norm_num : (-3 : ℝ) ≤ -2).trans hs.1, hs.2⟩ ht x)
    simpa only [x,A.phiInv_phi] using back

end RicciFlow.VolumeDichotomy
