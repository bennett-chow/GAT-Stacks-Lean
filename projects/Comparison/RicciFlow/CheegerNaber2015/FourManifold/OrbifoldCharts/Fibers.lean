import RicciFlow.CheegerNaber2015.FourManifold.OrbifoldCharts.LimitMap

/-! Continuity and exact deck fibers of the simultaneous limit map. -/
noncomputable section
open Set Metric Filter Function
open scoped Topology
namespace DifferentialGeometry.FourManifold.IsInwardMetricCover
local notation "V" => EuclideanSpace ℝ (Fin 4)
variable {S : ℕ → Type*} [∀ i, PseudoMetricSpace (S i)] {Y Z : Type*} [MetricSpace Y]
    [MetricSpace Z] {p : ∀ i, S i} {o : Y} {π : V → Z} {a : ℕ → ℝ} {b ε : ℝ}
    {f : ∀ i, V → S i} {U : Ultrafilter ℕ} {C : ExpandingPointedComparisons p o} {F : V → Y}
    (H : IsInwardMetricCover p π a b ε f) (ha : Tendsto a atTop (𝓝 0))
    (L : IsInwardMapLimit C f U b F) (hU : (U : Filter ℕ) ≤ atTop)

include H ha L hU
omit [MetricSpace Z] in
theorem continuousOn_limit (hb : 0 < b) (hε : ε ≤ 1 / 2) : ContinuousOn F (ball 0 b) := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro t ht
  by_cases h : x = 0
  · subst x
    refine ⟨t/3,by positivity,?_⟩
    intro y hy hclose
    have hrad := (abs_le.mp (H.radial_limit ha L hU (mem_ball_zero_iff.mp hy) hb)).2
    rw [L.base]
    rw [dist_zero_right] at hclose
    nlinarith [mul_le_mul_of_nonneg_right hε (norm_nonneg y)]
  obtain ⟨R,hR,hdisk⟩ := H.disk x h (mem_ball_zero_iff.mp hx)
  refine ⟨min R (t/3),lt_min hR (by positivity),?_⟩
  intro y hy hclose
  have hnear := hclose.trans_le (min_le_left ..)
  have Hd := H.tendsto_source_dist ha L hU (mem_ball_zero_iff.mp hy) (mem_ball_zero_iff.mp hx)
  have hl := le_of_tendsto Hd (hU (hdisk.mono fun i hi => hi.1 y hnear))
  linarith [hclose.trans_le (min_le_right ..)]

theorem fiber_limit (hπ : LipschitzWith 1 π) (hπr : ∀ z, dist (π z) (π 0) = ‖z‖)
    (hb : 0 < b) (hε : ε ≤ 1 / 2) {x y : V} (hx : ‖x‖ < b) (hy : ‖y‖ < b) :
    F x = F y ↔ π x = π y := by
  have htip {w : V} (hw : ‖w‖ < b) : F w = o ↔ w = 0 := by
    refine ⟨fun he => ?_,fun he => he ▸ L.base⟩
    have hd := H.radial_limit ha L hU hw hb
    rw [he,dist_self,zero_sub,abs_neg,abs_of_nonneg (norm_nonneg _)] at hd
    exact norm_eq_zero.mp
      (by nlinarith [mul_le_mul_of_nonneg_right hε (norm_nonneg w),norm_nonneg w])
  have hπtip (w : V) : π w = π 0 ↔ w = 0 := by
    rw [← dist_eq_zero, hπr, norm_eq_zero]
  by_cases hx' : x = 0
  · subst x
    constructor
    · intro he
      rw [(htip hy).mp (he.symm.trans L.base)]
    · intro he
      rw [(hπtip y).mp he.symm]
  by_cases hy' : y = 0
  · subst y
    rw [L.base,htip hx,hπtip]
  have hax := ha.eventually_lt_const (norm_pos_iff.mpr hx')
  have hay := ha.eventually_lt_const (norm_pos_iff.mpr hy')
  constructor
  · intro he
    by_contra hn
    obtain ⟨R,hR,hdisk⟩ := H.disk x hx' hx
    let s := min R (dist (π x) (π y))/2
    have hs : 0 < s := half_pos (lt_min hR (dist_pos.mpr hn))
    have hsR : s < R := (half_lt_self (lt_min hR (dist_pos.mpr hn))).trans_le (min_le_left ..)
    have hsd : s < dist (π x) (π y) :=
      (half_lt_self (lt_min hR (dist_pos.mpr hn))).trans_le (min_le_right ..)
    have hil := H.tendsto_source_dist ha L hU hy hx
    rw [he,dist_self] at hil
    obtain ⟨i,⟨hi,hclose⟩,hyi⟩ :=
      (((hdisk.filter_mono hU).and (hil.eventually_lt_const (half_pos hs))).and
        (hay.filter_mono hU)).exists
    obtain ⟨z,hzx,hzl,hzu,hzy⟩ := hi.2 s hs hsR _ hclose
    have hπzy := (H.fiber i z y hzl hzu hyi hy).mp hzy
    have hh := hπ.dist_le_mul z x
    rw [hπzy,dist_comm (π y) (π x)] at hh
    simp only [NNReal.coe_one,one_mul] at hh
    exact (hsd.trans_le hh).not_ge (mem_ball.mp hzx).le
  · intro he
    have hag : ∀ᶠ i in (U : Filter ℕ), C.map i (f i x) = C.map i (f i y) := by
      apply hU
      filter_upwards [hax,hay] with i hix hiy using congrArg (C.map i)
        ((H.fiber i x y hix hx hiy hy).mpr he)
    have hh : (fun i => C.map i (f i x)) =ᶠ[(U : Filter ℕ)] (fun i => C.map i (f i y)) := hag
    exact tendsto_nhds_unique (L.limit x hx) ((L.limit y hy).congr' hh.symm)

end DifferentialGeometry.FourManifold.IsInwardMetricCover
