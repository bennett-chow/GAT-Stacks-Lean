import RicciFlow.CheegerNaber2015.FourManifold.OrbifoldCharts.Fibers
import RicciFlow.CheegerNaber2015.FourManifold.RadialAtlas.MarkedMaps

/-! A fixed interior ball of the actual ambient limit is covered by the Cartesian limit map. -/
noncomputable section
open Set Metric Filter Function
open scoped Topology
namespace DifferentialGeometry.FourManifold.IsInwardMetricCover
local notation "V" => EuclideanSpace ℝ (Fin 4)
variable {S : ℕ → Type*} [∀ i, PseudoMetricSpace (S i)] {Y Z : Type*} [MetricSpace Y]
    {p : ∀ i, S i} {o : Y} {π : V → Z} {a : ℕ → ℝ} {b ε : ℝ}
    {f : ∀ i, V → S i} {U : Ultrafilter ℕ} {C : ExpandingPointedComparisons p o} {F : V → Y}

theorem limit_captures_ball (H : IsInwardMetricCover p π a b ε f) (ha : Tendsto a atTop (𝓝 0))
    (L : IsInwardMapLimit C f U b F) (hU : (U : Filter ℕ) ≤ atTop)
    (hb : 0 < b) (hε : ε ≤ 1 / 2) : ball o (b/4) ⊆ F '' closedBall 0 (b/2) := by
  classical
  intro y hy
  by_cases hy' : y = o
  · exact ⟨0,mem_closedBall_self (half_pos hb).le,L.base.trans hy'.symm⟩
  have ht := dist_pos.mpr hy'
  obtain ⟨q,hq,hqy,_⟩ := C.exists_recentered_lifts y
  have hcy : Tendsto (fun i => C.map i (q i)) atTop (𝓝 y) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      hqy C.error_zero)
  have hdist := C.tendsto_dist_of_convergent_lifts hq (B := 0)
    (Eventually.of_forall fun i => (dist_self (p i)).le) hcy
    (show Tendsto (fun i => C.map i (p i)) atTop (𝓝 o) by
      simpa only [C.base] using tendsto_const_nhds)
  have hcap : ∀ᶠ i in atTop, ∃ z : V, f i z = q i ∧
      |dist (q i) (p i) - ‖z‖| ≤ ε*‖z‖ := by
    filter_upwards [ha.eventually_lt_const (half_pos ht),
      hdist.eventually_const_lt (half_lt_self ht),
      hdist.eventually_lt_const ((mem_ball.mp hy).trans (by linarith : b/4 < b))]
      with i hai hlo hhi using H.lift i _ (hai.trans hlo) hhi
  let W (i : ℕ) (z : V) := f i z = q i ∧ |dist (q i) (p i) - ‖z‖| ≤ ε*‖z‖
  let z (i : ℕ) := if h : ∃ z, W i z then h.choose else 0
  have hz : ∀ᶠ i in atTop, W i (z i) := hcap.mono fun i hi => by
    simpa only [z,dite_eq_left (show ∃ z, W i z from hi)] using hi.choose_spec
  have hK : ∀ᶠ i in (U : Filter ℕ), z i ∈ closedBall (0:V) (b/2) := by
    apply hU
    filter_upwards [hz,hdist.eventually_lt_const (mem_ball.mp hy)] with i hi hsmall
    apply mem_closedBall_zero_iff.mpr
    nlinarith only [(abs_le.mp hi.2).1,mul_le_mul_of_nonneg_right hε (norm_nonneg (z i)),hsmall]
  obtain ⟨x,hx,hlim⟩ := (isCompact_closedBall (0:V) (b/2)).ultrafilter_le_nhds' (U.map z) hK
  have hxlim : Tendsto z U (𝓝 x) := hlim
  have hxb : ‖x‖ < b := (mem_closedBall_zero_iff.mp hx).trans_lt (half_lt_self hb)
  have hx' : x ≠ 0 := by
    intro he
    have hh := le_of_tendsto_of_tendsto (hdist.mono_left hU) ((hxlim.norm).const_mul (1+ε))
      (hU (hz.mono (fun i hi => by nlinarith only [(abs_le.mp hi.2).2])))
    rw [he,norm_zero,mul_zero] at hh
    exact ht.not_ge hh
  obtain ⟨R,hR,hdisk⟩ := H.disk x hx' hxb
  have hclose : ∀ᶠ i in (U : Filter ℕ), dist (q i) (f i x) ≤ 2*dist (z i) x := by
    filter_upwards [hU hdisk,hU hz,hxlim.eventually (ball_mem_nhds x hR)]
      with i hi hw hnear using hw.1 ▸ hi.1 (z i) hnear
  have hm : Tendsto (fun i => dist (q i) (f i x)) U (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) hclose
      (by simpa using (tendsto_iff_dist_tendsto_zero.mp hxlim).const_mul 2)
  have hcomp : ∀ᶠ i in (U : Filter ℕ),
      dist (C.map i (q i)) (C.map i (f i x)) ≤ dist (q i) (f i x) + C.error i := by
    apply hU
    filter_upwards [hq,C.radius_top.eventually_gt_atTop (dist y o+2),
      H.eventually_observed ha C hxb]
      with i hi hR' hobs
    have he := (abs_le.mp (C.distortion i _ (hi.trans_lt hR') _ hobs)).2
    linarith
  have hd₀ : Tendsto (fun i => dist (C.map i (q i)) (C.map i (f i x))) U (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) hcomp
      (by simpa using hm.add (C.error_zero.mono_left hU))
  have he := tendsto_nhds_unique ((hcy.mono_left hU).dist (L.limit x hxb)) hd₀
  exact ⟨x,hx,(dist_eq_zero.mp he).symm⟩

end DifferentialGeometry.FourManifold.IsInwardMetricCover
