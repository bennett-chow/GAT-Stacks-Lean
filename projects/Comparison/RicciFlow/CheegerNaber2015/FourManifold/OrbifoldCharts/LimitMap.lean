import RicciFlow.CheegerNaber2015.FourManifold.OrbifoldCharts.MetricCover

/-! A simultaneous Cartesian limit map for one prescribed sequence of pointed comparisons. -/
noncomputable section
open Set Metric Filter Function
open scoped Topology
namespace DifferentialGeometry.FourManifold
local notation "V" => EuclideanSpace ℝ (Fin 4)
variable {S : ℕ → Type*} [∀ i, PseudoMetricSpace (S i)] {Y Z : Type*} [MetricSpace Y]
    {p : ∀ i, S i} {o : Y} {π : V → Z} {a : ℕ → ℝ} {b ε : ℝ} {f : ∀ i, V → S i}
    {U : Ultrafilter ℕ} {C : ExpandingPointedComparisons p o} {F : V → Y}

/-- Simultaneous convergence in one fixed system of marked comparison maps, including the tip. -/
structure IsInwardMapLimit (C : ExpandingPointedComparisons p o) (f : ∀ i, V → S i)
    (U : Ultrafilter ℕ) (b : ℝ) (F : V → Y) : Prop where
  base : F 0 = o
  limit : ∀ x : V, ‖x‖ < b → Tendsto (fun i => C.map i (f i x)) U (𝓝 (F x))

namespace IsInwardMetricCover
variable (H : IsInwardMetricCover p π a b ε f) (ha : Tendsto a atTop (𝓝 0))
include H ha

theorem eventually_radial {x : V} (hx : ‖x‖ < b) :
    ∀ᶠ i in atTop, |dist (f i x) (p i) - ‖x‖| ≤ ε * ‖x‖ := by
  by_cases h : x = 0
  · subst x
    simp [H.base]
  filter_upwards [ha.eventually_lt_const (norm_pos_iff.mpr h)] with i hi using H.radial i x hi hx

theorem eventually_observed (C : ExpandingPointedComparisons p o) {x : V} (hx : ‖x‖ < b) :
    ∀ᶠ i in atTop, f i x ∈ ball (p i) (C.radius i) := by
  filter_upwards [H.eventually_radial ha hx,C.radius_top.eventually_gt_atTop ((1+ε)*‖x‖)]
    with i hi hR
  exact mem_ball.mpr (by nlinarith only [(abs_le.mp hi).2,hR])

/-- Properness and the marked radial bound produce all parameter limits simultaneously. -/
theorem exists_limit_map [ProperSpace Y] (C : ExpandingPointedComparisons p o)
    (hU : (U : Filter ℕ) ≤ atTop) (hb : 0 < b) : ∃ F, IsInwardMapLimit C f U b F := by
  have hval (x : V) : ∃ y : Y, ‖x‖ < b → Tendsto (fun i => C.map i (f i x)) U (𝓝 y) := by
    by_cases hx : ‖x‖ < b
    · have hbd : ∀ᶠ i in (U : Filter ℕ), C.map i (f i x) ∈ closedBall o ((1+ε)*‖x‖+1) := by
        apply hU
        filter_upwards [H.eventually_observed ha C hx,H.eventually_radial ha hx,
          C.error_zero.eventually_lt_const zero_lt_one] with i hi hmark hδ
        have hd := (abs_le.mp (C.distortion i _ hi _ (mem_ball_self (C.radius_pos i)))).2
        rw [C.base] at hd
        exact mem_closedBall.mpr (by nlinarith only [hd,(abs_le.mp hmark).2,hδ])
      obtain ⟨y,_,hy⟩ := (isCompact_closedBall o ((1+ε)*‖x‖+1)).ultrafilter_le_nhds'
        (U.map (fun i => C.map i (f i x))) hbd
      exact ⟨y,fun _ => hy⟩
    · exact ⟨o,fun h => (hx h).elim⟩
  choose F hF using hval
  refine ⟨F,?_,hF⟩
  have ht := hF 0 (by simpa using hb)
  symm
  simpa only [H.base,C.base,tendsto_const_nhds_iff] using ht

/-- The actual original pair distances converge to the distances of the limit parameters. -/
theorem tendsto_source_dist (L : IsInwardMapLimit C f U b F) (hU : (U : Filter ℕ) ≤ atTop)
    {x y : V} (hx : ‖x‖ < b) (hy : ‖y‖ < b) :
    Tendsto (fun i => dist (f i x) (f i y)) U (𝓝 (dist (F x) (F y))) := by
  have hd := (L.limit x hx).dist (L.limit y hy)
  have hδ := C.error_zero.mono_left hU
  have he : ∀ᶠ i in (U : Filter ℕ),
      |dist (C.map i (f i x)) (C.map i (f i y)) - dist (f i x) (f i y)| ≤ C.error i := by
    apply hU
    filter_upwards [H.eventually_observed ha C hx,H.eventually_observed ha C hy]
      with i hi hj using C.distortion i _ hi _ hj
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hd.sub hδ)
    (by simpa using hd.add hδ)
  · filter_upwards [he] with i hi
    linarith only [(abs_le.mp hi).2]
  · filter_upwards [he] with i hi
    linarith only [(abs_le.mp hi).1]

theorem radial_limit (L : IsInwardMapLimit C f U b F) (hU : (U : Filter ℕ) ≤ atTop)
    {x : V} (hx : ‖x‖ < b) (hb : 0 < b) : |dist (F x) o - ‖x‖| ≤ ε * ‖x‖ := by
  have hd := H.tendsto_source_dist ha L hU hx (show ‖(0:V)‖ < b by simpa using hb)
  simp only [H.base,L.base] at hd
  exact le_of_tendsto ((hd.sub_const _).abs) (hU (H.eventually_radial ha hx))

end IsInwardMetricCover
end DifferentialGeometry.FourManifold
