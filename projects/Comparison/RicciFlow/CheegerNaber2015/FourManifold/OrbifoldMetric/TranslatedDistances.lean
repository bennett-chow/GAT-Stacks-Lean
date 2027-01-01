import RicciFlow.CheegerNaber2015.FourManifold.OrbifoldMetric.EmbeddedDistance
import RicciFlow.CheegerNaber2015.FourManifold.OrbifoldMetric.Coefficients
import RicciFlow.CheegerNaber2015.FourManifold.OrbifoldCharts.MetricData

/-! Local path-distance formulas on the actual original lifted coordinate disks. -/
noncomputable section
open Set Manifold Metric Filter Function
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
variable {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace V (M i)]
    [∀ i, IsManifold (𝓡 4) ∞ (M i)] [∀ i, T2Space (M i)] {Q : RoundSphereQuotient V 3}
    {g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i)} {p : ∀ i, M i} {a : ℕ → ℝ} {b ε : ℝ}
    {P : ∀ i, PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) (M i) ∞}

/-- On a fixed smaller translated disk the original ambient distances agree with the intrinsic
distances of the actual coefficient fields. The same disk and tail work for every interior pair. -/
theorem exists_eventual_inward_coordinate_distances
    (H : ∀ i, IsInwardQuotientChart (g i) (p i) Q (a i) b ε (P i))
    (ha : Tendsto a atTop (𝓝 0)) (hε : ε ≤ 1 / 2) {x : V} (hx : x ≠ 0) (hb : ‖x‖ < b) :
    ∃ s > (0:ℝ), s < ‖x‖ ∧ ‖x‖ + s < b ∧ ∀ᶠ i in atTop,
      (∀ (z : coordinateBall 4 s) (v : V), (1/4:ℝ) * ‖v‖^2 ≤
        pullbackMetricCoefficients (g i) (P i ∘ roundShellCover Q) (z.val+x) v v) ∧
      ∀ z w : coordinateBall 4 s, 2 * ‖z.val‖ < s/6 → 2 * ‖w.val‖ < s/6 →
        quadraticLengthEDist (𝓡 4) (fun (u : coordinateBall 4 s) v =>
          pullbackMetricCoefficients (g i) (P i ∘ roundShellCover Q) (u.val+x) v v) z w =
        riemannianEDistOf (g i) (inwardCartesianPoint (p i) (P i) (z.val+x))
          (inwardCartesianPoint (p i) (P i) (w.val+x)) := by
  obtain ⟨R,hR,hD⟩ := exists_uniform_translated_inward_disk H ha hε hx hb
  let t := min R (min ‖x‖ (b-‖x‖))
  let s := t/2
  have ht : 0 < t := lt_min hR (lt_min (norm_pos_iff.mpr hx) (sub_pos.mpr hb))
  have hst : s < t := half_lt_self ht
  have hsR : s < R := hst.trans_le (min_le_left ..)
  have hsx : s < ‖x‖ := hst.trans_le ((min_le_right ..).trans (min_le_left ..))
  have hsb : ‖x‖+s < b := by linarith [hst.trans_le ((min_le_right R _).trans
    (min_le_right ‖x‖ (b-‖x‖)))]
  have hba {z : V} (hz : z ∈ ball 0 s) : ‖x‖-s < ‖z+x‖ ∧ ‖z+x‖ < b := by
    have hh := abs_norm_sub_norm_le (z+x) x
    rw [add_sub_cancel_right] at hh
    constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2,mem_ball_zero_iff.mp hz]
  refine ⟨s,half_pos ht,hsx,hsb,?_⟩
  filter_upwards [hD,ha.eventually_lt_const (sub_pos.mpr hsx)] with i hi hai
  obtain ⟨D,hDs,he,hEl⟩ := hi
  let f := P i ∘ roundShellCover Q
  have hB : ball (0:V) s ⊆ ball 0 R := ball_subset_ball hsR.le
  have hne {z : V} (hz : z ∈ ball 0 s) : z+x ≠ 0 :=
    norm_pos_iff.mp ((sub_pos.mpr hsx).trans (hba hz).1)
  have hag (z : V) (hz : z ∈ ball 0 s) (v : V) :
      pullbackMetricCoefficients (g i) f (z+x) v v = pullbackMetricCoefficients (g i) D z v v := by
    have hmem : roundShellCover Q (z+x) ∈ (P i).source := by
      apply (H i).source
      change a i < (roundShellCover Q (z+x)).1.val ∧ (roundShellCover Q (z+x)).1.val < b
      rw [roundShellCover_radius _ _ (hne hz)]
      exact ⟨hai.trans (hba hz).1,(hba hz).2⟩
    have hψ : MDifferentiableAt (𝓡 4) (𝓡 4) f (z+x) :=
      ((P i).mdifferentiableAt (by simp) hmem).comp _ ((isLocalDiffeomorphAt_roundShellCover Q
        (hne hz)).mdifferentiableAt (by simp))
    have hd : HasFDerivAt (fun y : V => y+x) (ContinuousLinearMap.id ℝ V) z :=
      (hasFDerivAt_id z).add_const x
    have hcomp : EqOn (f ∘ fun y : V => y+x) D (ball 0 R) := fun y hy => (he y hy).symm
    have h := pullbackMetricCoefficients_fderiv_of_eqOn (g i) isOpen_ball (hB hz)
      hd.differentiableAt hψ hcomp v v
    rwa [hd.fderiv] at h
  constructor
  · intro z v
    rw [hag z z.property]
    convert hEl.lower z.val (hB z.property) v using 1 <;> norm_num
  intro z w hz hw
  have heq : (fun (u : coordinateBall 4 s) (v : TangentSpace (𝓡 4) u) =>
      pullbackMetricCoefficients (g i) f (u.val+x) v v) =
      fun u v => pullbackMetricCoefficients (g i) D u.val v v :=
    funext fun u => funext fun v => hag u.val u.property v
  change quadraticLengthEDist (𝓡 4) _ z w = _
  rw [heq,inwardCartesianPoint_eq _ _ (hne z.property),inwardCartesianPoint_eq _ _ (hne w.property)]
  rw [← he z.val (hB z.property),← he w.val (hB w.property)]
  exact embedded_disk_quadraticLengthEDist_eq (s := s) (half_pos ht) hsR hDs hEl z w
    (by linarith) (by linarith)

end DifferentialGeometry.FourManifold
