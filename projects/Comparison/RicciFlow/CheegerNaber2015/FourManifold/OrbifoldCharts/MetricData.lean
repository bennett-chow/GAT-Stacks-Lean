import RicciFlow.CheegerNaber2015.FourManifold.OrbifoldCharts.TranslatedDisks
import RicciFlow.CheegerNaber2015.FourManifold.OrbifoldCharts.MetricCover

/-! The distance, lifting, and local capture estimates of the original inward Cartesian cover. -/
noncomputable section
open Set Manifold Metric Filter Function
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)

variable {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace V (M i)]
    [∀ i, IsManifold (𝓡 4) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] {Q : RoundSphereQuotient V 3} [Fintype Q.ρ.range]
    {g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i)} {p : ∀ i, M i} {a : ℕ → ℝ} {b ε : ℝ}
    {P : ∀ i, PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) (M i) ∞}

/-- Cartesian representatives of an original inward chart, extended at the origin by its
marked center. Assertions away from the center use the natural domain of the chart. -/
def inwardCartesianPoint {T : Type*} [TopologicalSpace T] [ChartedSpace V T] (p : T)
    (P : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) T ∞) (x : V) : T := by
  classical
  exact if x = 0 then p else P (roundShellCover Q x)

omit [Fintype Q.ρ.range] in
theorem inwardCartesianPoint_eq {T : Type*} [TopologicalSpace T] [ChartedSpace V T] (p : T)
    (P : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) T ∞) {x : V} (hx : x ≠ 0) :
    inwardCartesianPoint p P x = P (roundShellCover Q x) := by
  simp only [inwardCartesianPoint,ite_eq_right hx]

theorem isInwardMetricCover_cartesianPoints
    (H : ∀ i, IsInwardQuotientChart (g i) (p i) Q (a i) b ε (P i))
    (ha : Tendsto a atTop (𝓝 0)) (hap : ∀ i, 0 ≤ a i) (hε : ε ≤ 1 / 2) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    IsInwardMetricCover p (orbitProjection Q.ρ.range) a b ε
      (fun i => inwardCartesianPoint (p i) (P i)) := by
  classical
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let f (i : ℕ) := inwardCartesianPoint (p i) (P i)
  have hf (i : ℕ) {x : V} (hx : x ≠ 0) : f i x = P i (roundShellCover Q x) :=
    inwardCartesianPoint_eq _ _ hx
  have hsrc (i : ℕ) {x : V} (hl : a i < ‖x‖) (hu : ‖x‖ < b) :
      roundShellCover Q x ∈ (P i).source := by
    apply (H i).source
    change a i < (roundShellCover Q x).1.val ∧ (roundShellCover Q x).1.val < b
    rw [roundShellCover_radius _ _ (norm_pos_iff.mp ((hap i).trans_lt hl))]
    exact ⟨hl,hu⟩
  change IsInwardMetricCover p _ a b ε f
  refine ⟨fun i => ite_eq_left rfl,?_,?_,?_,?_⟩
  · intro i x hl hu
    have hx := norm_pos_iff.mp ((hap i).trans_lt hl)
    have hh := (H i).radial _ (hsrc i hl hu)
    rw [roundShellCover_radius _ _ hx] at hh
    rw [hf i hx]
    exact hh
  · intro i x y hxl hxu hyl hyu
    have hx := norm_pos_iff.mp ((hap i).trans_lt hxl)
    have hy := norm_pos_iff.mp ((hap i).trans_lt hyl)
    rw [hf i hx,hf i hy,← roundShellCover_eq_iff_orbitProjection_eq Q hx hy]
    exact ⟨(P i).injOn (hsrc i hxl hxu) (hsrc i hyl hyu),congrArg (P i)⟩
  · intro i y hl hu
    have hs := (H i).capture (show (riemannianEDistOf (g i) y (p i)).toReal ∈ Ioo (a i) b
      from ⟨hl,hu⟩)
    obtain ⟨z,hz,he⟩ := exists_nonzero_roundShellCover_preimage Q ((P i).symm y)
    have hrinv : P i ((P i).symm y) = y := (P i).right_inv hs
    have hfe : f i z = y := by rw [hf i hz,he,hrinv]
    have hm := (H i).radial _ (he.symm ▸ (P i).map_target hs)
    rw [roundShellCover_radius Q z hz,he,hrinv] at hm
    exact ⟨z,hfe,hm⟩
  · intro x hx hb
    obtain ⟨R,hR,hh⟩ := exists_uniform_translated_inward_disk H ha hε hx hb
    let r := min (min (‖x‖/4) ((b-‖x‖)/2)) R
    have hr : 0 < r := lt_min (lt_min (by positivity) (by linarith)) hR
    have hrR : r ≤ R := min_le_right ..
    have hrx : r ≤ ‖x‖/4 := (min_le_left ..).trans (min_le_left ..)
    have hrb : r ≤ (b-‖x‖)/2 := (min_le_left ..).trans (min_le_right ..)
    refine ⟨r,hr,?_⟩
    filter_upwards [hh,ha.eventually_lt_const (half_pos (norm_pos_iff.mpr hx))] with i hi ha'
    obtain ⟨D,hD,he,hEll⟩ := hi
    have hroom {z : V} (hz : z ∈ ball x r) : a i < ‖z‖ ∧ ‖z‖ < b := by
      have hdist := abs_norm_sub_norm_le z x
      rw [← dist_eq_norm] at hdist
      exact ⟨by linarith [mem_ball.mp hz,(abs_le.mp hdist).1],
        by linarith [mem_ball.mp hz,(abs_le.mp hdist).2]⟩
    have hq {z : V} (hz : z ∈ ball 0 r) : D z = f i (z+x) := by
      have hzx : z+x ∈ ball x r := by simpa [mem_ball,dist_eq_norm] using hz
      exact (he z (ball_subset_ball hrR hz)).trans (hf i
        (norm_pos_iff.mp ((hap i).trans_lt (hroom hzx).1))).symm
    have hcenter : D 0 = f i x := by simpa using hq (mem_ball_self hr)
    constructor
    · intro z hz
      have hw : z-x ∈ ball 0 r := by simpa [mem_ball,dist_eq_norm] using hz
      have hD' := embedded_disk_edist_le hD hEll (ball_subset_ball hrR hw) (mem_ball_self hR)
      rw [hq hw,sub_add_cancel,hcenter] at hD'
      change edist (f i z) (f i x) ≤ ENNReal.ofReal 2 * edist (z-x) 0 at hD'
      have he' := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (edist_ne_top _ _)) hD'
      rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 2),
        ←dist_edist,←dist_edist,dist_zero_right] at he'
      exact he'
    · intro s hs hsr y hy
      have hball : y ∈ riemannianBallOf (g i) (D 0) (s*(1/2)) := by
        rw [hcenter]
        change edist (f i x) y < ENNReal.ofReal (s*(1/2))
        rw [edist_dist,dist_comm,ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg]
        linarith
      obtain ⟨z,hz,hzy⟩ := embedded_disk_contains_ball hs (hsr.trans_le hrR) hD hEll hball
      have hzx : z+x ∈ ball x s := by simpa [mem_ball,dist_eq_norm] using hz
      have hzr := hroom (ball_subset_ball hsr.le hzx)
      exact ⟨z+x,hzx,hzr.1,hzr.2,(hq (ball_subset_ball hsr.le hz)).symm.trans hzy⟩

end DifferentialGeometry.FourManifold
