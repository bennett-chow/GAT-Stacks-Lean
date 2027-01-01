/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Pointwise upper Lipschitz constants, Cheeger1999 Definition1.15(1.16), p439.
The extended nonnegative value records an unbounded upper slope honestly;
Lipschitz maps have finite values. Including the zero quotient at the center
also gives the prescribed value zero at isolated points. -/
noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal
namespace Metric
variable {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y]

/-- The pointwise upper Lipschitz constant is the neighborhood limsup of the
actual distance quotient; it may be infinite for a general function. -/
def pointwiseLipschitz (F : X → Y) (x : X) : ℝ≥0∞ :=
  limsup (fun y => ENNReal.ofReal (dist (F y) (F x) / dist y x)) (𝓝 x)

/-- A local anchor bound controls the actual pointwise upper slope. -/
theorem pointwiseLipschitz_le_of_local_bound (F : X → Y) (x : X)
    {K r : ℝ} (hK : 0 ≤ K) (hr : 0 < r)
    (hlocal : ∀ y, dist x y < r → dist (F x) (F y) ≤ K * dist x y) :
    pointwiseLipschitz F x ≤ ENNReal.ofReal K := by
  apply limsup_le_of_le (by isBoundedDefault)
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  apply ENNReal.ofReal_le_ofReal
  by_cases hxy : y = x
  · subst y
    simpa only [dist_self, div_zero] using hK
  · have hd : 0 < dist y x := dist_pos.mpr hxy
    apply (div_le_iff₀ hd).mpr
    simpa only [dist_comm] using hlocal y (by simpa only [Metric.mem_ball, dist_comm] using hy)

/-- A global Lipschitz constant bounds every pointwise upper slope. -/
theorem _root_.LipschitzWith.pointwiseLipschitz_le {F : X → Y} {A : ℝ≥0}
    (hF : LipschitzWith A F) (x : X) : pointwiseLipschitz F x ≤ A := by
  simpa only [ENNReal.ofReal_coe_nnreal] using
    pointwiseLipschitz_le_of_local_bound F x A.coe_nonneg zero_lt_one
      (fun y _ => hF.dist_le_mul x y)

/-- An upper slope strictly below a real coefficient gives a positive local anchor radius. -/
theorem exists_local_bound_of_pointwise_lt (F : X → Y) (x : X) {K : ℝ}
    (hK : pointwiseLipschitz F x < ENNReal.ofReal K) :
    ∃ r : ℝ, 0 < r ∧ ∀ y, dist x y < r → dist (F x) (F y) ≤ K * dist x y := by
  have hKpos : 0 < K := ENNReal.ofReal_pos.mp (zero_le.trans_lt hK)
  have hev := eventually_lt_of_limsup_lt hK
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨r, hr, ?_⟩
  intro y hy
  by_cases hxy : y = x
  · subst y
    simp
  · have hd : 0 < dist y x := dist_pos.mpr hxy
    have hquot : dist (F y) (F x) / dist y x < K :=
      (ENNReal.ofReal_lt_ofReal_iff hKpos).mp (hball (by simpa only [dist_comm] using hy))
    simpa only [dist_comm] using ((div_lt_iff₀ hd).mp hquot).le

/-- Every strictly larger real coefficient gives an actual positive local anchor radius. -/
theorem _root_.LipschitzWith.exists_local_bound_of_pointwise_lt
    {F : X → Y} {A : ℝ≥0} (hF : LipschitzWith A F) (x : X) {K : ℝ}
    (hK : (pointwiseLipschitz F x).toReal < K) :
    ∃ r : ℝ, 0 < r ∧ ∀ y, dist x y < r → dist (F x) (F y) ≤ K * dist x y := by
  have hfinite : pointwiseLipschitz F x ≠ ∞ :=
    ne_of_lt ((hF.pointwiseLipschitz_le x).trans_lt ENNReal.coe_lt_top)
  exact Metric.exists_local_bound_of_pointwise_lt F x
    ((ENNReal.lt_ofReal_iff_toReal_lt hfinite).mpr hK)

/-- Isolated points have pointwise upper slope zero, including for arbitrary maps. -/
theorem pointwiseLipschitz_eq_zero_of_isOpen_singleton (F : X → Y) (x : X)
    (hx : IsOpen ({x} : Set X)) : pointwiseLipschitz F x = 0 := by
  apply le_antisymm ?_ zero_le
  apply limsup_le_of_le (by isBoundedDefault)
  filter_upwards [hx.mem_nhds (mem_singleton x)] with y hy
  have hyx : y = x := hy
  subst y
  simp

/-- A Lipschitz bound also controls the finite real-valued upper slope. -/
theorem _root_.LipschitzWith.pointwiseLipschitz_toReal_le
    {F : X → Y} {A : ℝ≥0} (hF : LipschitzWith A F) (x : X) :
    (pointwiseLipschitz F x).toReal ≤ A := by
  simpa only [ENNReal.coe_toReal] using
    ENNReal.toReal_mono ENNReal.coe_ne_top (hF.pointwiseLipschitz_le x)

end Metric

/-- Isometries have upper slope one at every nonisolated point. -/
theorem Isometry.pointwiseLipschitz_eq_one
    {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y] {F : X → Y}
    (hF : Isometry F) (x : X) [NeBot (𝓝[≠] x)] :
    pointwiseLipschitz F x = 1 := by
  apply le_antisymm
  · simpa only [ENNReal.coe_one] using hF.lipschitzWith.pointwiseLipschitz_le x
  · apply le_limsup_of_frequently_le (hu_le := by isBoundedDefault)
    have hne : ∃ᶠ y in 𝓝 x, y ≠ x := by
      apply frequently_iff_neBot.mpr
      have heq : {y : X | y ≠ x} = ({x} : Set X)ᶜ := by ext y; simp
      rw [heq]
      exact (inferInstance : NeBot (𝓝[≠] x))
    apply hne.mono
    intro y hy
    rw [hF.dist_eq, div_self (dist_ne_zero.mpr hy), ENNReal.ofReal_one]
