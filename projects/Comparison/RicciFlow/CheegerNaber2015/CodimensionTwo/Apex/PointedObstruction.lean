import RicciFlow.CheegerNaber2015.CodimensionTwo.Apex.ShortLink
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.Pointed
import Mathlib.Analysis.Normed.Group.AddCircle

/-! Obstruction to radial continuation on spaces approaching a short-link apex. -/

noncomputable section
open Set Filter WithLp
open scoped Topology
namespace Metric.SplitCone

variable {k : ℕ} {Z : Type*} [MetricSpace Z]

/-- For a pointed sequence approaching a split cone with angular reach less than π in
one direction, sufficiently late basepoints fail the stated radial reflection estimate
at every preassigned radius. The tolerance is uniform in that radius. -/
theorem exists_eventual_reflection_obstruction
    (X : ℕ → Type*) [∀ i, PseudoMetricSpace (X i)] (p : ∀ i, X i)
    (hlim : TendstoPointedGromovHausdorff X p (vertex : SplitCone k Z))
    (a : Z) {θ : ℝ} (hθ : θ < Real.pi) (hlink : ∀ b, dist a b ≤ θ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
      ¬ ∀ z ∈ ball (p i) R, ∃ y : X i, dist (p i) y ≤ (1 + η) * dist (p i) z ∧
        (2 - η) * dist (p i) z ≤ dist z y := by
  obtain ⟨e, he, he1, hgap⟩ := exists_transverse_antipode_gap (k := k) hθ a hlink
  let η := e / 16
  have hη : 0 < η := by dsimp only [η]; positivity
  have hη1 : η ≤ 1 := by dsimp only [η]; linarith
  refine ⟨η, hη, hη1, fun R hR => ?_⟩
  let s := R / 8
  let d := e * s / 64
  have hs : 0 < s := by dsimp only [s]; positivity
  have hd : 0 < d := by dsimp only [d]; positivity
  have hsd : d ≤ s / 64 := by
    dsimp only [d]
    nlinarith only [mul_le_mul_of_nonneg_right he1 hs.le, hs]
  have hR8 : R = 8 * s := by dsimp only [s]; ring
  let q : SplitCone k Z := transverseRay ⟨s, hs⟩ a
  have hq : dist q vertex = s := dist_transverseRay_vertex _ _
  filter_upwards [hlim R hR d hd] with i hi
  intro href
  obtain ⟨F, hbase, hdist, hdense⟩ := hi
  let o : ball (p i) R := ⟨p i, mem_ball_self hR⟩
  change F o = vertex at hbase
  obtain ⟨z, hz⟩ := hdense q (mem_ball.mpr (by rw [hq]; linarith only [hR8, hsd, hs]))
  have horig (v : ball (p i) R) :
      |dist vertex (F v) - dist (p i) v.val| ≤ d := hbase ▸ hdist o v
  have hzD := abs_le.mp (horig z)
  have hzlo : s - 2 * d ≤ dist (p i) z.val := by
    have h := dist_triangle q (F z) vertex
    rw [hq, dist_comm q (F z), dist_comm (F z) vertex] at h
    linarith only [h, hz, hzD.2]
  have hzup : dist (p i) z.val ≤ s + 2 * d := by
    have h := dist_triangle vertex q (F z)
    rw [dist_comm vertex q, hq, dist_comm q (F z)] at h
    linarith only [h, hz, hzD.1]
  obtain ⟨y, hy, hzy⟩ := href z z.property
  have hyp : dist (p i) y ≤ (1 + η) * (s + 2 * d) :=
    hy.trans (mul_le_mul_of_nonneg_left hzup (by linarith))
  have hyp2 : dist (p i) y ≤ 3 * s := by
    nlinarith only [hyp, mul_le_mul_of_nonneg_right hη1 (by linarith : 0 ≤ s + 2 * d), hsd, hs]
  let y' : ball (p i) R := ⟨y, mem_ball.mpr (by rw [dist_comm]; linarith only [hyp2, hR8, hs])⟩
  have hyD := (abs_le.mp (horig y')).2
  change dist vertex (F y') - dist (p i) y ≤ d at hyD
  have hyd : dist vertex (F y') ≤ (1 + e) * s := by
    have hηd := mul_le_mul_of_nonneg_right hη1 hd.le
    dsimp only [η, d] at hyp hyD hηd ⊢
    nlinarith only [hyp, hyD, hηd, mul_pos he hs]
  have hcon := hgap ⟨s, hs⟩ (F y') hyd
  change dist q (F y') ≤ (2 - e) * s at hcon
  have hpair := (abs_le.mp (hdist z y')).1
  change -d ≤ dist (F z) (F y') - dist z.val y at hpair
  have hsq := dist_triangle (F z) q (F y')
  have hbelow := mul_le_mul_of_nonneg_left hzlo (by linarith : 0 ≤ 2 - η)
  dsimp only [η, d] at hbelow hcon hzy hz hpair ⊢
  nlinarith only [hsq, hcon, hz, hpair, hzy, hbelow, mul_pos he hs,
    mul_nonneg hη.le hd.le, show η * d = (e / 16) * (e * s / 64) by rfl]

/-- The circle of circumference β<2π has angular reach at most β/2 from every point. -/
theorem exists_eventual_circle_reflection_obstruction {β : ℝ} [Fact (0 < β)]
    (hβ : β < 2 * Real.pi) (X : ℕ → Type*) [∀ i, PseudoMetricSpace (X i)] (p : ∀ i, X i)
    (hlim : TendstoPointedGromovHausdorff X p (vertex : SplitCone k (AddCircle β))) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
      ¬ ∀ z ∈ ball (p i) R, ∃ y : X i, dist (p i) y ≤ (1 + η) * dist (p i) z ∧
        (2 - η) * dist (p i) z ≤ dist z y := by
  apply exists_eventual_reflection_obstruction X p hlim (0 : AddCircle β) (θ := β / 2) (by linarith)
  intro b
  rw [dist_zero_left]
  have hp : 0 < β := Fact.out
  simpa only [abs_of_pos hp] using (AddCircle.norm_le_half_period β hp.ne' (x := b))

end Metric.SplitCone
