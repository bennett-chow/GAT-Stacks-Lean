/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.LimitProjectionCoverage
import HarmonicMaps.Geometry.Reifenberg.StoppingRegularity
import HarmonicMaps.Geometry.SphericalNormalGraph

/-!
# Local lower mass of the actual limit at every positive radius

The existing two-transition stopping budget gives the
small-radius graph estimate and implies the original budget used above the
cutoff. Both branches measure the same actual limit range. No upper mass,
ambient truncation identity, or packing conclusion is asserted.

Source: Chow--Jiang--Naber, working book v69, Chapter6,
`c:reifenberg:all_positive_lower_mass`.
-/
open Set Metric EuclideanGeometry MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace Reifenberg.CutoffData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {c : E → ℝ} {M₁ M₂ : ℝ≥0} (d : CutoffData c M₁ M₂)
  {k : ℕ} {δ : ℝ≥0} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)

/-- The actual limit carrier has spherical lower mass at every positive radius
at most two, centered at its points in B1. The only smallness premise is the
existing two-transition graph budget. The exponent includes k=0. -/
theorem pow_le_sphericalHausdorffMeasure_limitMap_inter_ball_of_stopping_budget
    {x : E} (hx : x ∈ ball (0 : E) 1) (hxrange : x ∈ range (d.limitMap hF))
    {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 2) :
    let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
    let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
    let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
    let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
    let B₁ := F B₀
    let B₂ := F B₁
    B₂ * δ ≤ 1 / 100000 →
      ENNReal.ofReal (r / 200) ^ k ≤
        (Measure.sphericalHausdorffMeasure k : Measure E)
          (range (d.limitMap hF) ∩ ball x r) := by
  classical
  let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
  let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
  let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
  let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
  let B₁ := F B₀
  let B₂ := F B₁
  dsimp only
  intro hreg
  have hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000 :=
    (mul_le_mul_of_nonneg_right (graphBound_le_two_stopping_steps M₁ M₂)
      (show (0 : ℝ≥0) ≤ δ from bot_le)).trans hreg
  rcases le_or_gt (c x) r with hcr | hrc
  · exact (pow_le_pow_left' (ENNReal.ofReal_le_ofReal (by linarith :
      r / 200 ≤ r / 8)) k).trans
      (d.pow_le_sphericalHausdorffMeasure_limitMap_inter_ball
        hF hsmall hx hxrange hr hr2 hcr)
  have hc : 0 < c x := hr.trans hrc
  let ρ : ℝ := c x / 100
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  let σ : ℝ := min ((101 / 100 : ℝ) * c x) ((c x + 2) / 2)
  have hc2 := (hF.cutoff_bounds x hx).2
  have hcσ : c x < σ := lt_min (by linarith) (by linarith)
  have hσ2 : σ < 2 := (min_le_right _ _).trans_lt (by linarith)
  let Q := L x σ
  let P := Q.direction
  let : NormedSpace ℝ P := P.normedSpace
  let : NormedSpace ℝ Pᗮ := Pᗮ.normedSpace
  let : Nonempty Q := by
    obtain ⟨z, hz, _⟩ := hF.intersects x hx σ (hc.trans hcσ) hcσ.le hσ2.le
    exact ⟨⟨z, hz⟩⟩
  have hdim : Module.finrank ℝ P = k :=
    (hF.dimension x hx σ (hc.trans hcσ) hcσ.le hσ2.le).2
  let q : E := orthogonalProjection Q x
  let slope : ℝ≥0 := 200 * B₂ * δ
  obtain ⟨g, _hg, hinc, _hclip, hcenter, hgLip⟩ :=
    d.range_limitMap_exists_lipschitz_graph_at_positive_cutoff hF hx hxrange hc hreg
  let U : Set P := ball 0 ρ
  let G : P → E := fun v => q + (v : E) + (g v : E)
  change G 0 = x at hcenter
  change LipschitzOnWith slope g U at hgLip
  have hzero : (0 : P) ∈ U := mem_ball_self hρ
  have hslope : slope ≤ 1 := by
    change 200 * B₂ * δ ≤ 1
    calc
      200 * B₂ * δ = 200 * (B₂ * δ) := by ring
      _ ≤ 200 * (1 / 100000 : ℝ≥0) :=
        mul_le_mul_of_nonneg_left hreg zero_le
      _ ≤ 1 := by
        exact_mod_cast (by norm_num : (200 : ℝ) * (1 / 100000) ≤ 1)
  have hgLip₁ : LipschitzOnWith 1 g U := hgLip.weaken hslope
  have hGLip : LipschitzOnWith (1 + 1) G U :=
    P.lipschitzOnWith_normalGraph q hgLip₁
  have hgraph : G '' ball (0 : P) (r / 200) ⊆
      range (d.limitMap hF) ∩ ball x r := by
    rintro z ⟨v, hv, rfl⟩
    have hvU : v ∈ U := ball_subset_ball (by dsimp [ρ]; linarith) hv
    refine ⟨hinc ⟨v, hvU, rfl⟩, ?_⟩
    have hn : ‖v‖ < r / 200 := by
      simpa only [mem_ball, dist_zero_right] using hv
    have hh := hGLip.dist_le_mul v hvU 0 hzero
    have hh' : dist (G v) x ≤ 2 * ‖v‖ := by
      simpa only [hcenter, NNReal.coe_add, NNReal.coe_one, dist_zero_right,
        show (1 : ℝ) + 1 = 2 by norm_num] using hh
    change dist (G v) x < r
    linarith
  simpa only [hdim] using P.pow_le_sphericalHausdorffMeasure_of_normalGraph_subset
    q g (by positivity : 0 < r / 200) hgraph

end Reifenberg.CutoffData
end
