/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScaleProbeComparison
import RicciFlow.MeasureTheory.Measure.SupportOpenPositive

/-! # Finite samples under domination of two laws on a fixed spatial metric

The first and second limiting spaces may use unrelated ambient comparison
spaces. A positive tent function at a prescribed point in the first limit
forces one common source point close to that point in the first comparison
and close to a point of the second limit in the second comparison. The
estimate uses only the two first-moment coupling costs and domination of
the earlier-depth sampling law by the later-depth sampling law.
-/
open Set MeasureTheory
open scoped ENNReal NNReal
namespace BryantBlueprint.SphericalEnd
noncomputable section
variable {X X' Y W A B : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace W]
  [MetricSpace A] [MetricSpace B] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace W]
  [BorelSpace X] [BorelSpace Y] [BorelSpace W]
  [MeasurableSpace X']
  [SecondCountableTopology X] [SecondCountableTopology Y] [SecondCountableTopology W]

/-- Mass weighted by the distance to the exterior of a ball. -/
def sampleTentMass (η₀ : Measure Y) (δ : ℝ) (y : Y) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (δ - dist y z) ∂η₀

theorem sampleTentMass_pos (η₀ : Measure Y) (h : η₀.support = univ)
    (δ : ℝ) (hδ : 0 < δ) (y : Y) : 0 < sampleTentMass η₀ δ y := by
  let : η₀.IsOpenPosMeasure := (Measure.isOpenPosMeasure_iff_support_eq_univ _).mpr h
  rw [sampleTentMass, lintegral_pos_iff_support (by fun_prop)]
  have he : Function.support (fun z : Y => ENNReal.ofReal (δ - dist y z)) = Metric.ball y δ := by
    ext z
    simp [Function.mem_support, Metric.mem_ball, dist_comm y z]
  rw [he]
  exact Metric.isOpen_ball.measure_pos _ (Metric.nonempty_ball.mpr hδ)

omit [SecondCountableTopology X] [SecondCountableTopology Y] [SecondCountableTopology W]
  [BorelSpace W] [MetricSpace W] in
/-- Select a shared source point and a point of the later limiting space.
The quantitative condition involves the mass of just one tent in the
earlier limiting space. -/
theorem select_dominated_sample
    {i : X → A} {j : Y → A} {i' : X' → B} {k : W → B}
    (hi : Isometry i) (hj : Isometry j)
    {m : X → X'} (hm : MeasurableEmbedding m) {μ : Measure X} {ν : Measure X'}
    {η₀ : Measure Y} {η₁ : Measure W} {C r₀ r₁ : ℝ≥0∞}
    (hdom : μ.map m ≤ C • ν) (q : Measure (X × Y)) (hq : q.IsCoupling μ η₀)
    (q' : Measure (X' × W)) (hq' : q'.IsCoupling ν η₁)
    (hc : (∫⁻ z, edist (i z.1) (j z.2) ∂q) ≤ r₀)
    (hc' : (∫⁻ z, edist (i' z.1) (k z.2) ∂q') ≤ r₁)
    (δ : ℝ) (y : Y) (hpos : C * r₁ + r₀ < sampleTentMass η₀ δ y) :
    ∃ x : X, ∃ w : W, dist (i x) (j y) < δ ∧ dist (i' (m x)) (k w) < δ := by
  let f := fun x : X => ENNReal.ofReal (δ - dist (i x) (j y))
  let g := fun z : Y => ENNReal.ofReal (δ - dist y z)
  have hf : Measurable f := (ENNReal.continuous_ofReal.comp
    (continuous_const.sub (hi.continuous.dist continuous_const))).measurable
  have hg : Measurable g := (ENNReal.continuous_ofReal.comp
    (continuous_const.sub (continuous_const.dist continuous_id))).measurable
  by_contra! hn
  let f' := Function.extend m f (fun _ => 0)
  have hf' : Measurable f' := hm.measurable_extend hf measurable_const
  have hfm (x : X) : f' (m x) = f x := hm.injective.extend_apply _ _ _
  have hl : (∫⁻ x, f' x ∂ν) ≤ r₁ := by
    calc
      _ = ∫⁻ z : X' × W, f' z.1 ∂q' := by
        rw [← hq'.fst_eq]
        exact lintegral_map hf' measurable_fst
      _ ≤ ∫⁻ z : X' × W, edist (i' z.1) (k z.2) ∂q' := by
        apply lintegral_mono
        intro z
        dsimp only
        by_cases hz : ∃ x : X, m x = z.1
        · obtain ⟨x, hx⟩ := hz
          rw [← hx, hfm]
          by_cases hxy : dist (i x) (j y) < δ
          · rw [edist_dist]
            exact ENNReal.ofReal_le_ofReal (by
              linarith [hn x z.2 hxy, show 0 ≤ dist (i x) (j y) from dist_nonneg])
          · exact (ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (le_of_not_gt hxy))).le.trans bot_le
        · rw [show f' z.1 = 0 from Function.extend_apply' _ _ _ hz]
          exact bot_le
      _ ≤ _ := hc'
  have hd : (∫⁻ x, f x ∂μ) ≤ C * r₁ := by
    have he : (∫⁻ x, f x ∂μ) = ∫⁻ v, f' v ∂μ.map m := by
      rw [lintegral_map hf' hm.measurable]
      simp only [hfm]
    rw [he]
    apply (lintegral_mono' hdom (le_rfl : f' ≤ f')).trans
    rw [lintegral_smul_measure]
    exact mul_le_mul_of_nonneg_left hl zero_le
  apply hpos.not_ge
  calc
    _ = ∫⁻ z : X × Y, g z.2 ∂q := by
      change (∫⁻ z, g z ∂η₀) = _
      rw [← hq.snd_eq]
      exact lintegral_map hg measurable_snd
    _ ≤ ∫⁻ z : X × Y, f z.1 + edist (i z.1) (j z.2) ∂q := by
      apply lintegral_mono
      intro z
      dsimp only
      rw [edist_dist]
      apply (ENNReal.ofReal_le_ofReal _).trans ENNReal.ofReal_add_le
      rw [← hj.dist_eq y z.2]
      linarith [dist_triangle (i z.1) (j z.2) (j y), dist_comm (j z.2) (j y)]
    _ = (∫⁻ x, f x ∂μ) + ∫⁻ z, edist (i z.1) (j z.2) ∂q := by
      rw [lintegral_add_left (f := fun z : X × Y => f z.1) (hf.comp measurable_fst), ← hq.fst_eq]
      exact congrArg (fun a => a + ∫⁻ z, edist (i z.1) (j z.2) ∂q)
        (lintegral_map hf measurable_fst).symm
    _ ≤ _ := add_le_add hd hc

omit [SecondCountableTopology X] [SecondCountableTopology Y] [SecondCountableTopology W]
  [BorelSpace W] in
/-- Simultaneous realization of any prescribed finite distance pattern
from the earlier-depth limit within four times the comparison tolerance. -/
theorem transfer_dominated_distance_pattern
    {ι : Type*} [MetricSpace X'] {i : X → A} {j : Y → A} {i' : X' → B} {k : W → B}
    (hi : Isometry i) (hj : Isometry j) (hi' : Isometry i') (hk : Isometry k)
    {m : X → X'} (hem : MeasurableEmbedding m) (his : Isometry m) {μ : Measure X} {ν : Measure X'}
    {η₀ : Measure Y} {η₁ : Measure W} {C r₀ r₁ : ℝ≥0∞}
    (hdom : μ.map m ≤ C • ν) (q : Measure (X × Y)) (hq : q.IsCoupling μ η₀)
    (q' : Measure (X' × W)) (hq' : q'.IsCoupling ν η₁)
    (hc : (∫⁻ z, edist (i z.1) (j z.2) ∂q) ≤ r₀)
    (hc' : (∫⁻ z, edist (i' z.1) (k z.2) ∂q') ≤ r₁)
    (δ : ℝ) (y : ι → Y) (hm : ∀ a, C * r₁ + r₀ < sampleTentMass η₀ δ (y a)) :
    ∃ w : ι → W, ∀ a b, |dist (y a) (y b) - dist (w a) (w b)| < 4 * δ := by
  choose x w hx hw using fun a => select_dominated_sample hi hj hem hdom q hq q' hq'
    hc hc' δ (y a) (hm a)
  refine ⟨w, fun a b => ?_⟩
  have h₁ := dist_dist_dist_le (i (x a)) (i (x b)) (j (y a)) (j (y b))
  have h₂ := dist_dist_dist_le (i' (m (x a))) (i' (m (x b))) (k (w a)) (k (w b))
  rw [hi.dist_eq, hj.dist_eq] at h₁
  rw [hi'.dist_eq, his.dist_eq, hk.dist_eq] at h₂
  have h := abs_add_le (dist (y a) (y b) - dist (x a) (x b))
    (dist (x a) (x b) - dist (w a) (w b))
  rw [abs_sub_comm (dist (y a) (y b)) (dist (x a) (x b))] at h
  rw [show dist (y a) (y b) - dist (x a) (x b) + (dist (x a) (x b) - dist (w a) (w b)) =
    dist (y a) (y b) - dist (w a) (w b) by ring] at h
  rw [Real.dist_eq] at h₁ h₂
  linarith [hx a, hx b, hw a, hw b]

end
end BryantBlueprint.SphericalEnd
