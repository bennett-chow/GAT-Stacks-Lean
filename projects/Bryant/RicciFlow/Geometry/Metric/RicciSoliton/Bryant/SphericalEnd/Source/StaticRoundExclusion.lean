/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticGoodComparisons
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticTwoSlicePattern

/-! # Static heat domination excludes a weak round cylindrical tangent

Pass to two fixed, eventually good times in separated slabs. A stationary
space with one-point heat domination transports all four early-depth samples
to the later comparison with small error. The two different radii of the
round cylinder prohibit this for every large enough scale index.
-/
open Set Filter MeasureTheory Bamler MetricFlow
open scoped NNReal ENNReal Topology
namespace BryantBlueprint.SphericalEnd
noncomputable section
universe u
variable {I : Set ℝ} (F : MetricFlow.{u} I) (t : I) (p : F.Slice t)

/-- Comparison of the two actual pointed source rows at one spatial
blow-down scale. The isometric inclusion allows the earlier and later
support sets to differ. A Li--Yau bound on a common static carrier
yields this domination after restriction to the supports. -/
def HasStaticRowDomination (l : ℝ≥0) [NeZero l] (C : ℝ≥0) : Prop :=
  let P := F.rescaledPointedPair t p l
  ∀ a b : P.times, (a : ℝ) ∈ Ioo (-2) (-1) → (b : ℝ) ∈ Ioo (-130) (-128) →
    ∃ m : P.flow.Slice a → P.flow.Slice b, Isometry m ∧
      (P.conjugate.probability a).toMeasure.map m ≤
        (C : ℝ≥0∞) • (P.conjugate.probability b).toMeasure

variable {F t p}

private theorem eventually_small_cost {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    (μ : Measure Y) (δ : ℝ) (y : Fin 4 → Y) (hp : ∀ i, 0 < sampleTentMass μ δ (y i))
    (C : ℝ≥0) :
    ∀ᶠ n : ℕ in atTop, ∀ i,
      (C : ℝ≥0∞) * ENNReal.ofReal ((1/2 : ℝ)^n) + ENNReal.ofReal ((1/2 : ℝ)^n) <
        sampleTentMass μ δ (y i) := by
  have h : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have he : Tendsto (fun n : ℕ => ENNReal.ofReal ((1/2 : ℝ)^n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h
  have hx : Tendsto (fun n : ℕ => (C : ℝ≥0∞) * ENNReal.ofReal ((1/2 : ℝ)^n) +
      ENNReal.ofReal ((1/2 : ℝ)^n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, add_zero] using
      (((ENNReal.continuous_const_mul (ENNReal.coe_ne_top (r := C))).tendsto 0).comp he).add he
  exact Filter.eventually_all.mpr fun i => hx.eventually_lt_const (hp i)

/-- A round tangent in the native weak sense contradicts static heat
domination along its defining scales. The argument requires only the
metric round slices and the intrinsic full support of a metric flow pair. -/
theorem not_round_tangentAlong_of_staticRowDomination
    {Q : MetricFlowPair.{u} (Iic (0 : ℝ))} (hQ : HasRoundThreeCylinderSlices Q)
    {scale : ℕ → ℝ≥0} [∀ n, NeZero (scale n)] (C : ℝ≥0)
    (hstat : ∀ n, HasStaticRowDomination F t p (scale n) C) :
    ¬ F.IsTangentFlowAlong t p Q scale := by
  intro h
  obtain ⟨σ, _, B, hg⟩ := exists_comparison_good_ae_of_tangent h (by norm_num : (0:ℝ) < 132)
  have hf {a b : ℝ} (hab : a < b) (ha : -132 ≤ a) (hb : b ≤ 0) :
      ∃ s ∈ Ioo a b, ∀ᶠ n in atTop, s ∈ (B n).good := by
    have hm : volume (Ioo a b) ≠ 0 := (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hab)).ne'
    obtain ⟨s, hs, hh⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hm
      (ae_restrict_of_ae (μ := volume) hg)
    exact ⟨s, hs, hh ⟨ha.trans hs.1.le, hs.2.le.trans hb⟩⟩
  obtain ⟨a,ha,hga⟩ := hf (by norm_num : (-2:ℝ) < -1) (by norm_num) (by norm_num)
  obtain ⟨b,hb,hgb⟩ := hf (by norm_num : (-130:ℝ) < -128) (by norm_num) (by norm_num)
  obtain ⟨haQ,hbQ,δ,_,y,hy,hbad⟩ := round_slice_pair_obstruction hQ
    ⟨a, ha.2.trans (by norm_num)⟩ ⟨b, hb.2.trans (by norm_num)⟩ ha hb
  have hcost := eventually_small_cost (Q.conjugate.probability ⟨a,haQ⟩) δ y hy C
  obtain ⟨n, hgood, hlow⟩ := ((hga.and hgb).and hcost).exists
  let G := B n
  let s : G.good := ⟨a,hgood.1⟩
  let z : G.good := ⟨b,hgood.2⟩
  let P := F.rescaledPointedPair t p (scale (σ n))
  let s' : P.times := ⟨a,(G.C.leftTime false true (G.D.commonTime s)).property.2⟩
  let z' : P.times := ⟨b,(G.C.leftTime false true (G.D.commonTime z)).property.2⟩
  obtain ⟨m, hm, hdom⟩ := hstat (σ n) s' z' ha hb
  have hme : MeasurableEmbedding m := hm.isClosedEmbedding.measurableEmbedding
  have Htest : ∃ w : Fin 4 → Q.flow.Slice ⟨b,hbQ⟩, ∀ i j,
      |dist (y i) (y j) - dist (w i) (w j)| < 4 * δ := @transfer_dominated_distance_pattern
    (P.flow.Slice s') (P.flow.Slice z') (Q.flow.Slice ⟨a,haQ⟩) (Q.flow.Slice ⟨b,hbQ⟩)
    _ _ (P.flow.metric s') (Q.flow.metric _) (Q.flow.metric _) (G.C.metric _) (G.C.metric _)
    (P.flow.measurableSpace s') (Q.flow.measurableSpace _) (Q.flow.measurableSpace _)
    (P.flow.borelSpace s') (Q.flow.borelSpace _) (P.flow.measurableSpace z')
    (Fin 4) (P.flow.metric z') _ _ _ _
    (G.C.isometry_embedding false ⟨s, (G.D.defined s.2).1⟩)
    (G.C.isometry_embedding true ⟨s, (G.D.defined s.2).2⟩)
    (G.C.isometry_embedding false ⟨z, (G.D.defined z.2).1⟩)
    (G.C.isometry_embedding true ⟨z, (G.D.defined z.2).2⟩)
    m hme hm _ _ _ _ _ _ _ hdom
    (G.D.coupling s) (G.D.isCoupling s) (G.D.coupling z) (G.D.isCoupling z)
    (G.D.coupling_cost_le s) (G.D.coupling_cost_le z) δ y hlow
  obtain ⟨w,hw⟩ := Htest
  exact hbad w hw

/-- An at-infinity tangent need not be supplied with a marked scale
sequence. The positive-scale static law rules out every such round tangent. -/
theorem not_round_tangentAtInfinity_of_staticRowDomination
    (C : ℝ≥0) (hstat : ∀ (l : ℝ≥0) [NeZero l], HasStaticRowDomination F t p l C)
    {Q : MetricFlowPair.{u} (Iic (0 : ℝ))} (hQ : HasRoundThreeCylinderSlices Q) :
    ¬ F.IsTangentFlowAtInfinity t p Q := by
  rintro ⟨l, hl, _, h⟩
  let : ∀ n, NeZero (l n) := hl
  exact not_round_tangentAlong_of_staticRowDomination hQ C (fun n => hstat (l n)) h

end
end BryantBlueprint.SphericalEnd
