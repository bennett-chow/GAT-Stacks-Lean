/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ChartBracketConvergence
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ChartDefectVanishing

/-! # Constant distinguished Perelman brackets from vanishing weighted errors -/
noncomputable section
open Set Filter MeasureTheory Topology Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow.Entropy RicciFlow.Analysis.Entropy
open scoped Topology Manifold ContDiff ENNReal NNReal
namespace Bamler.MetricFlow.SmoothConvergence
universe u v
variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}

/-- Vanishing weighted errors with convergent numerical anchors identify the differential
bracket everywhere on the actual smooth chart of the measured limit. -/
theorem ConvergenceChart.bracket_eq_of_integral_error (hS : Setting P C J H)
    (K : ConvergenceChart P C J) {t τ W : ℝ} (ht : t ∈ interior K.lim.times) (hτ : 0 < τ)
    (e : ∀ n, (P (some n)).flow.SpaceTime → ℝ) (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 W))
    (hchart : ∀ n (hn : t ∈ interior (K.chart n).times) y,
      e n ((K.chart n).toSpaceTime (y, ⟨t, interior_subset hn⟩)) =
        |(K.chart n).distinguishedBracket (P (some n)) (hS.ordConnected_times _) t τ y - a n|)
    (hm : ∀ n (hn : t ∈ (P (some n)).times),
      Measurable (fun y : (P (some n)).flow.Slice ⟨t,hn⟩ => e n ⟨⟨t,hn⟩,y⟩))
    (b : ℕ → ℝ≥0∞) (hb : Tendsto b atTop (𝓝 0)) (hbound : ∀ᶠ n in atTop,
      ∀ hn : t ∈ (P (some n)).times, (∫⁻ y, ENNReal.ofReal (e n ⟨⟨t,hn⟩,y⟩)
        ∂((P (some n)).conjugate.probability ⟨t,hn⟩).toMeasure) ≤ b n) (p : K.lim.Carrier) :
    K.lim.distinguishedBracket (P none) (hS.ordConnected_times none) t τ p = W := by
  let w := K.lim.distinguishedBracket (P none) (hS.ordConnected_times none) t τ
  let v := pullFun K.lim id (nonterminalDensity (hS.ordConnected_times none) (P none).conjugate)
  obtain ⟨l,r,hlr,hs⟩ := K.lim.exists_isConjugateHeatOn_pullFun_nonterminalDensity
    (hS.ordConnected_times none) (P none).conjugate ht
  have hsm := hs.sliceSmooth t (Ioo_subset_Icc_self hlr)
  have hpos (x : K.lim.Carrier) : 0 < v (t,x) :=
    K.lim.pullFun_nonterminalDensity_pos _ (hS.ordConnected_times none) ht
  have hw : Continuous w := (perelmanDifferentialBracket_contMDiff (K.lim.metric t) τ
    (contMDiff_perelmanPotential hsm hpos hτ _)).continuous
  have hx (y : K.lim.Carrier) :
      Tendsto (fun n => pullFun (K.chart n) (K.toCarrier n) (e n) (t,y)) atTop (𝓝 |w y - W|) := by
    apply (((K.tendsto_distinguishedBracket hS ht hτ y).sub ha).abs).congr'
    filter_upwards [K.eventually_embedding] with n hn
    have hi := interior_mono hn.1 ht
    simpa only [SmoothConvergence.pullFun, dite_eq_left (interior_subset hi), Function.comp_apply]
      using (hchart n hi (K.toCarrier n y)).symm
  have hz := K.eq_zero_of_weighted_error_tendsto_zero hS ht e (fun y => |w y - W|)
    (hw.sub continuous_const).abs (fun _ => abs_nonneg _) hm hx b hb hbound p
  exact sub_eq_zero.mp (abs_eq_zero.mp hz)

end Bamler.MetricFlow.SmoothConvergence
