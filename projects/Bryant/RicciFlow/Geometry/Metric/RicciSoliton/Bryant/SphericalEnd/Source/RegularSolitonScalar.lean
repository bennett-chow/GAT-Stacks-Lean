/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ChartBracketConvergence
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ChartDefectVanishing
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalChartBracket
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OriginalSubsequencePairs

/-! # The distinguished shrinking-soliton scalar identity on every genuine smooth chart

On the entropically selected original closed sources, the weight is their
physical fundamental kernel and their scalar soliton errors tend to zero.
Bamler II's regular charts identify these errors with intrinsic differential
brackets converging pointwise. Truncation and compact convergence of the
weighted integral give the limiting identity of Bamler III, Theorem 15.69.
-/
noncomputable section
open Set Filter Topology MeasureTheory Bamler Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow.Entropy RicciFlow.Analysis.Entropy
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Structure
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.MetricFlowPair
open scoped Topology ENNReal NNReal Manifold ContDiff
namespace BryantBlueprint
universe u v
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}

theorem PhysicalSourceSlabs.scalarBracketError_eq_distinguishedBracket
    {R : PhysicalTangentSequence S Q} (B : PhysicalSourceSlabs R) (j : ℕ) (r : ℝ)
    (φ : (B.supportedPair j).flow.RegularChart) (t : φ.times) (ht : (t : ℝ) < 0)
    (hti : (t : ℝ) ∈ interior φ.times) (p : φ.Carrier) :
    B.scalarBracketError j r (φ.toSpaceTime (p,t)) =
      |φ.distinguishedBracket (B.supportedPair j) ordConnected_Ioc t (0 - (t : ℝ)) p -
        pointedNashEntropy (R.physicalMetricFamily (B.index j)) (B.normalizedKernel j) (0-r^2) 0
          ((S.coords (R.physicalPoleTime (B.index j))).symm (R.physicalPole (B.index j)))| := by
  let v := pullFun φ id (nonterminalDensity ordConnected_Ioc (B.supportedPair j).conjugate)
  have hpos (y : φ.Carrier) : 0 < v (t,y) :=
    φ.pullFun_nonterminalDensity_pos (B.supportedPair j) ordConnected_Ioc hti
  have hdim := (B.supportedChart_pullMetric j φ t ht p).1
  have hpot : B.chartPotential j φ t =
      perelmanPotential φ.dim (0 - (t : ℝ)) (fun y => v (t,y)) := by
    rw [perelmanPotential_eq_neg_log (sub_pos.mpr ht) hpos,hdim]
    funext y
    unfold PhysicalSourceSlabs.chartPotential
    norm_num [v,SmoothConvergence.pullFun,t.2]
  rw [B.scalarBracketError_eq_chart j r φ t ht p,hpot]
  rfl

/-- On every interior point of every actual regular convergence chart, the
distinguished Perelman scalar differential bracket equals the common limiting
pointed Nash entropy. The conclusion holds on every cofinal physical subsequence. -/
theorem EntropyFlatTangent.distinguishedBracket_eq_entropy
    {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
    (E : EntropyFlatTangent S (ofConjugateHeatFlowSupport μ))
    (B : PhysicalSourceSlabs E.toPhysicalTangentSequence) {ρ : ℕ → ℕ} (hρ : StrictMono ρ)
    {A J : Set ℝ} {H : ℝ≥0}
    {C : Correspondence.{u, v} (fun o => (B.subsequencePairs ρ o).flow) A}
    (hS : Setting (B.subsequencePairs ρ) C J H) (K : ConvergenceChart (B.subsequencePairs ρ) C J)
    {t : ℝ} (ht : t ∈ interior K.lim.times) (ht₀ : t < 0) (p : K.lim.Carrier) :
    K.lim.distinguishedBracket (ofConjugateHeatFlowSupport μ) (hS.ordConnected_times none)
      t (0-t) p = E.entropy := by
  let r := Real.sqrt (-t)
  have hr : 0 < r := Real.sqrt_pos.mpr (neg_pos.mpr ht₀)
  have hr2 : r ^ 2 = -t := Real.sq_sqrt (neg_nonneg.mpr ht₀.le)
  have hw : t ∈ Icc (splittingStart 0 1 r) (splittingEnd 0 1 r) := by
    simp [splittingStart,splittingEnd,hr2]
  obtain ⟨err,herr,htrue⟩ := E.exists_supported_scalar_error_bound B hr zero_lt_one hw
  let u := fun n => B.scalarBracketError (ρ n) r
  let w := K.lim.distinguishedBracket (ofConjugateHeatFlowSupport μ)
    (hS.ordConnected_times none) t (0-t)
  have hc : Continuous w := by
    let v := pullFun K.lim id (nonterminalDensity (hS.ordConnected_times none)
      (ofConjugateHeatFlowSupport μ).conjugate)
    obtain ⟨a,b,hab,hcd⟩ := K.lim.exists_isConjugateHeatOn_pullFun_nonterminalDensity
      (hS.ordConnected_times none) (ofConjugateHeatFlowSupport μ).conjugate ht
    have hsm := hcd.sliceSmooth t (Ioo_subset_Icc_self hab)
    have hpos (x : K.lim.Carrier) : 0 < v (t,x) := K.lim.pullFun_nonterminalDensity_pos _
      (hS.ordConnected_times none) ht
    exact (perelmanDifferentialBracket_contMDiff (K.lim.metric t) (0-t)
      (contMDiff_perelmanPotential hsm hpos (sub_pos.mpr ht₀) _)).continuous
  have hN := (E.tendsto_canonicalEntropy B (pow_pos hr 2)).comp hρ.tendsto_atTop
  have hx (x : K.lim.Carrier) :
      Tendsto (fun n => pullFun (K.chart n) (K.toCarrier n) (u n) (t,x)) atTop
        (𝓝 |w x - E.entropy|) := by
    have hb := K.tendsto_distinguishedBracket hS ht (sub_pos.mpr ht₀) x
    apply ((hb.sub hN).abs).congr'
    filter_upwards [K.eventually_embedding] with n hn
    have hi := interior_mono hn.1 ht
    have hm := interior_subset hi
    have hbr := B.scalarBracketError_eq_distinguishedBracket (ρ n) r (K.chart n)
      ⟨t,hm⟩ ht₀ hi (K.toCarrier n x)
    simp only [SmoothConvergence.pullFun,dite_eq_left hm,Function.comp_apply,u]
    convert! hbr.symm using 1
    simp only [EntropyFlatTangent.canonicalEntropy, zero_sub]
    rfl
  have hz := K.eq_zero_of_weighted_error_tendsto_zero hS ht u (fun y => |w y - E.entropy|)
    (hc.sub continuous_const).abs (fun _ => abs_nonneg _) (fun n h =>
      B.measurable_scalarBracketError (ρ n) r ⟨t,h⟩ ht₀) hx (fun n => err (ρ n))
      (herr.comp hρ.tendsto_atTop) (Eventually.of_forall fun n h => (htrue (ρ n) h).le) p
  exact sub_eq_zero.mp (abs_eq_zero.mp hz)

end BryantBlueprint
