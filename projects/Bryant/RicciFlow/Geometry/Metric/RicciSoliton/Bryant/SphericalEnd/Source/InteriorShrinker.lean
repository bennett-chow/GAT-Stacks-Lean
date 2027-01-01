/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorZoomBracket
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ChartBracketRigidity
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundChartPotential

/-! # The actual shrinking soliton equation on infinitesimal tangent charts -/
noncomputable section
open Set Filter MeasureTheory Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Entropy RicciFlow.Bamler.Structure RicciFlow.Bamler.Entropy
open scoped Topology ENNReal NNReal Manifold ContDiff
universe u
namespace BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact nonzero
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {t : ℝ} {G : MetricFlow.{u} (Iic (0 : ℝ))} {ν : G.ConjugateHeatFlow}
  {E : InteriorTangentSequence B t (ofConjugateHeatFlowSupport ν)}
  {p : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}

/-- The actual entropy of the original marked compact flows fixes the additive constant
of the Perelman bracket on every regular chart of this infinitesimal tangent. -/
theorem ZoomAtlas.distinguishedBracket_eq (A : E.ZoomAtlas p) (i : A.chartIndex)
    {s : ℝ} (hs : s ∈ interior (A.chart i).lim.times) (hneg : s < 0)
    (y : (A.chart i).lim.Carrier) :
    (A.chart i).lim.distinguishedBracket (ofConjugateHeatFlowSupport ν) ordConnected_Iic
      s (0-s) y = E.entropy := by
  let r := Real.sqrt (-s)
  have hr : 0 < r := Real.sqrt_pos.mpr (neg_pos.mpr hneg)
  have hr₂ : r^2 = -s := Real.sq_sqrt (neg_nonneg.mpr hneg.le)
  have hmem : s ∈ Icc (splittingStart 0 1 r) (splittingEnd 0 1 r) := by
    simp [splittingStart,splittingEnd,hr₂]
  let b := fun n => selfsimilarScalarError (E.slabSolution (A.index n)).family.metric
    (E.zoomKernel (A.index n)) 0 r (E.point (A.index n)).val s
  let a := fun n => pointedNashEntropy (E.slabSolution (A.index n)).base.metric
    (E.zoomKernel (A.index n)) (0-r^2) 0 (E.point (A.index n)).val
  have ha : Tendsto a atTop (𝓝 E.entropy) := by
    simpa only [a,zero_sub,Function.comp_def] using (E.slab_nash_tendsto (pow_pos hr 2)).comp
      A.strictMono.tendsto_atTop
  apply (A.chart i).bracket_eq_of_integral_error A.setting hs (sub_pos.mpr hneg)
    (fun n => E.bracketError (A.index n) r) a ha _ _ b
    (((E.zoom_defects_tendsto hr zero_lt_one).2 s hmem).comp A.strictMono.tendsto_atTop) _ y
  · exact fun n hn z => E.bracketError_eq_chart (A.index n) r ((A.chart i).chart n)
      ⟨s,interior_subset hn⟩ hneg hn z
  · exact fun n hn => E.measurable_bracketError (A.index n) r ⟨s,hn⟩ hneg
  · exact Eventually.of_forall fun n hn => (E.integral_bracketError (A.index n) r ⟨s,hn⟩).le

/-- The normalized logarithm of the distinguished conjugate density. -/
def ZoomAtlas.potential (A : E.ZoomAtlas p) (i : A.chartIndex) (s : ℝ) :
    (A.chart i).lim.Carrier → ℝ :=
  let φ := (A.chart i).lim
  perelmanPotential φ.dim (-s) (fun z => pullFun φ id
    (nonterminalDensity ordConnected_Iic (ofConjugateHeatFlowSupport ν).conjugate) (s,z))

/-- Perelman's differential equality gives the shrinking tensor equation. -/
theorem ZoomAtlas.gradientRicciSoliton (A : E.ZoomAtlas p) (i : A.chartIndex)
    {s : ℝ} (hs : s ∈ interior (A.chart i).lim.times) (hneg : s < 0) :
    ∃ hf : ContMDiff (𝓡 (A.chart i).lim.dim) 𝓘(ℝ) ∞ (A.potential i s),
      DifferentialGeometry.Geometry.gradientRicciSoliton ((A.chart i).lim.metric s)
        ⟨A.potential i s,hf⟩ (1/(-s)) :=
  (A.chart i).lim.gradientRicciSoliton_of_distinguishedBracket (ofConjugateHeatFlowSupport ν)
    ordConnected_Iic (fun _ ht hn z => A.distinguishedBracket_eq i ht hn z) hs hneg

/-- Hamilton's identity for the same normalized potential and original Nash entropy. -/
theorem ZoomAtlas.hamilton (A : E.ZoomAtlas p) (i : A.chartIndex)
    {s : ℝ} (hs : s ∈ interior (A.chart i).lim.times) (hneg : s < 0)
    (y : (A.chart i).lim.Carrier) :
    A.potential i s y - (-s) * (metricScalarAt ((A.chart i).lim.metric s) y +
      normGradSqFun ((A.chart i).lim.metric s) (A.potential i s) y) = E.entropy := by
  obtain ⟨hf,hsol⟩ := A.gradientRicciSoliton i hs hneg
  have hb := A.distinguishedBracket_eq i hs hneg y
  simp only [RegularChart.distinguishedBracket,zero_sub] at hb
  change perelmanDifferentialBracket ((A.chart i).lim.metric s) (-s) (A.potential i s) y =
    E.entropy at hb
  unfold perelmanDifferentialBracket at hb
  rw [laplacian_levi_eq _ hf] at hb
  exact (gradientRicciSoliton_perelman_bracket (neg_pos.mpr hneg).ne' hsol y).symm.trans hb

end BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
