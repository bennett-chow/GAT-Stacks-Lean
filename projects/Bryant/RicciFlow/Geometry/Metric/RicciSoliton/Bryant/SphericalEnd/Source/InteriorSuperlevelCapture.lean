/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorCoreSeparation
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorFiniteCoreMass
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorCoresWithin
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorPotentialGraph
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorEmbeddedPotential
import RicciFlow.Bamler.MetricFlow.PairTimewiseSubsequenceCompact

/-! # Transfer of open potential superlevels to the original closed sources -/
noncomputable section
open Set Filter MeasureTheory Function Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Topology ENNReal NNReal Manifold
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
  (A : E.ZoomAtlas p)


/-- Strict lower bounds on a compact part of a limit chart hold on the corresponding
physical core at every sufficiently late stage of the original smooth flow. -/
theorem ZoomAtlas.eventually_physical_core_gt (i : A.chartIndex) {s a : ℝ}
    (hs : s ∈ interior (A.chart i).lim.times) (hs₀ : s < 0)
    {L : Set (A.chart i).lim.Carrier} (hL : IsCompact L)
    (hl : ∀ x ∈ L, a < A.potential i s x) :
    ∀ᶠ n in atTop, ∀ y ∈ A.physicalCore i s L n,
      a < kernelPotential (E.slabSolution (A.index n)).base.metric (E.zoomKernel (A.index n))
        s 0 (E.point (A.index n)).val y := by
  classical
  rcases L.eq_empty_or_nonempty with h | hne
  · subst L
    exact Eventually.of_forall fun n => by
      by_cases hn : s ∈ ((A.chart i).chart n).times
      · simp only [ZoomAtlas.physicalCore,dite_eq_left hn]
        rintro y ⟨_,⟨_,⟨z,hz,_⟩,_⟩,_⟩
        exact hz.elim
      · simp only [ZoomAtlas.physicalCore,dite_eq_right hn,mem_empty_iff_false,false_implies,
          implies_true]
  obtain ⟨x,hx,hmin⟩ := hL.exists_isMinOn hne
    ((A.gradientRicciSoliton i hs hs₀).choose.continuous.continuousOn)
  let δ := A.potential i s x - a
  have hδ : 0 < δ := sub_pos.mpr (hl x hx)
  have hconv := Metric.tendstoUniformlyOn_iff.mp
    (A.tendstoUniformlyOn_compact_graph i hs hL (fun _ => (0 : ℝ))) δ hδ
  filter_upwards [hconv,(A.chart i).eventually_embedding] with n hn ht
  have ht' := ht.1 (interior_subset hs)
  simp only [ZoomAtlas.physicalCore,dite_eq_left ht']
  rintro _ ⟨_,⟨_,⟨z,hz,rfl⟩,rfl⟩,rfl⟩
  have hd := (max_lt_iff.mp (hn z hz)).2
  rw [Real.dist_eq] at hd
  have hzx : A.potential i s x ≤ A.potential i s z := hmin hz
  have hb : a < A.physicalChartPotential i n (s,z) := by
    change |A.potential i s z - A.physicalChartPotential i n (s,z)| < A.potential i s x - a at hd
    linarith [(abs_lt.mp hd).2]
  simpa only [ZoomAtlas.physicalChartPotential,SmoothConvergence.pullFun,dite_eq_left ht',
    RegularChart.toSpaceTime] using hb

/-- Every threshold below the mass of a measurable region on which the limit potential
exceeds a given height is eventually exceeded by the original kernel's superlevel mass. -/
theorem ZoomAtlas.eventually_superlevel_mass {s : (ofConjugateHeatFlowSupport ν).times}
    (hs₀ : (s : ℝ) < 0) {ρ : ℕ → ℕ} (hρ : StrictMono ρ)
    (htw : ConvergesWithinOnCompacts (fun o => E.supportedPairs A.index (o.map ρ))
      (A.terminalCorrespondence.reindex (Option.map ρ)) ({0} ∪ {(s : ℝ)}))
    (V : Set ((ofConjugateHeatFlowSupport ν).flow.Slice s)) (hV : MeasurableSet V)
    (q : ℝ≥0) (hq : (q : ℝ≥0∞) < ((ofConjugateHeatFlowSupport ν).conjugate.probability s).toMeasure
      (A.interiorChartDomain s ∩ V)) {a : ℝ}
    (hv : ∀ (i : A.chartIndex) (hi : (s : ℝ) ∈ interior (A.chart i).lim.times) x,
      (A.chart i).lim.slice ⟨s, interior_subset hi⟩ x ∈ V → a < A.potential i s x) :
    ∀ᶠ n in atTop, (q : ℝ≥0∞) ≤ E.physicalKernelMeasure (A.index (ρ n)) s
      {y | a < kernelPotential (E.slabSolution (A.index (ρ n))).base.metric
        (E.zoomKernel (A.index (ρ n))) s 0 (E.point (A.index (ρ n))).val y} := by
  classical
  obtain ⟨D,hD⟩ := A.exists_compact_cores_within V hV q hq
  have hgt (k : ℕ) := hρ.tendsto_atTop.eventually
    (A.eventually_physical_core_gt (D.chartIndex k) (D.interior_time k) hs₀ (D.compact k)
      (fun x hx => hv (D.chartIndex k) (D.interior_time k) x (hD k (mem_image_of_mem _ hx))))
  filter_upwards [D.eventually_physical_capture A hs₀ hρ htw,
    (eventually_all_finset D.finite).mpr fun k _ => hgt k] with n hn hg
  obtain ⟨_,_,hm⟩ := hn
  have hmass := ENNReal.ofReal_le_ofReal hm.le
  rw [ENNReal.ofReal_coe_nnreal] at hmass
  refine hmass.trans (ENNReal.ofReal_toReal_le.trans (measure_mono ?_))
  intro y hy
  rcases mem_iUnion₂.mp hy with ⟨k,hk,hy⟩
  exact hg k hk y hy

end BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
