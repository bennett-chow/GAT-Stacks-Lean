/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SectionalEvolutionNativeFrames
import RicciFlow.VolumeDichotomy.RegularSliceComparison
import DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Composition

/-! # Bilinear metric jets of the actual comparison embeddings

The matrix of scalar Gram coefficients and the metric as a bilinear form
use the same fixed coordinate basis. Reconstructing the form gives the
operator norm convergence needed for the physical changes of coordinates.
-/
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

local notation:max "GramIndex" E:arg => Fin (Module.finrank ℝ E)

set_option backward.isDefEq.respectTransparency false in
/-- In each fixed coordinate chart, all derivatives of the bilinear metric
converge on compact sets, in the operator norm on the full bilinear form. -/
theorem closedRegularSlice_bilinear_jets_of_metric_convergence
    (G : ℕ → SmoothRiemannianMetric I M) (g R : SmoothRiemannianMetric I M)
    (hG : MetricCInfConvergenceOnCompacts G g R) (p : M) :
    MapCInfConvergenceOnCompacts (extChartAt I p).target
      (fun n z => chartGramBilin (G n) p ((extChartAt I p).symm z))
      (fun z => chartGramBilin g p ((extChartAt I p).symm z)) := by
  classical
  let U := (extChartAt I p).target
  let hU : IsOpen U := isOpen_extChartAt_target p
  let coeff (g' : SmoothRiemannianMetric I M) (z : E) (i j : GramIndex E) :=
    chartGramOnE g' p i j z
  have smooth (g' : SmoothRiemannianMetric I M) : ContDiffOn ℝ ∞ (coeff g') U :=
    contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => chartGramOnE_contDiffOn g' p i j
  have matrix : MapCInfConvergenceOnCompacts U (fun n => coeff (G n)) (coeff g) := by
    apply mapCInfConvergence_pi hU
    · intro i
      exact mapCInfConvergence_pi hU (chartGram_mapCInf_of_metricConvergence G g R hG p i)
        (fun j n => chartGramOnE_contDiffOn (G n) p i j)
        (fun j => chartGramOnE_contDiffOn g p i j)
    · exact fun i n => contDiffOn_pi.mpr fun j => chartGramOnE_contDiffOn (G n) p i j
    · exact fun i => contDiffOn_pi.mpr fun j => chartGramOnE_contDiffOn g p i j
  let form (a : GramIndex E → GramIndex E → ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
    ∑ i : GramIndex E, ∑ j : GramIndex E,
      a i j • (chartCoordCLM E i).smulRight (chartCoordCLM E j)
  have apply_form (g' : SmoothRiemannianMetric I M) (z : E) :
      form (coeff g' z) = chartGramBilin g' p ((extChartAt I p).symm z) := rfl
  have smoothForm : ContDiffOn ℝ ∞ form univ := by
    apply ContDiffOn.sum
    intro i _
    apply ContDiffOn.sum
    intro j _
    let b := (chartCoordCLM E i).smulRight (chartCoordCLM E j)
    let L : ℝ →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight b
    have hL : ContDiff ℝ ∞ (fun t : ℝ => L t) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := ℝ) (F := E →L[ℝ] E →L[ℝ] ℝ) (n := ∞) L
    have coeffSmooth : ContDiff ℝ ∞ (fun a : GramIndex E → GramIndex E → ℝ => a i j) :=
      (contDiff_apply ℝ ℝ j).comp (contDiff_apply ℝ (GramIndex E → ℝ) i)
    exact (hL.comp coeffSmooth).contDiffOn
  have composed := MapCInfConvergenceOnCompacts.comp_of_finiteDimensional hU isOpen_univ
    matrix (mapCInfConvergence_const
      (form : (GramIndex E → GramIndex E → ℝ) → (E →L[ℝ] E →L[ℝ] ℝ)))
    (fun n => smooth (G n)) (smooth g) (fun _ => smoothForm) smoothForm
    (mapsTo_univ _ _) (fun n => mapsTo_univ _ _)
  exact composed.congr hU (fun n z _ => (apply_form (G n) z).symm)
    (fun z _ => (apply_form g z).symm)

omit [FiniteDimensional ℝ E] in
/-- Apply the bilinear jet conclusion to the same prescribed maps and rows
that compare every compact kernel mass in PR 6. -/
theorem RegularSliceComparison.bilinear_metric_jets
    {d : ℕ} {D : Type*} [TopologicalSpace D] [ChartedSpace (EuclideanSpace ℝ (Fin d)) D]
    [IsManifold (𝓡 d) ∞ D] [T2Space D] [SigmaCompactSpace D]
    {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    {g : SmoothRiemannianMetric (𝓡 d) D} {x : D}
    {G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N} {ν : ℕ → @Measure N (borel N)} {m : Set D → ℝ}
    (c : RegularSliceComparison g x G ν m) (p : c.domain) :
    MapCInfConvergenceOnCompacts (extChartAt (𝓡 d) p).target
      (fun n z => chartGramBilin (localPullMetric (G (c.seq n)) (c.embed n) (c.localDiffeo n))
        p ((extChartAt (𝓡 d) p).symm z))
      (fun z => chartGramBilin (g.restrictOpen c.domain) p ((extChartAt (𝓡 d) p).symm z)) := by
  let : SigmaCompactSpace c.domain := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 d) c.domain.isOpen)
  exact closedRegularSlice_bilinear_jets_of_metric_convergence _ _ _ c.metric p

end RicciFlow.VolumeDichotomy
