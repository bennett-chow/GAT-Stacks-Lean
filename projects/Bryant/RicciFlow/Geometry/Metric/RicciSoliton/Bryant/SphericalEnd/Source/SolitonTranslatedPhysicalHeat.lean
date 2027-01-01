/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SupportedSolitonDefect
import RicciFlow.Bamler.Transport.KernelLocation
import RicciFlow.Bamler.Transport.CenterBallMass
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution
import RicciFlow.Geometry.Flow.RicciFlow.ChartComparisonTime
import RicciFlow.Bamler.Regularity.CurvatureRadius

/-! # Physical transition-row visibility from a finite-order Ricci bound

We use Bamler I, Proposition 9.5, in its worldline first-moment form. -/
noncomputable section
open Set Filter MeasureTheory Topology Manifold Bamler DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Transport
open Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Topology ENNReal Manifold ContDiff
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {R : PhysicalTangentSequence S Q} (B : PhysicalSourceSlabs R)

/-- The physical transition row puts at least half of its mass in the reference
worldline's earlier ball for a sufficiently short positive time gap. The local
Ricci bound is only imposed on the observed radius-sqrt(gap) terminal ball. -/
theorem half_original_row_of_ricci_bound (j : ℕ) (s t : physicalWindow j) (hst : s < t)
    (O : S.Space) {r : ℝ} (hr : 0 < r)
    (hsmall : 2 * localKernelLocationConstant 4 1 1 * Real.sqrt ((t : ℝ) - s) ≤ r)
    (hRic : ∀ q ∈ Icc (s : ℝ) (t : ℝ), ∀ y : S.Space,
      riemannianEDistOf ((B.originalSolution j).base.metric t) O y <
        ENNReal.ofReal (Real.sqrt ((t : ℝ) - s)) →
      Real.sqrt (normSq0S ((B.originalSolution j).base.metric q) y 2
        ((B.originalSolution j).ricciAt q y)) ≤ 1 / ((t : ℝ) - s)) :
    1 / 2 ≤ (conjugateKernelMeasure (B.originalSolution j).base.metric (B.normalizedKernel j)
      t O s).real (riemannianBallOf ((B.originalSolution j).base.metric s) O r) := by
  let : PathConnectedSpace S.Space := S.pathConnectedSpace (R.time 0) (R.pole 0)
  let : NeZero (Module.finrank ℝ (Euc 4)) := ⟨by simp [Euc]⟩
  let G := (B.originalSolution j).base.metric
  have hst' : (s : ℝ) < t := hst
  let a := Real.sqrt ((t : ℝ) - s)
  have ha : 0 < a := Real.sqrt_pos.mpr (sub_pos.mpr hst')
  have ha₂ : a ^ 2 = (t : ℝ) - s := Real.sq_sqrt (sub_nonneg.mpr hst'.le)
  have hstart : (t : ℝ) - a ^ 2 = s := by rw [ha₂]; ring
  have hwin : Icc (s : ℝ) (t : ℝ) ⊆ physicalWindow j := ordConnected_Ioc.out s.2 t.2
  have hreg : Ioo (s : ℝ) (t : ℝ) ⊆ (originalInterval j).regular :=
    (isOpen_Ioo.subset_interior_iff.mpr (Ioo_subset_Icc_self.trans hwin)).trans
      (interior_subset_regular j)
  have hsol : IsSolutionOn (B.originalSolution j) :=
    (B.ricci j).isSolutionOn_of_ordConnected ordConnected_Ioc hst' hwin
  let K := B.normalizedKernel j
  have hK : IsEvolvingHeatKernel G s t K := B.rescaled j s t hst' hwin
  have h := kernel_worldline_moment_le_on_subinterval (B.originalSolution j) hsol
    (t₀ := (t : ℝ)) ha (α := 1) one_pos (K := 1) zero_le_one hwin hreg
    (metricFamilyLocallySmoothOn_of_locallySmoothOn (B.ricci j).metric_local_extension hwin)
    (le_of_eq hstart.symm) le_rfl O
    (fun q hq y hy => by
      rw [hstart] at hq
      simpa only [ha₂] using hRic q hq y (by simpa only [one_mul] using hy)) K hK
  rw [riemannianWassersteinOne_comm, riemannianWassersteinOne_dirac_toReal_eq_integral] at h
  let ν := conjugateKernelProbability G K hK le_rfl hst'.le le_rfl O
  have hb : (∫ y, (riemannianEDistOf (G s) O y).toReal ∂ν) ≤
      localKernelLocationConstant 4 1 1 * a := by
    simpa only [ν, G, conjugateKernelProbability, ProbabilityMeasure.coe_mk, hstart,
      finrank_euclideanSpace_fin] using h
  let : PseudoMetricSpace S.Space := (G s).toPseudoMetricSpace
  have hball : riemannianBallOf (G s) O r = Metric.ball O r := by
    ext y
    change edist O y < ENNReal.ofReal r ↔ dist y O < r
    rw [edist_lt_ofReal, dist_comm]
  change 1 / 2 ≤ ν.toMeasure.real (riemannianBallOf (G s) O r)
  rw [hball]
  have hmark := one_sub_firstMoment_div_le_real_measure_ball ν O hr
  apply le_trans ?_ hmark
  have hi : (∫ y, dist O y ∂ν) ≤ r / 2 := by
    change (∫ y, (riemannianEDistOf (G s) O y).toReal ∂ν) ≤ r / 2
    change 2 * localKernelLocationConstant 4 1 1 * a ≤ r at hsmall
    linarith
  have hrat : (∫ y, dist O y ∂ν) / r ≤ 1 / 2 := (div_le_iff₀ hr).mpr (by linarith)
  linarith

/-- The same half-ball bound holds in the actual supported source used by the
weak correspondence. The support carries its induced metric. -/
theorem half_supported_row_of_ricci_bound (j : ℕ) (s t : physicalWindow j) (hst : s < t)
    (z : (B.supportedPair j).flow.Slice s) (x : (B.supportedPair j).flow.Slice t)
    (hx : x.val = z.val) {r : ℝ} (hr : 0 < r)
    (hsmall : 2 * localKernelLocationConstant 4 1 1 * Real.sqrt ((t : ℝ) - s) ≤ r)
    (hRic : ∀ q ∈ Icc (s : ℝ) (t : ℝ), ∀ y : S.Space,
      riemannianEDistOf ((B.originalSolution j).base.metric t) x.val y <
        ENNReal.ofReal (Real.sqrt ((t : ℝ) - s)) →
      Real.sqrt (normSq0S ((B.originalSolution j).base.metric q) y 2
        ((B.originalSolution j).ricciAt q y)) ≤ 1 / ((t : ℝ) - s)) :
    1 / 2 ≤ ((B.supportedPair j).flow.kernel s t hst.le x).real (Metric.ball z r) := by
  let V := Metric.ball (α := (B.flow j).Slice s) z.val r
  have hV : V = riemannianBallOf ((B.originalSolution j).base.metric s) x.val r := by
    ext y
    change dist y z.val < r ↔
      riemannianEDistOf (M := S.Space) ((B.originalSolution j).base.metric s) x.val y <
        ENNReal.ofReal r
    rw [dist_comm, ← edist_lt_ofReal]
    change riemannianEDistOf (M := S.Space) ((B.originalSolution j).base.metric s) z.val y < _ ↔ _
    rw [hx]
  have hm := ofConjugateHeatFlowSupport_map_kernel (B.measures j) s t hst.le x
  have hmap := Measure.map_apply (μ := (B.supportedPair j).flow.kernel s t hst.le x)
    ((B.measures j).restrictSupport_measurableEmbedding s).measurable
    (show MeasurableSet V from Metric.isOpen_ball.measurableSet)
  have he := hmap.symm.trans (congrArg (fun ν => (ν : Measure ((B.flow j).Slice s)) V) hm)
  have he' := congrArg (fun ν : Measure S.Space => ν V) (B.flow_kernel j hst.le x.val)
  have he'' : ((B.supportedPair j).flow.kernel s t hst.le x) (Metric.ball z r) =
      (conjugateKernelMeasure (B.originalSolution j).base.metric (B.normalizedKernel j)
        t x.val s) V := he.trans he'
  rw [hV] at he''
  have h := B.half_original_row_of_ricci_bound j s t hst x.val hr hsmall hRic
  exact h.trans_eq (congrArg ENNReal.toReal he''.symm)

/-- A positive original curvature radius gives the needed transition-ball mass
with one dimensional constant. This uses the actual radius of the later pole. -/
theorem half_supported_row_of_original_radius (j : ℕ) (s t : physicalWindow j) (hst : s < t)
    (z : (B.supportedPair j).flow.Slice s) (x : (B.supportedPair j).flow.Slice t)
    (hx : x.val = z.val) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hsmall : 2 * localKernelLocationConstant 4 1 1 * Real.sqrt ((t : ℝ) - s) ≤ r)
    (hgap : 16 * ((t : ℝ) - s) ≤ ρ ^ 2)
    (hrad : ENNReal.ofReal ρ < curvatureRadius (B.originalSolution j) x.val t) :
    1 / 2 ≤ ((B.supportedPair j).flow.kernel s t hst.le x).real (Metric.ball z r) := by
  have hpos : 0 < (t : ℝ) - s := sub_pos.mpr (show (s : ℝ) < t from hst)
  have hgap' : (t : ℝ) - s ≤ ρ ^ 2 := by linarith
  have hrad' := isCurvatureRadius_of_lt (B.originalSolution j) hρ hrad
  apply B.half_supported_row_of_ricci_bound j s t hst z x hx hr hsmall
  intro q hq y hy
  have ht : |q - (t : ℝ)| ≤ ρ ^ 2 := by rw [abs_of_nonpos (sub_nonpos.mpr hq.2)]; linarith [hq.1]
  have hdist := hy.trans_le (ENNReal.ofReal_le_ofReal ((Real.sqrt_le_iff).mpr ⟨hρ.le,hgap'⟩))
  have hR : DifferentialGeometry.CheegerGromovCompactness.curvDerivNorm 0
      ((B.originalSolution j).base.metric q) y ≤ ρ⁻¹^2 :=
    hrad'.2 q ((ordConnected_Ioc.out s.2 t.2) hq) ht y hdist
  have hRi := RicciFlow.Geometry.ChartCutoff.sqrt_normSq0S_ricciAt_le_curvDerivNorm
    (B.originalSolution j).base.metric (originalInterval j) q y
  rw [finrank_euclideanSpace_fin] at hRi
  apply hRi.trans
  calc
    _ ≤ (4 : ℝ)^2 * ρ⁻¹^2 := mul_le_mul_of_nonneg_left hR (by norm_num)
    _ ≤ 1 / ((t : ℝ) - s) := by
      rw [inv_pow, ← div_eq_mul_inv]
      exact (div_le_div_iff₀ (sq_pos_of_pos hρ) hpos).mpr (by nlinarith)

end BryantBlueprint.PhysicalSourceSlabs
