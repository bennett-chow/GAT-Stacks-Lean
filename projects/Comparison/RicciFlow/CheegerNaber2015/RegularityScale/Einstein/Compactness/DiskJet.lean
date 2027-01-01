/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.Einstein.Compactness.JetNorm
import RicciFlow.CheegerNaber2015.RegularityScale.Einstein.Compactness.Hessian
import RicciFlow.CheegerNaber2015.CodimensionTwo.SmoothCoefficients.Metric

/-! # Curvature jets for source metrics and their smooth coefficient limits on coordinate disks -/

noncomputable section
open Set Filter Manifold Metric
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry.HarmonicRadius
open Analysis Geometry.Curvature Geometry.Operator Tensor.Coordinates

variable {n : ℕ} {r : ℝ}
local notation "E" => Coordinates n
local notation "Idx" => ModelIndex n
local notation "U" => ball (0 : E) r

def diskMetricJet (g : SmoothRiemannianMetric (𝓡 n) (coordinateBall n r))
    (z : coordinateBall n r) : MatJet E (Module.finrank ℝ E) :=
  jet2 (chartGramPi g z) (z : E)

/-- Native matrix entries and their derivatives in the fixed Cartesian basis recover every
quantity needed by the complete contraction of the Riemann tensor. -/
structure RepresentsDiskMetricJet (g : SmoothRiemannianMetric (𝓡 n) (coordinateBall n r))
    (z : coordinateBall n r) (Q A : MatrixField n) : Prop where
  covariant : ∀ i j, EqOn (chartGramOnE g z i j) (Q i j) U
  inverse : ∀ i j, chartInvGramOnE g z i j (z : E) = A i j z

theorem RepresentsDiskMetricJet.entries {g : SmoothRiemannianMetric (𝓡 n) (coordinateBall n r)}
    {z : coordinateBall n r} {Q A : MatrixField n} (H : RepresentsDiskMetricJet g z Q A) :
    (∀ i j, (diskMetricJet g z).1 i j = Q i j z) ∧
    (∀ i j, (Matrix.of (diskMetricJet g z).1)⁻¹ i j = A i j z) ∧
    (∀ a i j, (diskMetricJet g z).2.1 (modelBasis n a) i j =
      fderiv ℝ (Q i j) (z : E) (modelBasis n a)) ∧
    (∀ a b i j, (diskMetricJet g z).2.2 (modelBasis n a) (modelBasis n b) i j =
      fderiv ℝ (fderiv ℝ (Q i j)) (z : E) (modelBasis n a) (modelBasis n b)) := by
  have hs (x : E) (hx : x ∈ U) : ContDiffAt ℝ ∞ (chartGramPi g z) x := by
    apply contDiffAt_pi.mpr
    intro i
    apply contDiffAt_pi.mpr
    intro j
    apply (chartGramOnE_contDiffOn g z i j).contDiffAt
    rw [extChartAt_opens_target]
    exact isOpen_ball.mem_nhds hx
  have hG := (hs z z.property).differentiableAt (by simp)
  have h1 := Filter.eventually_of_mem (isOpen_ball.mem_nhds z.property)
    fun w hw => (hs w hw).differentiableAt (by simp)
  have h2 := ((hs z z.property).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  refine ⟨fun i j => H.covariant i j z.property,
    fun i j => (jet2_chartGram_invGram g z (z : E) i j).trans (H.inverse i j), ?_, ?_⟩
  · intro a i j
    exact (jet2_chartGram_d1 g z hG a i j).trans (partialDeriv_eqOn (H.covariant i j) a z.property)
  · intro a b i j
    rw [diskMetricJet, jet2_chartGram_d2 g z h1 h2 a b i j,
      partialDeriv_eqOn (partialDeriv_eqOn (H.covariant i j) b) a z.property]
    apply jetDir_jetDir_eq_hessian
    have hGQ : ContDiffAt ℝ ∞ (chartGramOnE g z i j) (z : E) :=
      (contDiffAt_pi.mp ((contDiffAt_pi.mp (hs z z.property)) i)) j
    apply (hGQ.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
      (isOpen_ball.mem_nhds z.property) (H.covariant i j)).symm).of_le
    simp

theorem IsChart.representsDiskMetricJet {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold (𝓡 n) ∞ M] [T2Space M] {g : SmoothRiemannianMetric (𝓡 n) M}
    {p : M} {φ : OpenPartialHomeomorph E M} (h : IsChart g p r φ) (z : coordinateBall n r) :
    RepresentsDiskMetricJet h.coordinateMetric z h.covariant
      (fun i j => parameterScalar (h.inverseEntry i j)) := by
  constructor
  · intro i j
    rw [h.chartGramOnE_eq_scalarOnE_metricEntry]
    exact scalarOnE_eq_parameterScalar z (h.metricEntry i j)
  · intro i j
    change chartInvGramMatrix h.coordinateMetric z ((extChartAt (𝓡 n) z).symm (z : E)) i j = _
    rw [extChartAt_opens_symm_apply (coordinateBall n r) z z, parameterScalar_apply]
    exact h.chartInvGramMatrix_eq_inverseEntry z i j

theorem IsCoefficientMetric.representsDiskMetricJet {s : ℝ} {G : C(coordinateBall n r,
    MetricCoefficients n)} {hsr : s ≤ r} {g : SmoothRiemannianMetric (𝓡 n) (coordinateBall n s)}
    (H : IsCoefficientMetric G hsr g) (z : coordinateBall n s) :
    RepresentsDiskMetricJet g z (limitEntry G) (limitInverseEntry G) := by
  have hgram (w : coordinateBall n s) : chartGramMatrix g z w = limitMatrix G w := by
    ext i j
    rw [chartGramMatrix_apply, chartBasisVecFiber_coordinateBall, chartBasisVecFiber_coordinateBall]
    exact (H w _ _).trans (parameterScalar_apply (fun x => G x (modelBasis n i) (modelBasis n j))
      ⟨w, ball_subset_ball hsr w.property⟩).symm
  constructor
  · intro i j x hx
    let w : coordinateBall n s := ⟨x, hx⟩
    rw [chartGramOnE_def, show (extChartAt (𝓡 n) z).symm x = w from
      extChartAt_opens_symm_apply (coordinateBall n s) z w, hgram]
    rfl
  · intro i j
    change chartInvGramMatrix g z ((extChartAt (𝓡 n) z).symm (z : E)) i j = _
    rw [extChartAt_opens_symm_apply (coordinateBall n s) z z, chartInvGramMatrix, hgram]
    rfl

end DifferentialGeometry.HarmonicRadius
