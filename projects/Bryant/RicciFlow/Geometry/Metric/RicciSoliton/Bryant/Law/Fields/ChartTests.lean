/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.PatchMeasure
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.EuclideanTransposition
import DifferentialGeometry.Analysis.Elliptic.DistributionalSupersolution

/-! # Compact scalar tests and their Riemannian gradients in a coordinate patch -/

noncomputable section
open Bundle Set Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Laplacian.ChartLocalLaplacian
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Laplacian.DistributionalSupersolution
open DifferentialGeometry.Tensor.Coordinates

namespace BryantBlueprint

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M]
local notation "ι" => Fin (Module.finrank ℝ (Euc 4))
local notation "V₄" => EuclideanSpace ℝ ι
local notation "iso" => toEuclidean (E := Euc 4)

variable (p : M) {ψ : V₄ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
  (hs : tsupport ψ ⊆ componentChartTarget p)

/-- The smooth extension by zero of a compactly supported Euclidean chart test. -/
def componentChartTest : C^∞⟮I₄, M; ℝ⟯ :=
  ⟨chartTestPullback (I := I₄) p ψ, chartTestPullback_contMDiff p hψ hc hs⟩

omit [SigmaCompactSpace M] in
theorem componentChartTest_apply {z : V₄} (hz : z ∈ componentChartTarget p) :
    componentChartTest p hψ hc hs (componentChartInverse p z) = ψ z := by
  obtain ⟨y, hy, rfl⟩ := hz
  have hx := (extChartAt I₄ p).map_target hy
  change chartTestPullback (I := I₄) p ψ ((extChartAt I₄ p).symm ((iso).symm (iso y))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [chartTestPullback_apply_of_mem, (extChartAt I₄ p).right_inv hy]
  simpa only [extChartAt_source_eq_chartAt_source] using hx

omit [SigmaCompactSpace M] in
theorem componentChartTest_support :
    tsupport (componentChartTest p hψ hc hs) ⊆ componentChartInverse p '' tsupport ψ := by
  have h := closure_minimal (chartTestPullback_support_subset (I := I₄) p ψ)
    (euclTestLift_isCompact p hc hs).isClosed
  apply h.trans
  rintro x ⟨y, ⟨z, hz, rfl⟩, rfl⟩
  exact ⟨z, hz, rfl⟩

omit [SigmaCompactSpace M] in
theorem componentChartTest_gradient (g : SmoothRiemannianMetric I₄ M)
    {z : V₄} (hz : z ∈ componentChartTarget p) :
    let x := componentChartInverse p z
    gradFun g (componentChartTest p hψ hc hs) x =
      ∑ i, (∑ j, invGramOnEuclid g p i j z * componentPartial j ψ z) •
        chartBasisVecFiber (I := I₄) p i x := by
  let x := componentChartInverse p z
  let s := componentChartTest p hψ hc hs
  have hy := toEuclidean_symm_mem_target (I := I₄) hz
  have hx : x ∈ (chartAt (Euc 4) p).source := by
    simpa only [x, componentChartInverse, extChartAt_source_eq_chartAt_source] using
      (extChartAt I₄ p).map_target hy
  have hb : x ∈ (trivializationAt (Euc 4) (TangentSpace I₄) p).baseSet := by
    rwa [trivializationAt_baseSet_eq_chartAt_source]
  have hi : extChartAt I₄ p x ∈ interior (extChartAt I₄ p).target := by
    rw [(isOpen_extChartAt_target (I := I₄) p).interior_eq]
    exact (extChartAt I₄ p).map_source (by rwa [extChartAt_source_eq_chartAt_source])
  have hd := (s.contMDiff x).mdifferentiableAt (by simp)
  change gradFun g s x = _
  rw [← gradChartLocal_eq_gradFun g p hd hb hi]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun a : ℝ => a • chartBasisVecFiber (I := I₄) p i x)
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (fun a : ℝ => invGramOnEuclid g p i j z * a)
  rw [← mfderiv_chartBasisVecFiber_of_mdifferentiableAt p hd hx hi j]
  have he : (fun y => s (componentChartInverse p y)) =ᶠ[𝓝 z] ψ := by
    filter_upwards [(chartTargetEuclid_isOpen (I := I₄) p).mem_nhds hz] with y hy
    exact componentChartTest_apply p hψ hc hs hy
  exact (componentChart_partial p s hz j).symm.trans
    (congrArg (fun L : V₄ →L[ℝ] ℝ => L (EuclideanSpace.single j 1)) he.fderiv_eq)

omit [SigmaCompactSpace M] in
/-- The scalar Laplacian of a test, multiplied by the Riemannian density, is
the coordinate divergence of the transposed principal flux. -/
theorem componentChartTest_laplacian (g : SmoothRiemannianMetric I₄ M)
    {z : V₄} (hz : z ∈ componentChartTarget p) :
    densityOnEuclid g p z * ΔG g (componentChartTest p hψ hc hs) (componentChartInverse p z) =
      ∑ i, componentPartial i (componentTestFlux
        (fun y i j => weightedInvGramOnEuclid g p i j y) ψ i) z := by
  refine (laplacian_chart_divergence g p hψ hc hs hz).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun L : V₄ →L[ℝ] ℝ => L (EuclideanSpace.single i 1))
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [(chartTargetEuclid_isOpen (I := I₄) p).mem_nhds hz] with y hy
  apply Finset.sum_congr rfl
  intro j _
  change densityOnEuclid g p y * invGramOnEuclid g p i j y * _ =
    densityOnEuclid g p y * invGramOnEuclid g p j i y * _
  rw [invGramOnEuclid_symm_of_mem g p i j hy]
  rfl

end BryantBlueprint
