/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityTimeBaireMetric
import DifferentialGeometry.Geometry.Operator.Gradient.Coordinates

/-! # Bounding physical gradient energy from the same retained spatial jets -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Coefficient bound for the squared physical gradient of a scalar slice
whose coordinate derivative has operator norm at most m. -/
def regularityChartGradientCost (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (α : M) (m : ℕ) (z : E) : ℝ :=
  ∑ i, ∑ j, |chartInvGramOnE (I := 𝓘(ℝ, E)) g α i j z| *
    (m * ‖chartModelBasis E j‖) * (m * ‖chartModelBasis E i‖)

/-- One compact-time metric bound works for every spatial slice with the
prescribed coordinate derivative bound. -/
theorem regularityChartGradientCost_continuousOn
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {c d : ℝ}
    (hG : MetricFamilyLocallySmoothOn G c d) (α : M) (m : ℕ) :
    ContinuousOn (fun p : ℝ × E => regularityChartGradientCost (G p.1) α m p.2)
      (Icc c d ×ˢ interior (extChartAt 𝓘(ℝ, E) α).target) := by
  classical
  unfold regularityChartGradientCost
  apply continuousOn_finsetSum
  intro i _
  apply continuousOn_finsetSum
  intro j _
  exact (((chartInvGramOnE_contDiffOn_of_contMDiffOn (I := 𝓘(ℝ, E))
    G hG.contMDiffOn α i j).continuousOn.abs).mul continuousOn_const).mul continuousOn_const

theorem normGradSqFun_le_regularityChartGradientCost
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (α x : M) (hx : x ∈ (chartAt E α).source)
    {T : Type*} {u : T → E → ℝ} {K : Set E} {m : ℕ} {t : T}
    (ht : t ∈ regularityTimeDifferenceBoundSet u K m)
    (hz : extChartAt 𝓘(ℝ, E) α x ∈ interior K) {v : M → ℝ}
    (heq : scalarOnE (I := 𝓘(ℝ, E)) α v =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) α x)] u t) :
    normGradSqFun g v x ≤ regularityChartGradientCost g α m (extChartAt 𝓘(ℝ, E) α x) := by
  let z := extChartAt 𝓘(ℝ, E) α x
  let f := scalarOnE (I := 𝓘(ℝ, E)) α v
  have hsrc : x ∈ (extChartAt 𝓘(ℝ, E) α).source := by simpa only [extChartAt_source] using hx
  have hbase : x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) α).baseSet := by
    rwa [trivializationAt_baseSet_eq_chartAt_source (I := 𝓘(ℝ, E))]
  have hg : ‖fderiv ℝ f z‖ ≤ m := by
    rw [heq.fderiv_eq (𝕜 := ℝ)]
    exact regularityTimeDifferenceBoundSet_fderiv_le ht hz
  have hp (i : Fin (Module.finrank ℝ E)) : |partialDeriv i f z| ≤ m*‖chartModelBasis E i‖ :=
    ((fderiv ℝ f z).le_opNorm _).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
  have hzt : z ∈ interior (extChartAt 𝓘(ℝ, E) α).target := by
    rw [(isOpen_extChartAt_target (I := 𝓘(ℝ, E)) α).interior_eq]
    exact (extChartAt 𝓘(ℝ, E) α).map_source hsrc
  rw [normGradSqFun_eq_chartInvGram_sum g α hbase hzt]
  apply Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul,chartInvGramOnE_def,(extChartAt 𝓘(ℝ, E) α).left_inv hsrc]
  apply mul_le_mul _ (hp i) (abs_nonneg _) (by positivity)
  exact mul_le_mul_of_nonneg_left (hp j) (abs_nonneg _)

end RicciFlow.VolumeDichotomy
