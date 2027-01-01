import RicciFlow.CheegerNaber2015.CodimensionTwo.GeometricDirichlet.ChartFlux
import DifferentialGeometry.Analysis.Elliptic.Coefficients.Extension

/-! Confine a local coordinate solution to the actual smooth chart of the original metric. -/
noncomputable section
open Manifold Set Metric Filter MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal
namespace DifferentialGeometry
open Analysis Analysis.Laplacian.MetricExtension Analysis.Laplacian.ChartLocalLaplacian
  Analysis.Laplacian.TensorRegularity Integral.Measure Integral.L2 Geometry.Operator
  Geometry.Connection Analysis.Sobolev.NirenbergEuclidean
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
local notation:max "Std" e:arg => EuclideanSpace ℝ (Fin (Module.finrank ℝ e))

/-- On a compact middle parameter disk, a smooth conductivity solution gives a globally smooth
function on the original manifold, with the same values and the intrinsic harmonic equation. -/
theorem exists_harmonic_chart_extension_of_conductivity (g : SmoothRiemannianMetric I M) (a : M)
    {r R : ℝ} (hrR : r < R) (hU : ball (0 : Std E) R ⊆ chartTargetEuclid (I := I) a)
    {B : Std E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ}
    (hB : ∀ x ∈ ball (0 : Std E) R, B x = Matrix.of (fun i j => weightedInvGramOnEuclid g a i j x))
    (v : Std E → ℝ) (hv : ContDiffOn ℝ ∞ v (ball 0 R))
    (hh : ∀ x ∈ ball (0 : Std E) R, (∑ i, fderiv ℝ
      (fun z => DeGiorgi.matMulE (B z) (DeGiorgi.smoothGradField v z) i) x
        (EuclideanSpace.single i 1)) = 0) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ ∀ x ∈ closedBall (0 : Std E) r,
      let y := (extChartAt I a).symm ((toEuclidean (E := E)).symm x)
      f y = v x ∧ laplacian (LeviCivita g) g f y = 0 := by
  obtain ⟨χ,hχ,hc,hone,hs,_⟩ := exists_bump_compact (isCompact_closedBall (0 : Std E) r)
    isOpen_ball (closedBall_subset_ball hrR)
  let w (x : Std E) := χ x • v x
  have hw : ContDiff ℝ ∞ w := contDiff_cutoff_smul isOpen_ball hχ hs hv
  have hc' : HasCompactSupport w := hc.smul_right (f' := v)
  have hs' : tsupport w ⊆ chartTargetEuclid (I := I) a :=
    (tsupport_smul_subset_left χ v).trans (hs.trans hU)
  have hsm := chartTestPullback_contMDiff (I := I) a hw hc' hs'
  refine ⟨_, hsm, fun x hx => ?_⟩
  have hxR := closedBall_subset_ball hrR hx
  have hxt := hU hxR
  have ht := toEuclidean_symm_mem_target (I := I) hxt
  have hxs : (extChartAt I a).symm ((toEuclidean (E := E)).symm x) ∈ (chartAt H a).source := by
    rw [← extChartAt_source_eq_chartAt_source (I := I)]
    exact (extChartAt I a).map_target ht
  have H₁ : χ =ᶠ[𝓝 x] 1 := (mem_nhdsSet_iff_forall.mp hone) x hx
  have H : w =ᶠ[𝓝 x] v := H₁.mono (fun z hz => by simp [w, hz])
  refine ⟨?_, laplacian_chartTestPullback_eq_zero_of_conductivity g a w hw hc' hs' x hxt ?_⟩
  · rw [chartTestPullback_apply_of_mem (I := I) a w hxs, (extChartAt I a).right_inv ht,
      (toEuclidean (E := E)).apply_symm_apply, H.self_of_nhds]
  have he (i : Fin (Module.finrank ℝ E)) :
      (fun z => DeGiorgi.matMulE (Matrix.of (fun i j => weightedInvGramOnEuclid g a i j z))
        (DeGiorgi.smoothGradField w z) i) =ᶠ[𝓝 x]
      fun z => DeGiorgi.matMulE (B z) (DeGiorgi.smoothGradField v z) i := by
    filter_upwards [isOpen_ball.eventually_mem hxR, H.eventuallyEq_nhds] with z hz hzw
    have hgrad : DeGiorgi.smoothGradField w z = DeGiorgi.smoothGradField v z := by
      ext j
      change fderiv ℝ w z _ = fderiv ℝ v z _
      rw [hzw.fderiv_eq]
    rw [hB z hz, hgrad]
  calc
    _ = ∑ i, fderiv ℝ (fun z => DeGiorgi.matMulE (B z) (DeGiorgi.smoothGradField v z) i) x
        (EuclideanSpace.single i 1) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [(he i).fderiv_eq]
    _ = 0 := hh x hxR

end DifferentialGeometry
