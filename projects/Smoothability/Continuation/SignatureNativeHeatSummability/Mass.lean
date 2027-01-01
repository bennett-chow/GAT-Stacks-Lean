import Continuation.SignatureNativeHeatSummability.Bessel
import Continuation.SignatureNativeHeatSummability.FrameCover
import Continuation.SignatureAlternatingL2.TwoFormNorm
import Continuation.SignatureResidualIntegral.MetricIntegral

/-! Summability of the native two-form heat weights from continuous scalar heat observations. -/
noncomputable section
open Bundle Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff BigOperators InnerProductSpace
namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) := tangentSpaceNormedSpace x

private local instance (x : M) : FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite

/-- Smooth forms representing a weighted orthonormal family have square-summable weights
when each of their scalar observations is evaluation of one bounded map on the family. -/
theorem summable_sq_weights_of_smooth_twoForm_observations (g : SmoothRiemannianMetric I M)
    {mode : Type*} (b : mode → (tensorL2AlternatingProjection g 2).range) (hb : Orthonormal ℝ b)
    (w : mode → ℝ) (β : mode → DifferentialForm I M 2)
    (hβ : ∀ i, smoothFormToAlternatingL2 g 2 (β i) = w i • b i)
    (hEval : ∀ B : Tensor0SField ∞ 2 (I := I) (M := M),
      ∃ T : (tensorL2AlternatingProjection g 2).range →L[ℝ] C(M, ℝ), ∀ i x,
        T (b i) x = inner0S g x 2 (β i x).toContinuousMultilinearMap (B x)) :
    Summable (fun i => w i ^ 2) := by
  classical
  let μ := riemannianVolumeMeasure I M g
  let _ : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  obtain ⟨s, C, hC⟩ := exists_finite_metric_tensor_frame_bound g 2
  choose T hT using fun j => hEval (C j)
  have hweight (i : mode) : w i ^ 2 ≤ ∫ x, ∑ j, ‖T j (b i) x‖ ^ 2 ∂μ := by
    have hmass : w i ^ 2 = ‖smoothFormToAlternatingL2 g 2 (β i)‖ ^ 2 := by
      rw [hβ, norm_smul, hb.norm_eq_one, mul_one, Real.norm_eq_abs, sq_abs]
    calc
      _ = ∫ x, (twoFormMetricData g x).inner (β i x) (β i x) ∂μ :=
        hmass.trans (norm_sq_smoothFormToAlternatingL2 g (β i))
      _ ≤ _ := by
        apply integral_mono (integrable_twoFormMetric_self g (β i).contMDiff.continuous)
          (integrable_finsetSum _ fun j _ => ((T j (b i)).continuous.norm.pow 2)
            |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        intro x
        change inner0S g x 2 (β i x).toContinuousMultilinearMap
          (β i x).toContinuousMultilinearMap ≤ _
        refine (hC x (β i x).toContinuousMultilinearMap).trans_eq ?_
        apply Finset.sum_congr rfl
        intro j _
        let q := inner0S g x 2 (β i x).toContinuousMultilinearMap (C j x)
        have he : T j (b i) x = q := hT j i x
        exact (show q ^ 2 = ‖q‖ ^ 2 by rw [Real.norm_eq_abs, sq_abs]).trans
          (congrArg (fun z : ℝ => ‖z‖ ^ 2) he.symm)
  exact (summable_sq_of_finite_scalar_evaluations μ b hb T w hweight).1

end IndexTheory.Analysis
