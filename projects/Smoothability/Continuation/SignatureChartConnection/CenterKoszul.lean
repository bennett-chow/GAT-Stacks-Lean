import Continuation.SignatureChartConnection.Christoffel
import Continuation.DeterminantCurvature.Curvature.ChartLieBracket
import Continuation.SpinCCompatibility.Donor.LeviCivitaProducer

/-! The original metric connection in the original chart frame at its center. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem chartBasisVec_mdiff_self (x : M) (i : Fin (Module.finrank ℝ E)) :
    MDiffAt (T% (chartBasisVecFiber (I := I) x i)) x :=
  ((chartBasisVec_contMDiffOn (I := I) x i).contMDiffAt
    ((trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' x))).mdifferentiableAt (by simp)

private theorem chartBasisVec_bracket_at_center (x : M)
    (hx : extChartAt I x x ∈ interior ((extChartAt I x).target : Set E))
    (i j : Fin (Module.finrank ℝ E)) :
    VectorField.mlieBracket I (chartBasisVecFiber (I := I) x i)
      (chartBasisVecFiber (I := I) x j) x = 0 := by
  have hD (k : Fin (Module.finrank ℝ E)) :
      fderiv ℝ (chartESectionRepr (I := I) x (chartBasisVecFiber (I := I) x k) ∘
        (extChartAt I x).symm) (extChartAt I x x) = 0 := by
    have heq : (chartESectionRepr (I := I) x (chartBasisVecFiber (I := I) x k) ∘
        (extChartAt I x).symm) =ᶠ[𝓝 (extChartAt I x x)] fun _ => chartModelBasis E k := by
      filter_upwards [mem_of_superset (isOpen_interior.mem_nhds hx) interior_subset]
        with y hy
      have hb : (extChartAt I x).symm y ∈
          (trivializationAt E (TangentSpace I) x).baseSet :=
        by
          simpa only [extChartAt_source, trivializationAt_baseSet_eq_chartAt_source]
            using (extChartAt I x).map_target hy
      exact (trivializationAt E (TangentSpace I) x).continuousLinearMapAt_symmL
        (R := ℝ) hb (chartModelBasis E k)
    rw [heq.fderiv_eq]
    exact fderiv_const_apply (chartModelBasis E k)
  apply (tangentSpaceModelContinuousLinearEquiv (I := I) x).injective
  rw [mlieBracket_eq_chart_fderiv_diff_at_center x _ _ hx, hD, hD]
  simp only [zero_apply, sub_self, map_zero]

private theorem chartGram_derivative_at_center (g : SmoothRiemannianMetric I M) (x : M)
    (hx : extChartAt I x x ∈ interior ((extChartAt I x).target : Set E))
    (i j k : Fin (Module.finrank ℝ E)) :
    mvfderiv (I := I) (fun y => chartGramMatrix g x y j k) x
      (chartBasisVecFiber (I := I) x i x) =
        partialDeriv i (chartGramOnE (I := I) g x j k) (extChartAt I x x) := by
  have hm := ((chartGramMatrix_entry_contMDiffOn (I := I) g x j k).contMDiffAt
    ((trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' x))).mdifferentiableAt (by simp)
  rw [mfderiv_scalar_eq_chart_fderiv I x _ (mem_chart_source H x) hx hm]
  change fderiv ℝ (chartGramOnE (I := I) g x j k) (extChartAt I x x)
      ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x
        ((trivializationAt E (TangentSpace I) x).symmL ℝ x (chartModelBasis E i))) = _
  rw [Trivialization.continuousLinearMapAt_symmL _
    (FiberBundle.mem_baseSet_trivializationAt' x)]
  rfl

/-- The unchanged Koszul producer gives the metric Christoffel formula in its own chart. -/
theorem LeviCivita_chartBasisVec_inner_at_center
    (g : SmoothRiemannianMetric I M) (x : M)
    (hx : extChartAt I x x ∈ interior ((extChartAt I x).target : Set E))
    (i j k : Fin (Module.finrank ℝ E)) :
    g.inner x (LeviCivita g (chartBasisVecFiber (I := I) x j) x
        (chartBasisVecFiber (I := I) x i x)) (chartBasisVecFiber (I := I) x k x) =
      (1 / 2 : ℝ) *
        (partialDeriv i (chartGramOnE (I := I) g x k j) (extChartAt I x x) +
         partialDeriv j (chartGramOnE (I := I) g x k i) (extChartAt I x x) -
         partialDeriv k (chartGramOnE (I := I) g x i j) (extChartAt I x x)) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  rw [LeviCivita_eq_current_on_differentiable g _ x (chartBasisVec_mdiff_self x j),
    currentLeviCivita_inner_koszul g _ _ _ x (chartBasisVec_mdiff_self x i)
      (chartBasisVec_mdiff_self x j) (chartBasisVec_mdiff_self x k)]
  unfold koszulScalar directionalDerivAlong
  simp only [chartBasisVec_bracket_at_center x hx, map_zero, sub_zero, add_zero]
  change (1 / 2 : ℝ) *
    (mvfderiv I (fun y => chartGramMatrix g x y j k) x (chartBasisVecFiber x i x) +
      mvfderiv I (fun y => chartGramMatrix g x y k i) x (chartBasisVecFiber x j x) -
      mvfderiv I (fun y => chartGramMatrix g x y i j) x (chartBasisVecFiber x k x)) = _
  rw [chartGram_derivative_at_center g x hx, chartGram_derivative_at_center g x hx,
    chartGram_derivative_at_center g x hx]
  have hs : chartGramOnE (I := I) g x j k = chartGramOnE (I := I) g x k j :=
    funext (chartGramOnE_symm g x j k)
  rw [hs]

end DifferentialGeometry.Geometry.Connection
