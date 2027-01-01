import Continuation.SignatureChartConnection.All
import TauCeti.Geometry.Manifold.VectorField.CoordinateFrame

/-! The original metric connection in a fixed chart, away from its center as well. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem chartBasisVec_eq_localFrame (α : M) (i : Fin (Module.finrank ℝ E)) :
    chartBasisVecFiber (I := I) α i =
      (trivializationAt E (TangentSpace I) α).localFrame (chartModelBasis E) i := by
  funext y
  let e := trivializationAt E (TangentSpace I) α
  by_cases hy : y ∈ e.baseSet
  · exact TauCeti.Manifold.symmL_basis_eq_localFrame (chartModelBasis E) hy i
  · change e.symmL ℝ y (chartModelBasis E i) = e.localFrame (chartModelBasis E) i y
    rw [e.symmL_apply_of_notMem hy, e.localFrame_apply_of_notMem _ hy]

private theorem chartBasisVec_mdiff (α x : M)
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (i : Fin (Module.finrank ℝ E)) :
    MDiffAt (T% (chartBasisVecFiber (I := I) α i)) x :=
  ((chartBasisVec_contMDiffOn (I := I) α i).contMDiffAt
    ((trivializationAt E (TangentSpace I) α).open_baseSet.mem_nhds hx)).mdifferentiableAt
      (by simp)

private theorem chartBasisVec_bracket (α x : M)
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (i j : Fin (Module.finrank ℝ E)) :
    VectorField.mlieBracket I (chartBasisVecFiber (I := I) α i)
      (chartBasisVecFiber (I := I) α j) x = 0 := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞)
    (by simp)
  rw [chartBasisVec_eq_localFrame α i, chartBasisVec_eq_localFrame α j]
  exact TauCeti.Manifold.mlieBracket_localFrame_trivializationAt (chartModelBasis E) α
    (by simpa only [extChartAt_source, trivializationAt_baseSet_eq_chartAt_source] using hx) i j

private theorem chartGram_derivative (g : SmoothRiemannianMetric I M) (α x : M)
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (hy : extChartAt I α x ∈ interior ((extChartAt I α).target : Set E))
    (i j k : Fin (Module.finrank ℝ E)) :
    mvfderiv I (fun y => chartGramMatrix g α y j k) x
      (chartBasisVecFiber (I := I) α i x) =
        partialDeriv i (chartGramOnE (I := I) g α j k) (extChartAt I α x) := by
  have hm := ((chartGramMatrix_entry_contMDiffOn (I := I) g α j k).contMDiffAt
    ((trivializationAt E (TangentSpace I) α).open_baseSet.mem_nhds hx)).mdifferentiableAt
      (by simp)
  rw [mfderiv_scalar_eq_chart_fderiv I α _
    (by simpa only [trivializationAt_baseSet_eq_chartAt_source] using hx) hy hm]
  change fderiv ℝ (chartGramOnE (I := I) g α j k) (extChartAt I α x)
      ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ x
        ((trivializationAt E (TangentSpace I) α).symmL ℝ x (chartModelBasis E i))) = _
  rw [Trivialization.continuousLinearMapAt_symmL _ hx]
  rfl

/-- The actual Koszul connection has the original metric derivative coefficients throughout
an interior chart, with its original basis and factor one half. -/
theorem LeviCivita_chartBasisVec_inner_in_chart
    (g : SmoothRiemannianMetric I M) (α x : M)
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (hy : extChartAt I α x ∈ interior ((extChartAt I α).target : Set E))
    (i j k : Fin (Module.finrank ℝ E)) :
    g.inner x (LeviCivita g (chartBasisVecFiber (I := I) α j) x
        (chartBasisVecFiber (I := I) α i x)) (chartBasisVecFiber (I := I) α k x) =
      (1 / 2 : ℝ) *
        (partialDeriv i (chartGramOnE (I := I) g α k j) (extChartAt I α x) +
         partialDeriv j (chartGramOnE (I := I) g α k i) (extChartAt I α x) -
         partialDeriv k (chartGramOnE (I := I) g α i j) (extChartAt I α x)) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  rw [LeviCivita_eq_current_on_differentiable g _ x (chartBasisVec_mdiff α x hx j),
    currentLeviCivita_inner_koszul g _ _ _ x (chartBasisVec_mdiff α x hx i)
      (chartBasisVec_mdiff α x hx j) (chartBasisVec_mdiff α x hx k)]
  unfold koszulScalar directionalDerivAlong
  simp only [chartBasisVec_bracket α x hx, map_zero, sub_zero, add_zero]
  change (1 / 2 : ℝ) *
    (mvfderiv I (fun y => chartGramMatrix g α y j k) x (chartBasisVecFiber α i x) +
      mvfderiv I (fun y => chartGramMatrix g α y k i) x (chartBasisVecFiber α j x) -
      mvfderiv I (fun y => chartGramMatrix g α y i j) x (chartBasisVecFiber α k x)) = _
  rw [chartGram_derivative g α x hx hy, chartGram_derivative g α x hx hy,
    chartGram_derivative g α x hx hy]
  have hs : chartGramOnE (I := I) g α j k = chartGramOnE (I := I) g α k j :=
    funext (chartGramOnE_symm g α j k)
  rw [hs]

end DifferentialGeometry.Geometry.Connection
