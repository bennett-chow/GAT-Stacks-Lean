import Continuation.SignatureChartConnection.All

/-! Original chart metric pairing calculus along curves. -/
noncomputable section
open Bundle Set Function Filter Manifold
open scoped Topology Manifold ContDiff BigOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
namespace DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian.Geodesic
def chartSectionCoord (X : ℝ → E) (i : Fin (Module.finrank ℝ E)) : ℝ → ℝ :=
  fun t => chartCoord (E := E) i (X t)

@[simp] lemma chartSectionCoord_def (X : ℝ → E) (i : Fin (Module.finrank ℝ E)) (t : ℝ) :
    chartSectionCoord (E := E) X i t = chartCoord (E := E) i (X t) := rfl

def chartGramAlongCurve (g : SmoothRiemannianMetric I M) (α : M) (γ : ℝ → M)
    (V W : ℝ → E) (t : ℝ) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
    chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ t) *
      chartCoord (E := E) i (V t) * chartCoord (E := E) j (W t)

@[simp] lemma chartGramAlongCurve_def
    (g : SmoothRiemannianMetric I M) (α : M) (γ : ℝ → M) (V W : ℝ → E) (t : ℝ) :
    chartGramAlongCurve (I := I) g α γ V W t =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ t) *
          chartCoord (E := E) i (V t) * chartCoord (E := E) j (W t) := rfl

lemma symmL_eq_sum_chartBasisVecFiber
    (α : M) {x : M}
    (v : E) :
    (trivializationAt E (TangentSpace I) α).symmL ℝ x v =
      ∑ i : Fin (Module.finrank ℝ E),
        chartCoord (E := E) i v • DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I
          := I) α i x := by
  classical
  have hv : v = ∑ i : Fin (Module.finrank ℝ E),
      chartCoord (E := E) i v • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i := by
    conv_lhs => rw [← (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).sum_repr v]
    rfl
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul]
  rfl

theorem inner_eq_chartGramOnE_bilinear_on_baseSet
    (g : SmoothRiemannianMetric I M) (α : M) {x : M}
    (V W : E) :
    g.inner x
        ((trivializationAt E (TangentSpace I) α).symmL ℝ x V)
        ((trivializationAt E (TangentSpace I) α).symmL ℝ x W) =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x i j *
          chartCoord (E := E) i V * chartCoord (E := E) j W := by
  classical
  rw [symmL_eq_sum_chartBasisVecFiber (I := I) α V,
      symmL_eq_sum_chartBasisVecFiber (I := I) α W]
  set vfib : Fin (Module.finrank ℝ E) → TangentSpace I x :=
    fun i => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x with hvfib
  have hL :
      g.inner x (∑ i, chartCoord (E := E) i V • vfib i)
        = ∑ i, chartCoord (E := E) i V • g.inner x (vfib i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_smul]
  rw [hL, sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [smul_apply, smul_eq_mul]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_smul, smul_eq_mul, hvfib, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply]
  ring

end DifferentialGeometry.Geometry.Riemannian.AlongCurve
