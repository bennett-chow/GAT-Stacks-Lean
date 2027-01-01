import Continuation.SignatureChartConnection.Christoffel

/-! Original chart contraction and along-curve derivative producers. -/
noncomputable section
open Bundle Manifold Set Filter Function
open scoped Manifold Topology ContDiff BigOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
namespace DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Operator
def chartCoord (i : Fin (Module.finrank ℝ E)) (v : E) : ℝ :=
  (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr v i

@[simp] lemma chartCoord_def (i : Fin (Module.finrank ℝ E)) (v : E) :
    chartCoord (E := E) i v = (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr v
      i := rfl

lemma chartCoord_smul (i : Fin (Module.finrank ℝ E)) (a : ℝ) (v : E) :
    chartCoord (E := E) i (a • v) = a * chartCoord (E := E) i v := by
  simp [chartCoord, map_smul]

lemma chartCoord_zero (i : Fin (Module.finrank ℝ E)) :
    chartCoord (E := E) i (0 : E) = 0 := by
  simp [chartCoord]

def chartChristoffelContraction (g : SmoothRiemannianMetric I M) (α : M)
    (v w : E) (y : E) : E :=
  ∑ k : Fin (Module.finrank ℝ E),
    (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        chartChristoffel (I := I) g α i j k y *
          chartCoord (E := E) i v * chartCoord (E := E) j w) •
      DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k

@[simp] lemma chartChristoffelContraction_def
    (g : SmoothRiemannianMetric I M) (α : M) (v w : E) (y : E) :
    chartChristoffelContraction (I := I) g α v w y =
      ∑ k : Fin (Module.finrank ℝ E),
        (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
            chartChristoffel (I := I) g α i j k y *
              chartCoord (E := E) i v * chartCoord (E := E) j w) •
          DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k := rfl

lemma chartChristoffelContraction_symm
    (g : SmoothRiemannianMetric I M) (α : M) (v w : E) (y : E) :
    chartChristoffelContraction (I := I) g α v w y =
      chartChristoffelContraction (I := I) g α w v y := by
  classical
  unfold chartChristoffelContraction
  refine Finset.sum_congr rfl ?_
  intro k _
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [chartChristoffel_symm (I := I) g α j i k y]
  ring

lemma chartChristoffelContraction_zero_left
    (g : SmoothRiemannianMetric I M) (α : M) (w : E) (y : E) :
    chartChristoffelContraction (I := I) g α (0 : E) w y = 0 := by
  classical
  unfold chartChristoffelContraction
  refine Finset.sum_eq_zero ?_
  intro k _
  have : (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        chartChristoffel (I := I) g α i j k y *
          chartCoord (E := E) i (0 : E) * chartCoord (E := E) j w) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro i _
    refine Finset.sum_eq_zero ?_
    intro j _
    simp
  rw [this, zero_smul]

end DifferentialGeometry.Geometry.Riemannian.Geodesic
namespace DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.Geodesic
def chartCurve (α : M) (γ : ℝ → M) : ℝ → E :=
  fun t => extChartAt I α (γ t)

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
@[simp] lemma chartCurve_def (α : M) (γ : ℝ → M) (t : ℝ) :
    chartCurve (I := I) α γ t = extChartAt I α (γ t) := rfl

def chartCovDerivAlong (g : SmoothRiemannianMetric I M) (α : M) (γ : ℝ → M)
    (X : ℝ → E) (t : ℝ) : E :=
  deriv X t +
    chartChristoffelContraction (I := I) g α
      (deriv (chartCurve (I := I) α γ) t) (X t)
      (chartCurve (I := I) α γ t)

@[simp] lemma chartCovDerivAlong_def
    (g : SmoothRiemannianMetric I M) (α : M) (γ : ℝ → M)
    (X : ℝ → E) (t : ℝ) :
    chartCovDerivAlong (I := I) g α γ X t =
      deriv X t +
        chartChristoffelContraction (I := I) g α
          (deriv (chartCurve (I := I) α γ) t) (X t)
          (chartCurve (I := I) α γ t) := rfl

end DifferentialGeometry.Geometry.Riemannian.AlongCurve
