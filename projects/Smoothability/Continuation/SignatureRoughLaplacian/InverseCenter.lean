import Continuation.SignatureRoughLaplacian.InverseModel
/-! Original coordinate and metric-trace producers, retained on native bundles. -/
noncomputable section
open Bundle Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry.Tensor.Coordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

theorem inverseMetricFlatModelInChart_metricInverseInBasis_center
    (g : SmoothRiemannianMetric I M) (x₀ : M) :
    MetricInverseInBasis (I := I) g x₀ (coordinateFrameAtToBasis (I := I) x₀)
      (fun k l : CoordinateIdx (𝕜 := Real) E =>
        inverseMetricFlatModelInChartComponent (I := I) g x₀ k l
          (extChartAt I x₀ x₀)) := by
  classical
  let A : E ≃L[Real] (E →L[Real] Real) := metricFlatContinuousEquiv (I := I) g x₀
  let ε : CoordinateIdx (𝕜 := Real) E -> E →L[Real] Real :=
    fun a => LinearMap.toContinuousLinearMap ((Module.finBasis Real E).coord a)
  let gInv : CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E -> Real :=
    fun k l => inverseMetricFlatModelInChartComponent (I := I) g x₀ k l
      (extChartAt I x₀ x₀)
  have hInv :
      ContinuousLinearMap.inverse
          (metricFlatModelInChart (I := I) g x₀ (extChartAt I x₀ x₀)) =
        A.symm := by
    rw [metricFlatModelInChart_center_eq (I := I) g x₀]
    exact ContinuousLinearMap.inverse_equiv A
  have hbasis (i : CoordinateIdx (𝕜 := Real) E) :
      coordinateFrameAtToBasis (I := I) x₀ i =
        (trivializationAt E (TangentSpace I) x₀).symmL Real x₀
          ((Module.finBasis Real E) i) :=
    coordBasis_model (I := I) x₀ (coordinateFrameAt_mem (I := I) x₀) i
  have hginv (k l : CoordinateIdx (𝕜 := Real) E) :
      gInv k l = (Module.finBasis Real E).coord k (A.symm (ε l)) := by
    dsimp [gInv, inverseMetricFlatModelInChartComponent]
    simpa [extChartAt] using
      congrArg (fun L : (E →L[Real] Real) →L[Real] E =>
        (Module.finBasis Real E).coord k (L (ε l))) hInv
  have hsym (k l : CoordinateIdx (𝕜 := Real) E) : gInv k l = gInv l k := by
    simp only [hginv]
    calc
      (Module.finBasis Real E).coord k (A.symm (ε l))
          = (ε k) (A.symm (ε l)) := rfl
      _ = (A (A.symm (ε k))) (A.symm (ε l)) := by
            rw [A.apply_symm_apply]
      _ = g.inner x₀
            ((trivializationAt E (TangentSpace I) x₀).symmL Real x₀ (A.symm (ε k)))
            ((trivializationAt E (TangentSpace I) x₀).symmL Real x₀ (A.symm (ε l))) := by
            rw [metricFlatContinuousEquiv_apply]
      _ = g.inner x₀
            ((trivializationAt E (TangentSpace I) x₀).symmL Real x₀ (A.symm (ε l)))
            ((trivializationAt E (TangentSpace I) x₀).symmL Real x₀ (A.symm (ε k))) := by
            exact g.symm x₀
              ((trivializationAt E (TangentSpace I) x₀).symmL Real x₀ (A.symm (ε k)))
              ((trivializationAt E (TangentSpace I) x₀).symmL Real x₀ (A.symm (ε l)))
      _ = (A (A.symm (ε l))) (A.symm (ε k)) := by
            rw [metricFlatContinuousEquiv_apply]
      _ = (ε l) (A.symm (ε k)) := by
            rw [A.apply_symm_apply]
      _ = (Module.finBasis Real E).coord l (A.symm (ε k)) := rfl
  have hA_sym (v w : E) : A v w = A w v := by
    rw [metricFlatContinuousEquiv_apply (I := I) g x₀,
      metricFlatContinuousEquiv_apply (I := I) g x₀]
    exact g.symm x₀
      ((trivializationAt E (TangentSpace I) x₀).symmL Real x₀ v)
      ((trivializationAt E (TangentSpace I) x₀).symmL Real x₀ w)
  have hsecond (i j : CoordinateIdx (𝕜 := Real) E) :
      (∑ k : CoordinateIdx (𝕜 := Real) E,
          g.inner x₀ ((coordinateFrameAtToBasis (I := I) x₀) i)
            ((coordinateFrameAtToBasis (I := I) x₀) k) * gInv k j) =
        (if i = j then 1 else 0) := by
    simp only [hbasis, hginv, ← metricFlatContinuousEquiv_apply (I := I) g x₀]
    calc
      (∑ k : CoordinateIdx (𝕜 := Real) E,
          A ((Module.finBasis Real E) i) ((Module.finBasis Real E) k) *
            (Module.finBasis Real E).coord k (A.symm (ε j)))
          = A ((Module.finBasis Real E) i)
              (∑ k : CoordinateIdx (𝕜 := Real) E,
                (Module.finBasis Real E).coord k (A.symm (ε j)) •
                  (Module.finBasis Real E) k) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            have hmap :=
              map_smul (A ((Module.finBasis Real E) i))
                ((Module.finBasis Real E).coord k (A.symm (ε j)))
                ((Module.finBasis Real E) k)
            calc
              A ((Module.finBasis Real E) i) ((Module.finBasis Real E) k) *
                  (Module.finBasis Real E).coord k (A.symm (ε j))
                  = (Module.finBasis Real E).coord k (A.symm (ε j)) *
                      A ((Module.finBasis Real E) i) ((Module.finBasis Real E) k) := by ring
              _ = (Module.finBasis Real E).coord k (A.symm (ε j)) •
                    A ((Module.finBasis Real E) i) ((Module.finBasis Real E) k) := by simp
              _ = A ((Module.finBasis Real E) i)
                    ((Module.finBasis Real E).coord k (A.symm (ε j)) •
                      (Module.finBasis Real E) k) := hmap.symm
      _ = A ((Module.finBasis Real E) i) (A.symm (ε j)) := by
            have hsum :
                (∑ k : CoordinateIdx (𝕜 := Real) E,
                  (Module.finBasis Real E).coord k (A.symm (ε j)) •
                    (Module.finBasis Real E) k) = A.symm (ε j) := by
              exact (Module.finBasis Real E).sum_repr (A.symm (ε j))
            exact congrArg (A ((Module.finBasis Real E) i)) hsum
      _ = A (A.symm (ε j)) ((Module.finBasis Real E) i) :=
            hA_sym _ _
      _ = ε j ((Module.finBasis Real E) i) := by
            rw [A.apply_symm_apply]
      _ = (if i = j then 1 else 0) := by
            by_cases hij : i = j
            · subst hij
              simp [ε]
            · have hji : j ≠ i := by exact fun h => hij h.symm
              simp [ε, hji, hij]
  intro i j
  constructor
  · calc
      (∑ k : CoordinateIdx (𝕜 := Real) E,
          gInv i k * g.inner x₀ ((coordinateFrameAtToBasis (I := I) x₀) k)
            ((coordinateFrameAtToBasis (I := I) x₀) j))
          = ∑ k : CoordinateIdx (𝕜 := Real) E,
              g.inner x₀ ((coordinateFrameAtToBasis (I := I) x₀) j)
                ((coordinateFrameAtToBasis (I := I) x₀) k) * gInv k i := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hsym i k, g.symm x₀ ((coordinateFrameAtToBasis (I := I) x₀) k)
              ((coordinateFrameAtToBasis (I := I) x₀) j)]
            ring
      _ = (if j = i then 1 else 0) := hsecond j i
      _ = (if i = j then 1 else 0) := by
            by_cases hij : i = j
            · subst hij
              simp
            · have hji : j ≠ i := fun h => hij h.symm
              simp [hij, hji]
  · exact hsecond i j


end DifferentialGeometry.Tensor.Coordinates
