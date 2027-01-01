import IndexTheory.Index.MetricComplexCotangent
import Mathlib.Tactic.Linter

/-! Actual covector conversion between two independently supplied metric coframes. -/
noncomputable section
set_option maxHeartbeats 500000
open Bundle Set
open scoped Manifold ContDiff

namespace IndexTheory.Index.MixedFrameCotangent
open MetricComplexCotangent Spin4 DifferentialGeometry

private def realPartL : C4 →L[ℝ] R4 :=
  LinearMap.toContinuousLinearMap
    { toFun := MetricComplexCotangent.realPart
      map_add' := by intro z w; ext i; simp [MetricComplexCotangent.realPart]
      map_smul' := by intro c z; ext i; simp [MetricComplexCotangent.realPart] }

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} {x : M}

/-- Convert a complex coefficient column in p to real covector coordinates in r.
The two metric coframes need not coincide or satisfy any orientation condition. -/
def mixedCovectorMap (p r : MetricTangentCoframe g x) : C4 →L[ℝ] R4 :=
  realPartL.comp
    (((coordinatesEquiv r).toContinuousLinearMap.comp
      (coordinatesEquiv p).symm.toContinuousLinearMap).restrictScalars ℝ)

theorem mixedCovectorMap_apply (p r : MetricTangentCoframe g x) (z : C4) :
    mixedCovectorMap p r z = realPart (coordinates r (evaluation p z)) := rfl

/-- The exact coefficient convention, without an implicit transpose identification. -/
theorem mixedCovectorMap_apply_coordinate (p r : MetricTangentCoframe g x)
    (z : C4) (j : Fin 4) :
    (mixedCovectorMap p r z) j =
      (evaluation p z ((r.toContinuousLinearEquiv g).symm
        (EuclideanSpace.single j 1))).re := rfl

theorem mixedCovectorMap_apply_sum (p r : MetricTangentCoframe g x)
    (z : C4) (j : Fin 4) :
    (mixedCovectorMap p r z) j = ∑ i : Fin 4,
      ((p.toContinuousLinearEquiv g)
        ((r.toContinuousLinearEquiv g).symm (EuclideanSpace.single j 1))) i * (z i).re := by
  rw [mixedCovectorMap_apply_coordinate]
  change (modelEvaluation z ((p.toContinuousLinearEquiv g)
    ((r.toContinuousLinearEquiv g).symm (EuclideanSpace.single j 1)))).re = _
  rw [modelEvaluation_apply]
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

/-- Reconstruction in the input coframe recovers the same original covector. -/
theorem mixedCovectorMap_coordinates (p r : MetricTangentCoframe g x)
    (α : TangentSpace I x →L[ℝ] ℂ) :
    mixedCovectorMap p r (coordinates p α) = realPart (coordinates r α) := by
  rw [mixedCovectorMap_apply, evaluation_coordinates]

theorem mixedCovectorMap_real_covector (p r : MetricTangentCoframe g x)
    (β : TangentSpace I x →L[ℝ] ℝ) (j : Fin 4) :
    (mixedCovectorMap p r (coordinates p (Complex.ofRealCLM.comp β))) j =
      β ((r.toContinuousLinearEquiv g).symm (EuclideanSpace.single j 1)) := by
  rw [mixedCovectorMap_coordinates]
  rfl

/-- The actual Q-chart column converts to evaluations in any independent metric coframe. -/
theorem mixedCovectorMap_localTriv_fromRealForm {ι : Type*}
    (Q : MetricCoframeCover g ι)
    (β : VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M))
    (i : ι) (x : M) (r : MetricTangentCoframe g x) (j : Fin 4) :
    (mixedCovectorMap (Q.coframe i x) r
      (Q.complexCore.localTriv i ⟨x,Q.fromRealForm β x⟩).2) j =
      β x ((r.toContinuousLinearEquiv g).symm (EuclideanSpace.single j 1)) := by
  have hcol : (Q.complexCore.localTriv i ⟨x,Q.fromRealForm β x⟩).2 =
      coordinates (Q.coframe i x) (Complex.ofRealCLM.comp (β x)) := by
    ext k
    exact Q.localTriv_fromRealForm β i x k
  rw [hcol]
  exact mixedCovectorMap_real_covector (Q.coframe i x) r (β x) j

/-- Whole-vector form of the same independent-frame identity. -/
theorem mixedCovectorMap_localTriv_fromRealForm_eq {ι : Type*}
    (Q : MetricCoframeCover g ι)
    (β : VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M))
    (i : ι) (x : M) (r : MetricTangentCoframe g x) :
    mixedCovectorMap (Q.coframe i x) r
      (Q.complexCore.localTriv i ⟨x,Q.fromRealForm β x⟩).2 =
      WithLp.toLp 2 (fun j : Fin 4 =>
        β x ((r.toContinuousLinearEquiv g).symm (EuclideanSpace.single j 1))) := by
  ext j
  exact mixedCovectorMap_localTriv_fromRealForm Q β i x r j

end IndexTheory.Index.MixedFrameCotangent
#lint- only unusedArguments simpNF synTaut
