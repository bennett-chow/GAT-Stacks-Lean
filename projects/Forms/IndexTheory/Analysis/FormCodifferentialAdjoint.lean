import IndexTheory.Connection.ExteriorDerivativeCovariant
import IndexTheory.Geometry.MetricCodifferential
import IndexTheory.Tensor.AlternatingCovariantPairing
import IndexTheory.Geometry.MetricFormTensorPairing
import IndexTheory.Analysis.TensorDivergenceIntegral
import IndexTheory.Integration.MetricFormL2Pairing
import IndexTheory.Tensor.FormDimensionZero

/-! # Formal adjointness of the exterior derivative and the metric codifferential -/
noncomputable section
set_option autoImplicit false


namespace IndexTheory
open Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless] [CompactSpace M]

omit [I.Boundaryless] in
private theorem tensor_pairing_integral {k : ℕ}
    (g : SmoothRiemannianMetric I M) (α β : DifferentialForm I M k) :
    (∫ x, inner0S g x k (α x).toContinuousMultilinearMap (β x).toContinuousMultilinearMap
      ∂(DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := I) (M := M) g)) =
      (k.factorial : ℝ) * metricFormL2Inner g α β := by
  simp_rw [inner0S_eq_factorial_mul_metricExteriorInnerAt]
  exact integral_const_mul _ _

/-- The negative covariant trace is the formal adjoint of the actual exterior
 derivative for the established exterior-power metric in every degree. -/
theorem metricFormL2Inner_exteriorDerivative
    (g : SmoothRiemannianMetric I M) (k : ℕ)
    (α : DifferentialForm I M k) (β : DifferentialForm I M (k + 1)) :
    metricFormL2Inner g (DifferentialForm.exteriorDerivative α) β =
      metricFormL2Inner g α (metricCodifferential g k β) := by
  by_cases hd : Module.finrank ℝ E = 0
  · have hβ : β = 0 := differentialForm_eq_zero_of_model_finrank_zero hd (Nat.succ_pos k) β
    subst β
    rw [map_zero, metricFormL2Inner_zero_right, metricFormL2Inner_zero_right]
  · let : NeZero (Module.finrank ℝ E) := ⟨hd⟩
    let T : Tensor0SField (I := I) (M := M) (n := ∞) k := AlternatingSection.toMultilinearSection (IB := I) (F := E)
      (E := (TangentSpace I : M → Type _)) α
    let V : Tensor0SField (I := I) (M := M) (n := ∞) (k + 1) := AlternatingSection.toMultilinearSection (IB := I) (F := E)
      (E := (TangentSpace I : M → Type _)) β
    have hd (x : M) :
        inner0S g x (k + 1)
          (DifferentialForm.exteriorDerivative α x).toContinuousMultilinearMap
          (β x).toContinuousMultilinearMap =
        ((k + 1 : ℕ) : ℝ) * inner0S g x (k + 1) (metricNabla0S g T x) (V x) := by
      have he : (DifferentialForm.exteriorDerivative α x).toContinuousMultilinearMap =
          ∑ i : Fin (k + 1), ((-1 : ℝ) ^ (i : ℕ)) •
            (metricNabla0S g T x).domDomCongr i.cycleRange.symm := by
        apply tensor0SSpace_ext
        intro v
        change DifferentialForm.exteriorDerivative α x v = _
        rw [DifferentialForm.exteriorDerivative_eq_leviCivita g]
        erw [Tensor0SSpace.sum_apply]
        apply Finset.sum_congr rfl
        intro i _
        change (-1 : ℝ) ^ (i : ℕ) * _ = (-1 : ℝ) ^ (i : ℕ) *
          (metricNabla0S g T x) (v ∘ i.cycleRange.symm)
        rw [← Fin.cons_removeNth_eq_comp_cycleRange_symm]
        change _ = (-1 : ℝ) ^ (i : ℕ) * totalNabla0SFun k
          (DifferentialGeometry.Geometry.Connection.LeviCivita g)
          (AlternatingSection.toMultilinearSection α) x (Fin.cons (v i) (i.removeNth v))
        rw [totalNabla0SFun_toMultilinearSection_apply]
      rw [he]
      exact inner0S_alternating_covariant_sum g x (metricNabla0S g T x) (β x)
    have hδ (x : M) :
        inner0S g x k (α x).toContinuousMultilinearMap
            (metricCodifferential g k β x).toContinuousMultilinearMap =
          -inner0S g x k (covDiv0SField g V x) (T x) := by
      have h := congrArg (fun S => S x) (metricCodifferential_toMultilinearSection g k β)
      change (metricCodifferential g k β x).toContinuousMultilinearMap =
        (-1 : ℝ) • covDiv0SField g V x at h
      rw [h]
      erw [inner0S_smul_right]
      rw [neg_one_mul]
      erw [inner0S_symm]
      rfl
    have hparts := integral_covDiv0SField_eq_neg_metricNabla0S g k T V
    have hcalc :
        (((k + 1).factorial : ℕ) : ℝ) *
            metricFormL2Inner g (DifferentialForm.exteriorDerivative α) β =
          ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) *
            metricFormL2Inner g α (metricCodifferential g k β) := by
      rw [← tensor_pairing_integral]
      simp_rw [hd]
      rw [integral_const_mul]
      rw [mul_assoc, ← tensor_pairing_integral]
      simp_rw [hδ]
      rw [integral_neg]
      erw [hparts]
      rw [neg_neg]
    rw [Nat.factorial_succ, Nat.cast_mul] at hcalc
    exact mul_left_cancel₀
      (mul_ne_zero (by positivity) (by exact_mod_cast k.factorial_ne_zero)) hcalc

end IndexTheory
