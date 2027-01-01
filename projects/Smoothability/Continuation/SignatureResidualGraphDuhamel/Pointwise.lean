import Continuation.SignatureExteriorEnergy.Integrated

/-! # Pointwise bounds for the actual alternating L² realization of forms -/
noncomputable section
open Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff RealInnerProductSpace
namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A pointwise exterior-metric bound gives the corresponding actual tensor L²
bound, with the degree-factorial normalization retained. -/
theorem smoothFormToAlternatingL2_norm_sq_le_of_pointwise {k : ℕ}
    (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M k) (C : ℝ)
    (hC : ∀ x, metricExteriorInnerAt g x (α x) (α x) ≤ C) :
    ‖smoothFormToAlternatingL2 g k α‖ ^ 2 ≤
      (k.factorial : ℝ) * (riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ * C := by
  let _ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  rw [← real_inner_self_eq_norm_sq, smoothFormToAlternatingL2_inner]
  unfold metricFormL2Inner
  calc
    (k.factorial : ℝ) * (∫ x, metricExteriorInnerAt g x (α x) (α x)
        ∂riemannianVolumeMeasure (I := I) (M := M) g) ≤
        (k.factorial : ℝ) * (∫ _ : M, C ∂riemannianVolumeMeasure (I := I) (M := M) g) :=
      mul_le_mul_of_nonneg_left (integral_mono (integrable_metricExteriorInnerAt g α α)
        (integrable_const C) hC) (Nat.cast_nonneg _)
    _ = _ := by simp only [integral_const, smul_eq_mul, mul_assoc]

end IndexTheory.Analysis
