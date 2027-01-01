/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicInjectivity
import DifferentialGeometry.Geometry.Operator.HessianAlgebra

/-! # The actual exponential map under constant metric scaling -/
set_option autoImplicit false
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open scoped Manifold ContDiff Topology ENNReal
open private DifferentialGeometry.Geometry.Operator.chartChristoffel_scaleMetric from
  DifferentialGeometry.Geometry.Operator.HessianAlgebra
namespace RicciFlow.Geometry.Exponential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A positive constant metric scaling leaves the actual geodesic spray unchanged. -/
theorem geodesicVectorField_scaleMetric (c : ℝ) (hc : 0 < c)
    (g : SmoothRiemannianMetric I M) :
    geodesicVectorField (scaleMetric c hc g) = geodesicVectorField g := by
  funext p
  simp only [geodesicVectorField, chartChristoffelContraction,
    DifferentialGeometry.Geometry.Operator.chartChristoffel_scaleMetric]
  rfl

/-- Equality of the actual geodesic sprays identifies the library's chosen
maximal exponential maps, including their totalized values outside the domain. -/
theorem expMap_eq_of_geodesicVectorField_eq
    (g h : SmoothRiemannianMetric I M)
    (heq : geodesicVectorField g = geodesicVectorField h) (p : M) :
    expMap g p = expMap h p := by
  funext v
  unfold expMap maximalGeodesic maximalGeodesicChosenCurve HasGeodesicAt
    IsGeodesicOnWithInitial
  rw [heq]

/-- Constant metric scaling leaves the actual exponential map unchanged;
only the metric norm of the tangent input and its injectivity radius scale. -/
theorem expMap_scaleMetric (c : ℝ) (hc : 0 < c)
    (g : SmoothRiemannianMetric I M) (p : M) :
    expMap (scaleMetric c hc g) p = expMap g p :=
  expMap_eq_of_geodesicVectorField_eq _ _ (geodesicVectorField_scaleMetric c hc g) p

private theorem sSup_injOn_scaled_gauge {V X : Type*} (f : V → X) (q : V → ℝ≥0∞)
    {a : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ⊤) :
    sSup {r : ℝ≥0∞ | InjOn f {v | a * q v < r}} =
      a * sSup {r : ℝ≥0∞ | InjOn f {v | q v < r}} := by
  have hset (r : ℝ≥0∞) : {v | a * q v < a * r} = {v | q v < r} := by
    ext v
    exact ENNReal.mul_lt_mul_iff_right ha0 hat
  rw [ENNReal.mul_sSup]
  apply le_antisymm
  · apply sSup_le
    intro r hr
    have hinj : InjOn f {v | q v < a⁻¹ * r} := by
      rw [← hset, ENNReal.mul_inv_cancel_left ha0 hat]
      exact hr
    calc
      r = a * (a⁻¹ * r) := (ENNReal.mul_inv_cancel_left ha0 hat).symm
      _ ≤ _ := by
        refine le_iSup_of_le (a⁻¹ * r) ?_
        exact le_iSup_of_le (show a⁻¹ * r ∈ {r : ℝ≥0∞ | InjOn f {v | q v < r}} from hinj) le_rfl
  · refine iSup_le fun r => iSup_le fun hr => ?_
    apply le_sSup
    change InjOn f {v | a * q v < a * r}
    rw [hset]
    exact hr

variable [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

/-- The canonical intrinsic radius scales by exactly the square root of the
positive metric factor. The identity is in the extended nonnegative reals, so
infinite injectivity radius is retained correctly. -/
theorem intrinsicInjectivityRadiusOf_scaleMetric (c : ℝ) (hc : 0 < c)
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g) (p : M) :
    intrinsicInjectivityRadiusOf (scaleMetric c hc g) (hcomplete.scaleMetric c hc) p =
      ENNReal.ofReal (Real.sqrt c) * intrinsicInjectivityRadiusOf g hcomplete p := by
  rw [intrinsicInjectivityRadiusOf_eq_sSup_expMap,
    intrinsicInjectivityRadiusOf_eq_sSup_expMap, expMap_scaleMetric]
  have hnorm (v : TangentSpace I p) :
      ENNReal.ofReal (Real.sqrt ((scaleMetric c hc g).inner p v v)) =
        ENNReal.ofReal (Real.sqrt c) * ENNReal.ofReal (Real.sqrt (g.inner p v v)) := by
    rw [scaleMetric_inner, Real.sqrt_mul hc.le, ENNReal.ofReal_mul (Real.sqrt_nonneg c)]
  simp_rw [hnorm]
  exact sSup_injOn_scaled_gauge _ _
    (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hc))) ENNReal.ofReal_ne_top

/-- A finite positive canonical injectivity radius becomes exactly one after
scaling by its inverse square. Finiteness is explicit before conversion to reals. -/
theorem intrinsicInjectivityRadiusOf_normalize
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g) (p : M)
    (hfinite : intrinsicInjectivityRadiusOf g hcomplete p ≠ ⊤) :
    let r := (intrinsicInjectivityRadiusOf g hcomplete p).toReal
    let hr : 0 < r := ENNReal.toReal_pos
      (ne_of_gt (intrinsicInjectivityRadiusOf_pos g hcomplete p)) hfinite
    intrinsicInjectivityRadiusOf (scaleMetric (r ^ 2)⁻¹ (inv_pos.mpr (sq_pos_of_pos hr)) g)
      (hcomplete.scaleMetric _ (inv_pos.mpr (sq_pos_of_pos hr))) p = 1 := by
  dsimp only
  rw [intrinsicInjectivityRadiusOf_scaleMetric _ _ g hcomplete p]
  have hr := ENNReal.toReal_pos
    (ne_of_gt (intrinsicInjectivityRadiusOf_pos g hcomplete p)) hfinite
  rw [Real.sqrt_inv, Real.sqrt_sq hr.le, ENNReal.ofReal_inv_of_pos hr,
    ENNReal.ofReal_toReal hfinite]
  exact ENNReal.inv_mul_cancel
    (ne_of_gt (intrinsicInjectivityRadiusOf_pos g hcomplete p)) hfinite

end RicciFlow.Geometry.Exponential
