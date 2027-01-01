import IndexTheory.Analysis.TwoFormHeatKernel3
import IndexTheory.Geometry.OddSignatureHeatTrace3
import IndexTheory.Geometry.MetricFormCauchySchwarz
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# The signed heat trace of the odd signature operator as an integral

For the spectrum of the even-form odd signature operator on a closed oriented Riemannian
three-manifold and every `t > 0`, `Σ λ e^{-tλ²} = ∫_M tr[(d⋆)ₓ K_t(x, x)] dV`, where `K_t` is the
smooth two-form heat kernel and the integrand is continuous. The small-time behaviour of the
integrand is not treated here.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

namespace IndexTheory

section DStarHeatTrace
open Module.End MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped InnerProductSpace

namespace Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [I.Boundaryless] [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private abbrev DMode (g : SmoothRiemannianMetric I M) :=
  Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
    Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))

/-- The operator `d⋆` on two-forms of an oriented Riemannian three-manifold (the two-form
block of the odd signature operator). -/
def dStar3 (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) :
    DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2 :=
  (DifferentialForm.exteriorDerivativeLinearMap (IM := I) (M := M) 1).comp
    (metricHodgeStar3Two g o).toLinearMap

omit [CompactSpace M] [T2Space M] in
theorem dStar3_apply (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (α : DifferentialForm I M 2) :
    dStar3 g o α = DifferentialForm.exteriorDerivative (metricHodgeStar3Two g o α) := rfl

omit [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M] in
private theorem dtr_d_zero (k : ℕ) :
    DifferentialForm.exteriorDerivative (0 : DifferentialForm I M k) = 0 :=
  (DifferentialForm.exteriorDerivativeLinearMap (IM := I) (M := M) k).map_zero

/-- `d⋆` is symmetric for the `L²` pairing of two-forms on a closed oriented three-manifold. -/
theorem metricFormL2Inner_dStar3 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α β : DifferentialForm I M 2) :
    metricFormL2Inner g (dStar3 g o α) β = metricFormL2Inner g α (dStar3 g o β) := by
  have h := evenSignatureOperator3_symmetric g o (0, α) (0, β)
  rw [evenSignatureOperator3_apply, evenSignatureOperator3_apply] at h
  change metricFormL2Inner g (-metricHodgeStar3Three g o (DifferentialForm.exteriorDerivative α)) 0 +
      metricFormL2Inner g (metricHodgeStar3One g o (DifferentialForm.exteriorDerivative 0) +
        DifferentialForm.exteriorDerivative (metricHodgeStar3Two g o α)) β =
    metricFormL2Inner g 0 (-metricHodgeStar3Three g o (DifferentialForm.exteriorDerivative β)) +
      metricFormL2Inner g α (metricHodgeStar3One g o (DifferentialForm.exteriorDerivative 0) +
        DifferentialForm.exteriorDerivative (metricHodgeStar3Two g o β)) at h
  rw [dtr_d_zero, map_zero, zero_add, zero_add, metricFormL2Inner_zero_right,
    metricFormL2Inner_zero_left, zero_add, zero_add] at h
  exact h

omit [CompactSpace M] [T2Space M] in
/-- `d⋆` commutes with the two-form Hodge Laplacian. -/
theorem metricHodgeLaplacian3Two_dStar3 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α : DifferentialForm I M 2) :
    metricHodgeLaplacian3Two g o (dStar3 g o α) = dStar3 g o (metricHodgeLaplacian3Two g o α) := by
  have h1 := evenSignatureOperator3_sq g o (evenSignatureOperator3 g o (0, α))
  have h2 := congrArg (evenSignatureOperator3 g o) (evenSignatureOperator3_sq g o (0, α))
  rw [h2] at h1
  have h3 := congrArg Prod.snd h1
  rw [evenSignatureOperator3_apply] at h3
  change metricHodgeStar3One g o (DifferentialForm.exteriorDerivative
      (metricHodgeLaplacian3Zero g o 0)) +
    DifferentialForm.exteriorDerivative (metricHodgeStar3Two g o
      (metricHodgeLaplacian3Two g o α)) =
    metricHodgeLaplacian3Two g o (metricHodgeStar3One g o (DifferentialForm.exteriorDerivative 0) +
      DifferentialForm.exteriorDerivative (metricHodgeStar3Two g o α)) at h3
  rw [map_zero, dtr_d_zero, map_zero, zero_add, zero_add] at h3
  exact h3.symm

/-- The `L²` mass of `d⋆ψ` is the coexact energy, at most the Hodge energy. -/
theorem metricFormL2Inner_dStar3_self_le (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α : DifferentialForm I M 2) :
    metricFormL2Inner g (dStar3 g o α) (dStar3 g o α) ≤
      metricFormL2Inner g (metricHodgeLaplacian3Two g o α) α := by
  have hiso := metricFormL2Inner_metricHodgeStar3Two g o (dStar3 g o α) (dStar3 g o α)
  rw [← hiso]
  have he : metricHodgeStar3Two g o (dStar3 g o α) = metricCodifferential3Two g o α := rfl
  rw [he, metricHodgeLaplacian3Two_pairing]
  linarith [metricFormL2Inner_self_nonneg g (DifferentialForm.exteriorDerivative α)]

/-- Smooth heat flow of a smooth Hodge eigenform is multiplication by the heat weight. -/
theorem smoothTwoFormHeatSemigroup3_smooth_eigenform (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) {s : ℝ} (hs : 0 < s) {ν : ℝ} (ψ : DifferentialForm I M 2)
    (hψ : metricHodgeLaplacian3Two g o ψ = ν • ψ) :
    smoothTwoFormHeatSemigroup3 g o s hs (smoothFormToAlternatingL2 g 2 ψ) =
      Real.exp (-ν * s) • ψ := by
  apply smoothFormToAlternatingL2_injective g 2
  rw [smoothTwoFormHeatSemigroup_toL23, map_smul,
    twoFormHeatSemigroup_apply_smooth_eigenform3 g o hs.le ψ hψ]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [T2Space M] in
private theorem dtr_eq_of_inner_basis {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (b : HilbertBasis ι ℝ V) {x y : V}
    (h : ∀ i, ⟪b i, x⟫_ℝ = ⟪b i, y⟫_ℝ) : x = y := by
  have hx := b.hasSum_repr x
  have hy := b.hasSum_repr y
  simp only [b.repr_apply_apply, h] at hx
  simp only [b.repr_apply_apply] at hy
  exact hx.unique hy

omit [I.Boundaryless] in
private theorem dtr_inner_smul_left (g : SmoothRiemannianMetric I M) (c : ℝ)
    (a b : (tensorL2AlternatingProjection g 2).range) : ⟪c • a, b⟫_ℝ = c * ⟪a, b⟫_ℝ := by
  rw [Submodule.coe_inner, Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_left]

/-- `d⋆` commutes with positive-time smooth heat flow of smooth two-forms. -/
theorem dStar3_smoothTwoFormHeatSemigroup3 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) {s : ℝ} (hs : 0 < s) (β : DifferentialForm I M 2) :
    dStar3 g o (smoothTwoFormHeatSemigroup3 g o s hs (smoothFormToAlternatingL2 g 2 β)) =
      smoothTwoFormHeatSemigroup3 g o s hs (smoothFormToAlternatingL2 g 2 (dStar3 g o β)) := by
  apply smoothFormToAlternatingL2_injective g 2
  rw [smoothTwoFormHeatSemigroup_toL23]
  let b := twoFormCurvatureShiftedResolventEigenbasis g
  apply dtr_eq_of_inner_basis b
  intro i
  let φ := hodgeTwoFormEigenform3 g o i
  let lam := (i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)
  have hφ : smoothFormToAlternatingL2 g 2 φ = b i := hodgeTwoFormEigenform_toL23 g o i
  have hΔ : metricHodgeLaplacian3Two g o φ = lam • φ := metricHodgeLaplacianTwoForm_eigenform3 g o i
  have hd : metricHodgeLaplacian3Two g o (dStar3 g o φ) = lam • dStar3 g o φ := by
    rw [metricHodgeLaplacian3Two_dStar3, hΔ, map_smul]
  have key (X : DifferentialForm I M 2) :
      ⟪smoothFormToAlternatingL2 g 2 φ, smoothFormToAlternatingL2 g 2 (dStar3 g o X)⟫_ℝ =
        ⟪smoothFormToAlternatingL2 g 2 (dStar3 g o φ), smoothFormToAlternatingL2 g 2 X⟫_ℝ := by
    rw [smoothFormToAlternatingL2_inner, smoothFormToAlternatingL2_inner, metricFormL2Inner_dStar3]
  have hsym := (twoFormHeatSemigroup_isSelfAdjoint3 g o hs.le).isSymmetric
  rw [← hφ]
  calc ⟪smoothFormToAlternatingL2 g 2 φ, smoothFormToAlternatingL2 g 2 (dStar3 g o
          (smoothTwoFormHeatSemigroup3 g o s hs (smoothFormToAlternatingL2 g 2 β)))⟫_ℝ
      = ⟪smoothFormToAlternatingL2 g 2 (dStar3 g o φ), smoothFormToAlternatingL2 g 2
          (smoothTwoFormHeatSemigroup3 g o s hs (smoothFormToAlternatingL2 g 2 β))⟫_ℝ := key _
    _ = ⟪smoothFormToAlternatingL2 g 2 (dStar3 g o φ),
          twoFormHeatSemigroup3 g o s (smoothFormToAlternatingL2 g 2 β)⟫_ℝ := by
        rw [smoothTwoFormHeatSemigroup_toL23]
    _ = ⟪twoFormHeatSemigroup3 g o s (smoothFormToAlternatingL2 g 2 (dStar3 g o φ)),
          smoothFormToAlternatingL2 g 2 β⟫_ℝ := (hsym _ _).symm
    _ = Real.exp (-lam * s) * ⟪smoothFormToAlternatingL2 g 2 (dStar3 g o φ),
          smoothFormToAlternatingL2 g 2 β⟫_ℝ := by
        rw [twoFormHeatSemigroup_apply_smooth_eigenform3 g o hs.le _ hd, dtr_inner_smul_left]
    _ = Real.exp (-lam * s) * ⟪smoothFormToAlternatingL2 g 2 φ,
          smoothFormToAlternatingL2 g 2 (dStar3 g o β)⟫_ℝ := by rw [key]
    _ = ⟪twoFormHeatSemigroup3 g o s (smoothFormToAlternatingL2 g 2 φ),
          smoothFormToAlternatingL2 g 2 (dStar3 g o β)⟫_ℝ := by
        rw [twoFormHeatSemigroup_apply_smooth_eigenform3 g o hs.le _ hΔ, dtr_inner_smul_left]
    _ = _ := hsym _ _

end Analysis

end DStarHeatTrace

section DStarHeatTrace2
open Module.End MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped InnerProductSpace

namespace Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [I.Boundaryless] [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite

/-- The heat-kernel column `x ↦ K_t(x, y) v` as a smooth two-form. -/
def twoFormHeatColumn3 (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (t : ℝ) (ht : 0 < t) (y : M) :
    (TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] DifferentialForm I M 2 :=
  (smoothTwoFormHeatSemigroup3 g o (t / 2) (half_pos ht)).comp
    (twoFormHeatEvaluationAdjoint3 g o (t / 2) (half_pos ht) y).toLinearMap

/-- The column evaluates to the heat kernel. -/
theorem twoFormHeatColumn3_apply (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (t : ℝ) (ht : 0 < t) (y : M)
    (v : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) (x : M) :
    twoFormHeatColumn3 g o t ht y v x = twoFormHeatKernel3 g o t ht x y v := rfl

/-- The diagonal value of `d⋆` applied to heat-kernel columns:
`v ↦ (d⋆ₓ K_t(x, y) v)|_{x = y}`, an endomorphism of the two-form fibre at `y`. -/
def dStarHeatDiagonal3 (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (t : ℝ) (ht : 0 < t) (y : M) :
    (TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] (TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) where
  toFun v := dStar3 g o (twoFormHeatColumn3 g o t ht y v) y
  map_add' v w := by
    rw [map_add, map_add]
    rfl
  map_smul' c v := by
    rw [map_smul, map_smul]
    rfl

private theorem dtr2_time_congr (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a = b)
    (f : (tensorL2AlternatingProjection g 2).range) :
    smoothTwoFormHeatSemigroup3 g o a ha f = smoothTwoFormHeatSemigroup3 g o b hb f := by
  subst h
  rfl

omit [I.Boundaryless] in
private theorem dtr2_inner_smul_left (g : SmoothRiemannianMetric I M) (c : ℝ)
    (a b : (tensorL2AlternatingProjection g 2).range) : ⟪c • a, b⟫_ℝ = c * ⟪a, b⟫_ℝ := by
  rw [Submodule.coe_inner, Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_left]

/-- Spectral expansion of the matrix coefficients of the diagonal `d⋆` heat operator. -/
theorem hasSum_inner_dStarHeatDiagonal3 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (t : ℝ) (ht : 0 < t) (y : M)
    (v w : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) :
    HasSum (fun i : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
        Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ)) =>
      Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t) *
        ((twoFormMetricData g y).inner w (hodgeTwoFormEigenform3 g o i y) *
          (twoFormMetricData g y).inner v (dStar3 g o (hodgeTwoFormEigenform3 g o i) y)))
      ((twoFormMetricData g y).inner w (dStarHeatDiagonal3 g o t ht y v)) := by
  let b := twoFormCurvatureShiftedResolventEigenbasis g
  have h4 : (0 : ℝ) < t / 4 := by positivity
  let F := twoFormHeatEvaluationAdjoint3 g o (t / 2) (half_pos ht) y v
  let β := smoothTwoFormHeatSemigroup3 g o (t / 4) h4 F
  have hcol : twoFormHeatColumn3 g o t ht y v =
      smoothTwoFormHeatSemigroup3 g o (t / 4) h4 (smoothFormToAlternatingL2 g 2 β) := by
    change smoothTwoFormHeatSemigroup3 g o (t / 2) (half_pos ht) F = _
    rw [dtr2_time_congr g o (half_pos ht) (by positivity : (0 : ℝ) < t / 4 + t / 4)
      (by ring) F, smoothTwoFormHeatSemigroup_apply_add3 g o (t / 4) (t / 4) h4 h4.le F,
      smoothTwoFormHeatSemigroup_toL23]
  let G := smoothFormToAlternatingL2 g 2 (dStar3 g o β)
  have hval : dStarHeatDiagonal3 g o t ht y v = twoFormHeatEvaluation3 g o (t / 4) h4 y G := by
    change dStar3 g o (twoFormHeatColumn3 g o t ht y v) y = _
    rw [hcol, dStar3_smoothTwoFormHeatSemigroup3, twoFormHeatEvaluation_apply3]
  rw [hval, ← twoFormHeatEvaluationAdjoint_inner3]
  apply (b.hasSum_inner_mul_inner _ _).congr_fun
  intro i
  let lam := (i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)
  let φ := hodgeTwoFormEigenform3 g o i
  have hφ : smoothFormToAlternatingL2 g 2 φ = b i := hodgeTwoFormEigenform_toL23 g o i
  have hΔ : metricHodgeLaplacian3Two g o φ = lam • φ := metricHodgeLaplacianTwoForm_eigenform3 g o i
  have hd : metricHodgeLaplacian3Two g o (dStar3 g o φ) = lam • dStar3 g o φ := by
    rw [metricHodgeLaplacian3Two_dStar3, hΔ, map_smul]
  have hsym := (twoFormHeatSemigroup_isSelfAdjoint3 g o h4.le).isSymmetric
  -- first factor
  have h1 : ⟪twoFormHeatEvaluationAdjoint3 g o (t / 4) h4 y w, b i⟫_ℝ =
      Real.exp (-lam * (t / 4)) * (twoFormMetricData g y).inner w (φ y) := by
    rw [twoFormHeatEvaluationAdjoint_inner3, twoFormHeatEvaluation_apply3,
      smoothTwoFormHeatSemigroup_eigenbasis3, DifferentialForm.smul_apply]
    simp only [MetricFiberData.inner, map_smul, smul_eq_mul]
    rfl
  -- second factor
  have h2 : ⟪b i, G⟫_ℝ = Real.exp (-lam * (t / 4)) * Real.exp (-lam * (t / 2)) *
      (twoFormMetricData g y).inner v (dStar3 g o φ y) := by
    have e1 : ⟪b i, G⟫_ℝ = ⟪smoothFormToAlternatingL2 g 2 (dStar3 g o φ),
        smoothFormToAlternatingL2 g 2 β⟫_ℝ := by
      rw [← hφ, smoothFormToAlternatingL2_inner, smoothFormToAlternatingL2_inner,
        metricFormL2Inner_dStar3]
    have e2 : smoothFormToAlternatingL2 g 2 β = twoFormHeatSemigroup3 g o (t / 4) F :=
      smoothTwoFormHeatSemigroup_toL23 g o (t / 4) h4 F
    have e3 : ⟪smoothFormToAlternatingL2 g 2 (dStar3 g o φ), twoFormHeatSemigroup3 g o (t / 4) F⟫_ℝ
        = ⟪twoFormHeatSemigroup3 g o (t / 4) (smoothFormToAlternatingL2 g 2 (dStar3 g o φ)),
          F⟫_ℝ := (hsym _ F).symm
    rw [e1, e2, e3, twoFormHeatSemigroup_apply_smooth_eigenform3 g o h4.le _ hd,
      dtr2_inner_smul_left, real_inner_comm, twoFormHeatEvaluationAdjoint_inner3,
      twoFormHeatEvaluation_apply3,
      smoothTwoFormHeatSemigroup3_smooth_eigenform g o (half_pos ht) _ hd,
      DifferentialForm.smul_apply]
    simp only [MetricFiberData.inner, map_smul, smul_eq_mul]
    ring_nf
  rw [h1, h2]
  have hw : Real.exp (-lam * t) =
      Real.exp (-lam * (t / 4)) * (Real.exp (-lam * (t / 4)) * Real.exp (-lam * (t / 2))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  change Real.exp (-lam * t) * _ = _
  rw [hw]
  ring

end Analysis

end DStarHeatTrace2

section DStarHeatTrace3
open Module.End MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped InnerProductSpace

namespace Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [I.Boundaryless] [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private abbrev TMode (g : SmoothRiemannianMetric I M) :=
  Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
    Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))

omit [CompactSpace M] [I.Boundaryless] [T2Space M] in
private theorem dtr3_fiber_inner_exterior (g : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (twoFormMetricData g x).inner v w = 2 * metricExteriorInnerAt g x v w := by
  rw [twoFormMetricData_inner]
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  erw [inner0S_identity_eq_sum g x 2 b (metricInverseInBasis_of_orthonormal g b hb)]
  change (∑ j : Fin 2 → Fin (Module.finrank ℝ (TangentSpace I x)),
    v (fun i => b (j i)) * w (fun i => b (j i))) = _
  simpa only [show (Nat.factorial 2 : ℝ) = 2 by norm_num] using
    (factorial_mul_metricExteriorInnerAt g x b hb v w).symm

/-- The fibre trace of the diagonal `d⋆` heat operator is the convergent spectral series
`∑ᵢ 2 e^{-tλᵢ} ⟨φᵢ(y), (d⋆φᵢ)(y)⟩` (exterior fibre metric). -/
theorem hasSum_trace_dStarHeatDiagonal3 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (t : ℝ) (ht : 0 < t) (y : M) :
    HasSum (fun i : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
        Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ)) =>
      2 * Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t) *
        metricExteriorInnerAt g y (hodgeTwoFormEigenform3 g o i y)
          (dStar3 g o (hodgeTwoFormEigenform3 g o i) y))
      (LinearMap.trace ℝ (TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) (dStarHeatDiagonal3 g o t ht y)) := by
  classical
  let F := TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ
  let D := twoFormMetricData g y
  let : NormedAddCommGroup F := D.toNormedAddCommGroupOfTopology
  let : SeminormedAddCommGroup F := D.toNormedAddCommGroupOfTopology.toSeminormedAddCommGroup
  let : InnerProductSpace ℝ F := D.toInnerProductSpaceOfTopology
  let b := stdOrthonormalBasis ℝ F
  have hp (j : Fin (Module.finrank ℝ F)) :=
    hasSum_inner_dStarHeatDiagonal3 g o t ht y (b j) (b j)
  have hs := hasSum_sum (s := Finset.univ) (fun j _ => hp j)
  have hvalue : (∑ j, (twoFormMetricData g y).inner (b j) (dStarHeatDiagonal3 g o t ht y (b j))) =
      LinearMap.trace ℝ F (dStarHeatDiagonal3 g o t ht y) := by
    rw [LinearMap.trace_eq_sum_inner _ b]
    rfl
  rw [hvalue] at hs
  have hpar (a c : F) : (∑ j, (twoFormMetricData g y).inner (b j) a *
      (twoFormMetricData g y).inner (b j) c) = (twoFormMetricData g y).inner a c := by
    have h := b.sum_inner_mul_inner a c
    change (∑ j, D.inner a (b j) * D.inner (b j) c) = D.inner a c at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro j _
    rw [D.inner_comm (b j) a]
  apply hs.congr_fun
  intro i
  rw [← Finset.mul_sum, hpar, dtr3_fiber_inner_exterior]
  ring

private def dtr3Term (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (t : ℝ) (i : TMode g) (x : M) : ℝ :=
  2 * Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t) *
    metricExteriorInnerAt g x (hodgeTwoFormEigenform3 g o i x)
      (dStar3 g o (hodgeTwoFormEigenform3 g o i) x)

/-- The pointwise density `x ↦ tr[(d⋆)ₓ K_t(x, x)]` of the odd signature heat trace on
two-forms. -/
def dStarHeatTraceDensity3 (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (t : ℝ) (ht : 0 < t) (x : M) : ℝ :=
  LinearMap.trace ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (dStarHeatDiagonal3 g o t ht x)

private theorem dtr3_density_eq (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (t : ℝ) (ht : 0 < t) (x : M) :
    dStarHeatTraceDensity3 g o t ht x = ∑' i : TMode g, dtr3Term g o t i x :=
  (hasSum_trace_dStarHeatDiagonal3 g o t ht x).tsum_eq.symm

private theorem dtr3_term_continuous (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (t : ℝ) (i : TMode g) :
    Continuous (dtr3Term g o t i) :=
  continuous_const.mul (contMDiff_metricExteriorInnerAt g (hodgeTwoFormEigenform3 g o i)
    (dStar3 g o (hodgeTwoFormEigenform3 g o i))).continuous

private theorem dtr3_amgm {x A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (h : x ^ 2 ≤ A * B) :
    |x| ≤ (A + B) / 2 := by
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (A - B)]

private theorem dtr3_majorant (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) {t : ℝ} (ht : 0 < t) :
    ∃ u : TMode g → ℝ, Summable u ∧ ∀ i x, ‖dtr3Term g o t i x‖ ≤ u i := by
  obtain ⟨C, _, hC⟩ := exists_uniform_twoFormHeat_evaluation_bound3 g o (t / 4) (by positivity)
  let rate : TMode g → ℝ := fun i =>
    (i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)
  refine ⟨fun i => C ^ 2 * Real.exp (-(t / 2) * rate i) +
    C ^ 2 * (rate i ^ 1 * Real.exp (-(t / 2) * rate i)), ?_, ?_⟩
  · exact ((summable_twoFormHeat_weights3 g o (half_pos ht)).mul_left _).add
      ((summable_twoFormHeat_moments3 g o (half_pos ht) 1).mul_left _)
  · intro i x
    let φ := hodgeTwoFormEigenform3 g o i
    let ψ := dStar3 g o φ
    let w := Real.exp (-rate i * (t / 4))
    have hΔ : metricHodgeLaplacian3Two g o φ = rate i • φ :=
      metricHodgeLaplacianTwoForm_eigenform3 g o i
    have hd : metricHodgeLaplacian3Two g o ψ = rate i • ψ := by
      change metricHodgeLaplacian3Two g o (dStar3 g o φ) = rate i • dStar3 g o φ
      rw [metricHodgeLaplacian3Two_dStar3, hΔ, map_smul]
    have hb : ‖twoFormCurvatureShiftedResolventEigenbasis g i‖ = 1 :=
      (twoFormCurvatureShiftedResolventEigenbasis g).orthonormal.norm_eq_one i
    have h1 := hC (twoFormCurvatureShiftedResolventEigenbasis g i) x
    rw [smoothTwoFormHeatSemigroup_eigenbasis3, hb, one_pow, mul_one] at h1
    simp only [DifferentialForm.smul_apply, metricExteriorInnerAt_smul_left] at h1
    rw [metricExteriorInnerAt_symm g x (hodgeTwoFormEigenform3 g o i x),
      metricExteriorInnerAt_smul_left] at h1
    change w * (w * metricExteriorInnerAt g x (φ x) (φ x)) ≤ C ^ 2 at h1
    have h2 := hC (smoothFormToAlternatingL2 g 2 ψ) x
    rw [smoothTwoFormHeatSemigroup3_smooth_eigenform g o _ ψ hd] at h2
    simp only [DifferentialForm.smul_apply, metricExteriorInnerAt_smul_left] at h2
    rw [metricExteriorInnerAt_symm g x (ψ x), metricExteriorInnerAt_smul_left] at h2
    change w * (w * metricExteriorInnerAt g x (ψ x) (ψ x)) ≤
      C ^ 2 * ‖smoothFormToAlternatingL2 g 2 ψ‖ ^ 2 at h2
    have hφ1 : (2 : ℝ) * metricFormL2Inner g φ φ = 1 := by
      have h := smoothFormToAlternatingL2_inner g φ φ
      rw [hodgeTwoFormEigenform_toL23, real_inner_self_eq_norm_sq, hb] at h
      norm_num [Nat.factorial] at h
      linarith
    have hn : ‖smoothFormToAlternatingL2 g 2 ψ‖ ^ 2 ≤ rate i := by
      rw [← real_inner_self_eq_norm_sq, smoothFormToAlternatingL2_inner]
      have hle := metricFormL2Inner_dStar3_self_le g o φ
      rw [hΔ, metricFormL2Inner_smul_left] at hle
      norm_num [Nat.factorial]
      calc 2 * metricFormL2Inner g ψ ψ ≤ 2 * (rate i * metricFormL2Inner g φ φ) := by
            change 2 * metricFormL2Inner g (dStar3 g o φ) (dStar3 g o φ) ≤ _
            linarith
        _ = rate i * (2 * metricFormL2Inner g φ φ) := by ring
        _ = rate i := by rw [hφ1, mul_one]
    have hamgm := dtr3_amgm (metricExteriorInnerAt_self_nonneg g x (φ x))
      (metricExteriorInnerAt_self_nonneg g x (ψ x)) (metricExteriorInnerAt_sq_le g x (φ x) (ψ x))
    have hw : Real.exp (-rate i * t) = Real.exp (-(t / 2) * rate i) * (w * w) := by
      simp only [w, ← Real.exp_add]
      congr 1
      ring
    calc
      ‖dtr3Term g o t i x‖ =
          2 * Real.exp (-rate i * t) * |metricExteriorInnerAt g x (φ x) (ψ x)| := by
        rw [Real.norm_eq_abs]
        unfold dtr3Term
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ 2 * Real.exp (-rate i * t) *
          ((metricExteriorInnerAt g x (φ x) (φ x) + metricExteriorInnerAt g x (ψ x) (ψ x)) / 2) :=
        mul_le_mul_of_nonneg_left hamgm (by positivity)
      _ = Real.exp (-(t / 2) * rate i) * (w * (w * metricExteriorInnerAt g x (φ x) (φ x)) +
          w * (w * metricExteriorInnerAt g x (ψ x) (ψ x))) := by
        rw [hw]
        ring
      _ ≤ Real.exp (-(t / 2) * rate i) * (C ^ 2 + C ^ 2 * rate i) :=
        mul_le_mul_of_nonneg_left (add_le_add h1
          (h2.trans (mul_le_mul_of_nonneg_left hn (sq_nonneg C)))) (by positivity)
      _ = _ := by ring

/-- At positive time the density `x ↦ tr[(d⋆)ₓ K_t(x, x)]` is continuous. -/
theorem continuous_dStarHeatTraceDensity3 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) {t : ℝ} (ht : 0 < t) :
    Continuous (dStarHeatTraceDensity3 g o t ht) := by
  obtain ⟨u, hu, hb⟩ := dtr3_majorant g o ht
  rw [show dStarHeatTraceDensity3 g o t ht = fun x => ∑' i : TMode g, dtr3Term g o t i x from
    funext (dtr3_density_eq g o t ht)]
  exact continuous_tsum (dtr3_term_continuous g o t) hu hb

private theorem dtr3_term_integrable (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (t : ℝ) (i : TMode g) :
    Integrable (dtr3Term g o t i) (riemannianVolumeMeasure (I := I) (M := M) g) :=
  (integrable_metricExteriorInnerAt g (hodgeTwoFormEigenform3 g o i)
    (dStar3 g o (hodgeTwoFormEigenform3 g o i))).const_mul _

private theorem dtr3_integral_term (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (t : ℝ) (i : TMode g) :
    (∫ x, dtr3Term g o t i x ∂riemannianVolumeMeasure (I := I) (M := M) g) =
      2 * Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t) *
        metricFormL2Inner g (hodgeTwoFormEigenform3 g o i)
          (dStar3 g o (hodgeTwoFormEigenform3 g o i)) := by
  unfold dtr3Term
  rw [integral_const_mul]
  rfl

/-- **Spectral side = local side.** For `t > 0`, the integral over the closed oriented
Riemannian three-manifold of the actual diagonal trace `tr[(d⋆)ₓ K_t(x, x)]` of the
two-form heat kernel equals the convergent series `∑ᵢ 2 e^{-tλᵢ} ⟨φᵢ, d⋆φᵢ⟩_{L²}` over a
smooth orthonormal eigenbasis `φᵢ` of the Hodge Laplacian on two-forms (the factor `2` is
the tensor normalization of the basis, `‖φᵢ‖²_{ext} = 1/2`). -/
theorem hasSum_integral_dStarHeatTraceDensity3 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) {t : ℝ} (ht : 0 < t) :
    HasSum (fun i : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
        Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ)) =>
      2 * Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t) *
        metricFormL2Inner g (hodgeTwoFormEigenform3 g o i)
          (dStar3 g o (hodgeTwoFormEigenform3 g o i)))
      (∫ x, dStarHeatTraceDensity3 g o t ht x ∂riemannianVolumeMeasure (I := I) (M := M) g) := by
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hc := (summable_twoFormHeat_weights3 g o ht).countable_support
  have hsupport : Function.support (fun i : TMode g => Real.exp
      (-t * ((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)))) = Set.univ := by
    ext i
    simp only [Function.mem_support, Set.mem_univ]
    exact iff_true_intro (Real.exp_ne_zero _)
  rw [hsupport] at hc
  let : Countable (TMode g) := Set.countable_univ_iff.mp hc
  obtain ⟨u, hu, hb⟩ := dtr3_majorant g o ht
  have hnorm : Summable (fun i : TMode g =>
      ∫ x, ‖dtr3Term g o t i x‖ ∂riemannianVolumeMeasure (I := I) (M := M) g) := by
    apply (hu.mul_left
      ((riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ)).of_norm_bounded
    intro i
    rw [Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
    calc
      _ ≤ ∫ _ : M, u i ∂riemannianVolumeMeasure (I := I) (M := M) g :=
        integral_mono (dtr3_term_integrable g o t i).norm (integrable_const _) (hb i)
      _ = _ := by rw [integral_const, smul_eq_mul]
  have hsumm : Summable (fun i : TMode g =>
      ∫ x, dtr3Term g o t i x ∂riemannianVolumeMeasure (I := I) (M := M) g) :=
    hnorm.of_norm_bounded (fun i => norm_integral_le_integral_norm _)
  have hint : (∫ x, dStarHeatTraceDensity3 g o t ht x
      ∂riemannianVolumeMeasure (I := I) (M := M) g) =
      ∑' i : TMode g, ∫ x, dtr3Term g o t i x ∂riemannianVolumeMeasure (I := I) (M := M) g := by
    rw [show dStarHeatTraceDensity3 g o t ht = fun x => ∑' i : TMode g, dtr3Term g o t i x from
      funext (dtr3_density_eq g o t ht)]
    exact (integral_tsum_of_summable_integral_norm (dtr3_term_integrable g o t) hnorm).symm
  have hfun : (fun i : TMode g =>
      ∫ x, dtr3Term g o t i x ∂riemannianVolumeMeasure (I := I) (M := M) g) =
      fun i => 2 * Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t) *
        metricFormL2Inner g (hodgeTwoFormEigenform3 g o i)
          (dStar3 g o (hodgeTwoFormEigenform3 g o i)) :=
    funext (dtr3_integral_term g o t)
  rw [hint, hfun]
  rw [hfun] at hsumm
  exact hsumm.hasSum

/-- The same identity as an equality of the integrated diagonal trace with the spectral sum. -/
theorem integral_dStarHeatTraceDensity3_eq_tsum (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) {t : ℝ} (ht : 0 < t) :
    (∫ x, dStarHeatTraceDensity3 g o t ht x ∂riemannianVolumeMeasure (I := I) (M := M) g) =
      ∑' i : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
          Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ)),
        2 * Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t) *
          metricFormL2Inner g (hodgeTwoFormEigenform3 g o i)
            (dStar3 g o (hodgeTwoFormEigenform3 g o i)) :=
  (hasSum_integral_dStarHeatTraceDensity3 g o ht).tsum_eq.symm

/-- The smooth eigenforms used for the odd signature operator spectrum agree with the
smooth heat eigenforms (both realize the same Hilbert basis vector). -/
theorem hodge3TwoFormEigenform_eq_hodgeTwoFormEigenform3 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3)
    (i : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))) :
    hodge3TwoFormEigenform g o i = hodgeTwoFormEigenform3 g o i :=
  smoothFormToAlternatingL2_injective g 2
    (by rw [hodge3TwoFormEigenform_toL2, hodgeTwoFormEigenform_toL23])

/-- The two-form spectral series appearing in the signed heat trace of the odd signature
operator equals the integrated local diagonal trace `∫ tr[(d⋆)ₓ K_t(x, x)] dV`. -/
theorem tsum_hodge3TwoFormEigenform_dStar_eq_integral (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) {t : ℝ} (ht : 0 < t) :
    (∑' j : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
        Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ)),
      2 * metricFormL2Inner g (hodge3TwoFormEigenform g o j)
        (DifferentialForm.exteriorDerivative (metricHodgeStar3Two g o
          (hodge3TwoFormEigenform g o j))) *
        Real.exp (-((j.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t)) =
      ∫ x, dStarHeatTraceDensity3 g o t ht x ∂riemannianVolumeMeasure (I := I) (M := M) g := by
  rw [integral_dStarHeatTraceDensity3_eq_tsum g o ht]
  apply tsum_congr
  intro j
  rw [hodge3TwoFormEigenform_eq_hodgeTwoFormEigenform3, ← dStar3_apply]
  ring

end Analysis

end DStarHeatTrace3

section SignedHeatTraceLocal3
open IndexTheory.SpectralEta IndexTheory.Analysis MeasureTheory
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless]

/-- **The signed heat trace of the odd signature operator is the integral of the local
`d⋆` heat-kernel trace.** On a closed oriented Riemannian three-manifold there is a smooth
orthonormal eigenbasis of the even signature operator `B` (on `Ω⁰ ⊕ Ω²`) with discrete
spectrum `lam` such that, for every `t > 0`,
`∑ᵢ sign(lamᵢ) e^{-t lamᵢ²} = ∫ tr[(d⋆)ₓ K_t(x, x)] dV`, where `K_t` is the actual heat kernel
of the Hodge Laplacian on two-forms. -/
theorem exists_evenSignatureOperator3_eigenbasis_signedHeatTrace_eq_integral
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) :
    ∃ (ι : Type) (b : HilbertBasis ι ℝ (evenFormL2 g))
      (φ : ι → DifferentialForm I M 0 × DifferentialForm I M 2) (lam : ι → ℝ),
      (∀ i, evenFormToL2 g (φ i) = b i) ∧
      (∀ i, evenSignatureOperator3 g o (φ i) = lam i • φ i) ∧
      (∀ L : ℝ, {i | |lam i| ≤ L}.Finite) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ i, lam i = 0 ∨ c ≤ |lam i|) ∧
      (∃ σ : ℝ, 0 < σ ∧ Summable fun i => |lam i| ^ (-σ)) ∧
      (∀ (t : ℝ) (ht : 0 < t), signedHeatTrace lam t =
        (((∫ x, dStarHeatTraceDensity3 g o t ht x
          ∂riemannianVolumeMeasure (I := I) (M := M) g) : ℝ) : ℂ)) := by
  obtain ⟨ι, b, φ, lam, h1, h2, h3, h4, h5, h6⟩ :=
    exists_evenSignatureOperator3_eigenbasis_signedHeatTrace g o
  refine ⟨ι, b, φ, lam, h1, h2, h3, h4, h5, fun t ht => ?_⟩
  rw [h6 t ht, tsum_hodge3TwoFormEigenform_dStar_eq_integral g o ht]

end SignedHeatTraceLocal3

end IndexTheory
