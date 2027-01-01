import IndexTheory.Analysis.OneFormHeatKernel
import IndexTheory.Integration.MetricFormL2Pairing
import Mathlib.Analysis.InnerProductSpace.Trace
import IndexTheory.Geometry.HodgeLaplacianOneForm4

/-!
# The heat trace of the one-form Hodge Laplacian

The diagonal fibre trace of the one-form heat kernel is the convergent spectral density
`Σᵢ e^{-tνᵢ} |φᵢ(x)|²` over the smooth orthonormal eigenbasis, it is nonnegative, and its
integral over the closed manifold is the heat trace `Σᵢ e^{-tνᵢ}`.
-/

noncomputable section

namespace IndexTheory


section OneFormHeatTrace
open Bundle Manifold DifferentialGeometry Module.End MeasureTheory
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open Analysis
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 1)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The index type of the smooth one-form eigenbasis. -/
abbrev OneFormHeatMode := Σ μ : Eigenvalues (oneFormCurvatureShiftedResolvent g).toLinearMap,
  Fin (Module.finrank ℝ (eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap μ))

/-- The Hodge eigenvalue `νᵢ` of the eigenform with index `i`. -/
def oneFormHeatRate (i : OneFormHeatMode g) : ℝ :=
  (i.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1)

omit [CompactSpace M] [I.Boundaryless] [T2Space M] in
/-- On one-covectors the tensor fibre metric is the exterior metric (`1! = 1`). -/
theorem oneFormMetricData_inner_eq_metricExteriorInnerAt (x : M)
    (v w : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
    (oneFormMetricData g x).inner v w = metricExteriorInnerAt g x v w := by
  rw [oneFormMetricData_inner]
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  erw [inner0S_identity_eq_sum g x 1 b (metricInverseInBasis_of_orthonormal g b hb)]
  change (∑ j : Fin 1 → Fin (Module.finrank ℝ (TangentSpace I x)),
    v (fun i => b (j i)) * w (fun i => b (j i))) = _
  simpa only [show (Nat.factorial 1 : ℝ) = 1 by norm_num, one_mul] using
    (factorial_mul_metricExteriorInnerAt g x b hb v w).symm

/-- For any fibre endomorphism `T`, the eigenbasis series of `⟨T K_{t/2} φᵢ, K_{t/2} φᵢ⟩`
converges to the fibre trace of `T ∘ K_t(x,x)`. -/
theorem hasSum_oneFormHeatKernel_trace_comp (t : ℝ) (ht : 0 < t) (x : M)
    (T : (TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ]
      (TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ)) :
    HasSum (fun i : OneFormHeatMode g => (oneFormMetricData g x).inner
      (T (oneFormHeatEvaluation g o (t / 2) (half_pos ht) x
        (oneFormCurvatureShiftedResolventEigenbasis g i)))
      (oneFormHeatEvaluation g o (t / 2) (half_pos ht) x
        (oneFormCurvatureShiftedResolventEigenbasis g i)))
      (LinearMap.trace ℝ (TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ)
        (T.comp (oneFormHeatKernel g o t ht x x)).toLinearMap) := by
  classical
  let F := TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ
  let D := oneFormMetricData g x
  let : NormedAddCommGroup F := D.toNormedAddCommGroupOfTopology
  let : SeminormedAddCommGroup F := D.toNormedAddCommGroupOfTopology.toSeminormedAddCommGroup
  let : InnerProductSpace ℝ F := D.toInnerProductSpaceOfTopology
  let b := stdOrthonormalBasis ℝ F
  let h := oneFormCurvatureShiftedResolventEigenbasis g
  let A := oneFormHeatEvaluation g o (t / 2) (half_pos ht) x
  let B := oneFormHeatEvaluationAdjoint g o (t / 2) (half_pos ht) x
  have hp (j : Fin (Module.finrank ℝ F)) :=
    h.hasSum_inner_mul_inner (B (T (b j))) (B (b j))
  have hs := hasSum_sum (s := Finset.univ) (fun j _ => hp j)
  have hvalue : (∑ j, ⟪B (T (b j)), B (b j)⟫_ℝ) =
      LinearMap.trace ℝ F (T.comp (oneFormHeatKernel g o t ht x x)).toLinearMap := by
    change _ = LinearMap.trace ℝ F
      (T.toLinearMap * (oneFormHeatKernel g o t ht x x).toLinearMap)
    rw [LinearMap.trace_mul_comm, LinearMap.trace_eq_sum_inner _ b]
    apply Finset.sum_congr rfl
    intro j _
    change _ = D.inner (b j) (oneFormHeatKernel g o t ht x x (T (b j)))
    rw [D.inner_comm, oneFormHeatKernel_inner]
  rw [hvalue] at hs
  apply hs.congr_fun
  intro i
  have he : (∑ j, D.inner (b j) (A (h i)) • b j) = A (h i) := by
    exact b.sum_repr' (A (h i))
  calc
    _ = D.inner (T (∑ j, D.inner (b j) (A (h i)) • b j)) (A (h i)) := by rw [he]
    _ = ∑ j, D.inner (T (b j)) (A (h i)) * D.inner (b j) (A (h i)) := by
      simp only [MetricFiberData.inner, map_sum, map_smul, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [show ⟪h i, B (b j)⟫_ℝ = ⟪B (b j), h i⟫_ℝ from real_inner_comm _ _]
      simp only [B, A, D, oneFormHeatEvaluationAdjoint_inner]

/-- **Pointwise heat trace.** The fibre trace of the diagonal one-form heat kernel is the
convergent spectral density `Σᵢ e^{-tνᵢ} |φᵢ(x)|²` of the smooth orthonormal eigenbasis. -/
theorem hasSum_oneFormHeatKernel_trace (t : ℝ) (ht : 0 < t) (x : M) :
    HasSum (fun i : OneFormHeatMode g =>
      Real.exp (-oneFormHeatRate g i * t) *
        metricExteriorInnerAt g x (hodgeOneFormEigenform g o i x) (hodgeOneFormEigenform g o i x))
      (LinearMap.trace ℝ (TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ)
        (oneFormHeatKernel g o t ht x x).toLinearMap) := by
  have h := hasSum_oneFormHeatKernel_trace_comp g o t ht x
    (ContinuousLinearMap.id ℝ (TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ))
  rw [ContinuousLinearMap.id_comp] at h
  apply h.congr_fun
  intro i
  rw [oneFormHeatEvaluation_apply, smoothOneFormHeatSemigroup_eigenbasis]
  simp only [ContinuousLinearMap.id_apply, DifferentialForm.smul_apply,
    oneFormMetricData_inner_eq_metricExteriorInnerAt, metricExteriorInnerAt_smul_left]
  conv_rhs =>
    rw [metricExteriorInnerAt_symm, metricExteriorInnerAt_smul_left, metricExteriorInnerAt_symm]
  have hw : Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1)) * (t / 2)) ^ 2 =
      Real.exp (-oneFormHeatRate g i * t) := by
    rw [pow_two, ← Real.exp_add, oneFormHeatRate]
    congr 1
    ring
  rw [← hw]
  ring

/-- The diagonal fibre trace equals its spectral density. -/
theorem oneFormHeatKernel_trace_eq_tsum (t : ℝ) (ht : 0 < t) (x : M) :
    LinearMap.trace ℝ (TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ)
        (oneFormHeatKernel g o t ht x x).toLinearMap =
      ∑' i : OneFormHeatMode g, Real.exp (-oneFormHeatRate g i * t) *
        metricExteriorInnerAt g x (hodgeOneFormEigenform g o i x) (hodgeOneFormEigenform g o i x) :=
  (hasSum_oneFormHeatKernel_trace g o t ht x).tsum_eq.symm

/-- The diagonal fibre trace of the heat kernel is nonnegative. -/
theorem oneFormHeatKernel_trace_nonneg (t : ℝ) (ht : 0 < t) (x : M) :
    0 ≤ LinearMap.trace ℝ (TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ)
        (oneFormHeatKernel g o t ht x x).toLinearMap :=
  (hasSum_oneFormHeatKernel_trace g o t ht x).nonneg fun _ =>
    mul_nonneg (Real.exp_pos _).le (metricExteriorInnerAt_self_nonneg g x _)

include o in
/-- The heat weights `e^{-tνᵢ}` of the one-form spectrum are summable. -/
theorem summable_oneFormHeatRate_exp {t : ℝ} (ht : 0 < t) :
    Summable (fun i : OneFormHeatMode g => Real.exp (-oneFormHeatRate g i * t)) := by
  simpa only [oneFormHeatRate, neg_mul, mul_neg, mul_comm] using
    summable_oneFormHeat_weights g o ht

private theorem integral_traceTerm (t : ℝ) (i : OneFormHeatMode g) :
    (∫ x, Real.exp (-oneFormHeatRate g i * t) *
        metricExteriorInnerAt g x (hodgeOneFormEigenform g o i x) (hodgeOneFormEigenform g o i x)
        ∂riemannianVolumeMeasure (I := I) (M := M) g) =
      Real.exp (-oneFormHeatRate g i * t) := by
  rw [integral_const_mul]
  have h : metricFormL2Inner g (hodgeOneFormEigenform g o i) (hodgeOneFormEigenform g o i) = 1 := by
    simpa using metricFormL2Inner_hodgeOneFormEigenform g o i i
  unfold metricFormL2Inner at h
  rw [h, mul_one]

/-- **Global heat trace.** Integrating the diagonal fibre trace of the one-form heat kernel
over the closed manifold gives the spectral heat trace `Σᵢ e^{-tνᵢ}`. -/
theorem integral_oneFormHeatKernel_trace (t : ℝ) (ht : 0 < t) :
    (∫ x, LinearMap.trace ℝ (TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ)
        (oneFormHeatKernel g o t ht x x).toLinearMap
        ∂riemannianVolumeMeasure (I := I) (M := M) g) =
      ∑' i : OneFormHeatMode g, Real.exp (-oneFormHeatRate g i * t) := by
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hsum := summable_oneFormHeatRate_exp g o ht
  have hc := hsum.countable_support
  have hsupport : Function.support
      (fun i : OneFormHeatMode g => Real.exp (-oneFormHeatRate g i * t)) = Set.univ := by
    ext i
    simp only [Function.mem_support, Set.mem_univ]
    exact iff_true_intro (Real.exp_ne_zero _)
  rw [hsupport] at hc
  let : Countable (OneFormHeatMode g) := Set.countable_univ_iff.mp hc
  let F : OneFormHeatMode g → M → ℝ := fun i x => Real.exp (-oneFormHeatRate g i * t) *
    metricExteriorInnerAt g x (hodgeOneFormEigenform g o i x) (hodgeOneFormEigenform g o i x)
  have hint (i : OneFormHeatMode g) : Integrable (F i) (riemannianVolumeMeasure (I := I) (M := M) g) :=
    (integrable_metricExteriorInnerAt g _ _).const_mul _
  have hnorm : Summable (fun i : OneFormHeatMode g =>
      ∫ x, ‖F i x‖ ∂riemannianVolumeMeasure (I := I) (M := M) g) := by
    refine hsum.congr fun i => ?_
    rw [← integral_traceTerm g o t i]
    apply integral_congr_ae
    filter_upwards with x
    exact (Real.norm_of_nonneg
      (mul_nonneg (Real.exp_pos _).le (metricExteriorInnerAt_self_nonneg g x _))).symm
  have hpt : (fun x => LinearMap.trace ℝ (TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ)
      (oneFormHeatKernel g o t ht x x).toLinearMap) = fun x => ∑' i, F i x := by
    funext x
    exact oneFormHeatKernel_trace_eq_tsum g o t ht x
  rw [hpt, ← integral_tsum_of_summable_integral_norm hint hnorm]
  exact tsum_congr (integral_traceTerm g o t)

end OneFormHeatTrace

end IndexTheory
