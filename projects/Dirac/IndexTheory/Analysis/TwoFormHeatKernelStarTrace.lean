import IndexTheory.Analysis.TwoFormHeatKernel
import IndexTheory.Analysis.SmoothTwoFormEigenbasis
import IndexTheory.Geometry.MetricHodgeStarEndomorphism
import Mathlib.Analysis.InnerProductSpace.Trace

/-! # The actual diagonal star trace of the two-form heat kernel -/
noncomputable section
open Bundle Manifold DifferentialGeometry Module.End
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite

private abbrev Mode (g : SmoothRiemannianMetric I M) :=
  Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
    Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))

private theorem fiber_hasSum_trace (t : ℝ) (ht : 0 < t) (x : M)
    (T : (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ]
      (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)) :
    HasSum (fun i : Mode g => (twoFormMetricData g x).inner
      (T (twoFormHeatEvaluation g o (t / 2) (half_pos ht) x
        (twoFormCurvatureShiftedResolventEigenbasis g i)))
      (twoFormHeatEvaluation g o (t / 2) (half_pos ht) x
        (twoFormCurvatureShiftedResolventEigenbasis g i)))
      (LinearMap.trace ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
        (T.comp (twoFormHeatKernel g o t ht x x)).toLinearMap) := by
  classical
  let F := TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ
  let D := twoFormMetricData g x
  let : NormedAddCommGroup F := D.toNormedAddCommGroupOfTopology
  let : SeminormedAddCommGroup F := D.toNormedAddCommGroupOfTopology.toSeminormedAddCommGroup
  let : InnerProductSpace ℝ F := D.toInnerProductSpaceOfTopology
  let b := stdOrthonormalBasis ℝ F
  let h := twoFormCurvatureShiftedResolventEigenbasis g
  let A := twoFormHeatEvaluation g o (t / 2) (half_pos ht) x
  let B := twoFormHeatEvaluationAdjoint g o (t / 2) (half_pos ht) x
  have hp (j : Fin (Module.finrank ℝ F)) :=
    h.hasSum_inner_mul_inner (B (T (b j))) (B (b j))
  have hs := hasSum_sum (s := Finset.univ) (fun j _ => hp j)
  have hvalue : (∑ j, ⟪B (T (b j)), B (b j)⟫_ℝ) =
      LinearMap.trace ℝ F (T.comp (twoFormHeatKernel g o t ht x x)).toLinearMap := by
    change _ = LinearMap.trace ℝ F
      (T.toLinearMap * (twoFormHeatKernel g o t ht x x).toLinearMap)
    rw [LinearMap.trace_mul_comm, LinearMap.trace_eq_sum_inner _ b]
    apply Finset.sum_congr rfl
    intro j _
    change _ = D.inner (b j) (twoFormHeatKernel g o t ht x x (T (b j)))
    rw [D.inner_comm, twoFormHeatKernel_inner]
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
      simp only [B, A, D, twoFormHeatEvaluationAdjoint_inner]

omit [CompactSpace M] [I.Boundaryless] [T2Space M] in
private theorem fiber_inner_exterior (x : M)
    (v w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (twoFormMetricData g x).inner v w = 2 * metricExteriorInnerAt g x v w := by
  rw [twoFormMetricData_inner]
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  erw [inner0S_identity_eq_sum g x 2 b (metricInverseInBasis_of_orthonormal g b hb)]
  change (∑ j : Fin 2 → Fin (Module.finrank ℝ (TangentSpace I x)),
    v (fun i => b (j i)) * w (fun i => b (j i))) = _
  simpa only [show (Nat.factorial 2 : ℝ) = 2 by norm_num] using
    (factorial_mul_metricExteriorInnerAt g x b hb v w).symm

/-- The full smooth eigenbasis series converges to the finite fiber trace of
star composed with the actual diagonal heat kernel. -/
theorem hasSum_twoFormHeatKernel_starTrace (t : ℝ) (ht : 0 < t) (x : M) :
    HasSum (fun i : Mode g =>
      2 * Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t) *
        metricExteriorInnerAt g x
          (metricHodgeStarTwoForm g o (hodgeTwoFormEigenform g o i) x)
          (hodgeTwoFormEigenform g o i x))
      (LinearMap.trace ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
        ((metricHodgeStarTwoFormEndomorphism g o x).comp
          (twoFormHeatKernel g o t ht x x)).toLinearMap) := by
  apply (fiber_hasSum_trace g o t ht x (metricHodgeStarTwoFormEndomorphism g o x)).congr_fun
  intro i
  rw [twoFormHeatEvaluation_apply, smoothTwoFormHeatSemigroup_eigenbasis]
  simp only [DifferentialForm.smul_apply, map_smul, fiber_inner_exterior,
    metricExteriorInnerAt_smul_left, metricHodgeStarTwoFormEndomorphism_apply_section]
  conv_rhs =>
    rw [metricExteriorInnerAt_symm, metricExteriorInnerAt_smul_left, metricExteriorInnerAt_symm]
  have hw : Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * (t / 2)) ^ 2 =
      Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [← hw]
  ring

/-- The actual diagonal star trace equals the convergent smooth spectral density. -/
theorem twoFormHeatKernel_starTrace_eq_tsum (t : ℝ) (ht : 0 < t) (x : M) :
    LinearMap.trace ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
      ((metricHodgeStarTwoFormEndomorphism g o x).comp
        (twoFormHeatKernel g o t ht x x)).toLinearMap =
      ∑' i : Mode g,
        2 * Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t) *
          metricExteriorInnerAt g x
            (metricHodgeStarTwoForm g o (hodgeTwoFormEigenform g o i) x)
            (hodgeTwoFormEigenform g o i x) :=
  (hasSum_twoFormHeatKernel_starTrace g o t ht x).tsum_eq.symm

end IndexTheory.Analysis
