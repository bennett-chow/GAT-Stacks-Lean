import Continuation.SignatureGeometricHeatKernel.Kernel
import Continuation.SignatureGeometricHeatTrace.HeatModes
import Continuation.SignatureStarEndomorphism.Endomorphism
import Mathlib.Analysis.InnerProductSpace.Trace

/-! # The actual diagonal star trace of the two-form heat kernel -/
noncomputable section
open Bundle Manifold DifferentialGeometry Module.End
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace

namespace IndexTheory.Analysis
variable {ι : Type*} [Fintype ι]
local notation "Eucl[" t "]" => EuclideanSpace ℝ t
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Eucl[ι] H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [BoundarylessManifold I M] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) := tangentSpaceNormedSpace x
private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite

private abbrev Mode (g : SmoothRiemannianMetric I M) :=
  Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
    Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))

private theorem hasSum_finite_evaluation_trace {X Y J : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (h : HilbertBasis J ℝ X) (A : X → Y) (B : Y → X) (K T : Y →ₗ[ℝ] Y)
    (hB : ∀ v f, inner ℝ (B v) f = inner ℝ v (A f))
    (hK : ∀ v w, inner ℝ (K v) w = inner ℝ (B v) (B w)) :
    HasSum (fun i => inner ℝ (T (A (h i))) (A (h i))) (LinearMap.trace ℝ Y (T.comp K)) := by
  classical
  let b := stdOrthonormalBasis ℝ Y
  have hp (j : Fin (Module.finrank ℝ Y)) := h.hasSum_inner_mul_inner (B (T (b j))) (B (b j))
  have hs := hasSum_sum (s := Finset.univ) (fun j _ => hp j)
  have hv : (∑ j, inner ℝ (B (T (b j))) (B (b j))) = LinearMap.trace ℝ Y (T.comp K) := by
    change _ = LinearMap.trace ℝ Y (T * K)
    rw [LinearMap.trace_mul_comm, LinearMap.trace_eq_sum_inner _ b]
    exact Finset.sum_congr rfl fun j _ =>
      ((hK (T (b j)) (b j)).symm.trans (real_inner_comm _ _))
  rw [hv] at hs
  apply hs.congr_fun
  intro i
  let v := A (h i)
  have he : (∑ j, inner ℝ (b j) v • b j) = v := b.sum_repr' v
  calc
    _ = inner ℝ (T (∑ j, inner ℝ (b j) v • b j)) v := by rw [he]
    _ = ∑ j, inner ℝ (b j) v * inner ℝ (T (b j)) v := by
      simp only [map_sum, map_smul, sum_inner, real_inner_smul_left]
    _ = _ := Finset.sum_congr rfl fun j _ => by
      rw [← real_inner_comm (h i) (B (b j)), hB, hB, mul_comm]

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
  exact hasSum_finite_evaluation_trace (twoFormCurvatureShiftedResolventEigenbasis g)
    (twoFormHeatEvaluation g o (t / 2) (half_pos ht) x)
    (twoFormHeatEvaluationAdjoint g o (t / 2) (half_pos ht) x)
    (twoFormHeatKernel g o t ht x x).toLinearMap T.toLinearMap
    (twoFormHeatEvaluationAdjoint_inner g o (t / 2) (half_pos ht) x)
    (twoFormHeatKernel_inner g o t ht x x)

omit [CompactSpace M] [BoundarylessManifold I M] [T2Space M] in
private theorem fiber_inner_exterior (x : M)
    (v w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (twoFormMetricData g x).inner v w = 2 * metricExteriorInnerAt g x v w := by
  rw [twoFormMetricData_inner]
  simpa only [twoFormTensorAt, Nat.factorial_two, Nat.cast_ofNat] using
    inner0S_eq_factorial_mul_metricExteriorInnerAt g x v w

omit [CompactSpace M] [BoundarylessManifold I M] in
private theorem metric_star_smul_energy (x : M) (α : DifferentialForm I M 2) (r : ℝ) :
    (twoFormMetricData g x).inner (metricHodgeStarTwoFormEndomorphism g o x (r • α x)) (r • α x) =
      (2 * r ^ 2) * metricExteriorInnerAt g x (metricHodgeStarTwoForm g o α x) (α x) := by
  rw [map_smul, metricHodgeStarTwoFormEndomorphism_apply_section, fiber_inner_exterior,
    metricExteriorInnerAt_smul_left, metricExteriorInnerAt_symm g x _ (r • α x),
    metricExteriorInnerAt_smul_left, metricExteriorInnerAt_symm g x (α x)]
  ring

private theorem heat_half_weight_sq (r t : ℝ) :
    Real.exp (-r * (t / 2)) ^ 2 = Real.exp (-r * t) := by
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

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
  let r := (i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)
  let α := hodgeTwoFormEigenform g o i
  let v := twoFormHeatEvaluation g o (t / 2) (half_pos ht) x
    (twoFormCurvatureShiftedResolventEigenbasis g i)
  have hv : v = Real.exp (-r * (t / 2)) • α x :=
    (twoFormHeatEvaluation_apply g o _ _ x _).trans
      (congrArg (fun β : DifferentialForm I M 2 => β x)
        (smoothTwoFormHeatSemigroup_eigenbasis g o (half_pos ht) i))
  let Q := fun z => (twoFormMetricData g x).inner (metricHodgeStarTwoFormEndomorphism g o x z) z
  have he := (congrArg Q hv).trans (metric_star_smul_energy g o x α (Real.exp (-r * (t / 2))))
  let c := metricExteriorInnerAt g x (metricHodgeStarTwoForm g o α x) (α x)
  exact (congrArg (fun m => (2 * m) * c) (heat_half_weight_sq r t)).symm.trans he.symm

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
