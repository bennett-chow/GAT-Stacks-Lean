import Continuation.SignatureTwoFormCoordinates.All
import Continuation.SignatureAlternatingHessian.SlotAction
import Continuation.SignatureStarEndomorphism.All

/-! # The curvature-square contraction of the radial two-form connection -/
noncomputable section
open scoped Manifold ContDiff BigOperators
open Manifold DifferentialGeometry ContinuousAlternatingMap
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace IndexTheory
open CurvatureCoordinates4

private theorem trace_twoForm_eq_sum {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V]
    (b : Module.Basis (Fin 4) ℝ V)
    (A : (V [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] V [⋀^Fin 2]→L[ℝ] ℝ) :
    LinearMap.trace ℝ _ A = ∑ i : Fin 6,
      A (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i])
        ![b (pairLeft i), b (pairRight i)] := by
  let : FiniteDimensional ℝ (V [⋀^Fin 2]→L[ℝ] ℝ) :=
    (elementaryCovectorBasis (k := 2) b).finiteDimensional_of_finite
  let ev (i : Fin 6) : (V [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun a => a ![b (pairLeft i), b (pairRight i)]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have heq : A = ∑ i : Fin 6, (ev i).smulRight
      (A (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i])) := by
    apply LinearMap.ext
    intro a
    have h := congrArg A (twoFormOfCoordinates_coordinates b a)
    simpa only [twoFormOfCoordinates, _root_.map_sum, _root_.map_smul,
      LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.coe_mk, AddHom.coe_mk, ev,
        twoFormCoordinates] using h.symm
  have ht := congrArg (LinearMap.trace ℝ (V [⋀^Fin 2]→L[ℝ] ℝ)) heq
  simp only [_root_.map_sum, LinearMap.trace_smulRight] at ht
  exact ht

private theorem trace_twoForm_slot_action {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V]
    (b : Module.Basis (Fin 4) ℝ V)
    (S A : Module.End ℝ (V [⋀^Fin 2]→L[ℝ] ℝ)) (R : V → V)
    (hA : ∀ (a : V [⋀^Fin 2]→L[ℝ] ℝ) (u : Fin 2 → V),
      A a u = -∑ j : Fin 2, a (Function.update u j (R (u j)))) :
    -∑ i : Fin 6, ∑ j : Fin 2, S
      (A (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]))
      (Function.update (fun j => b (![pairLeft i, pairRight i] j)) j
        (R (b (![pairLeft i, pairRight i] j)))) =
    LinearMap.trace ℝ (V [⋀^Fin 2]→L[ℝ] ℝ) (S.comp (A.comp A)) := by
  have heval (i : Fin 6) :
      A (S (A (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i])))
        ![b (pairLeft i), b (pairRight i)] =
      -∑ j : Fin 2, S (A (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]))
        (Function.update (fun j => b (![pairLeft i, pairRight i] j)) j
          (R (b (![pairLeft i, pairRight i] j)))) := by
    have hv : (fun j : Fin 2 => b (![pairLeft i, pairRight i] j)) =
        ![b (pairLeft i), b (pairRight i)] := by
      funext j
      fin_cases j <;> rfl
    rw [← hv]
    exact hA _ _
  have ht := trace_twoForm_eq_sum b (A.comp (S.comp A))
  change LinearMap.trace ℝ _ (A.comp (S.comp A)) =
    ∑ i : Fin 6, A (S (A (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i])))
      ![b (pairLeft i), b (pairRight i)] at ht
  rw [← Finset.sum_neg_distrib]
  change (∑ i : Fin 6, -∑ j : Fin 2, S
      (A (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]))
      (Function.update (fun j => b (![pairLeft i, pairRight i] j)) j
        (R (b (![pairLeft i, pairRight i] j))))) = _
  rw [← Finset.sum_congr rfl (fun i _ => heval i), ← ht]
  change LinearMap.trace ℝ _ (A * (S * A)) = LinearMap.trace ℝ _ ((S * A) * A)
  exact LinearMap.trace_mul_comm ℝ A (S * A)


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x

private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (elementaryCovectorBasis (k := 2) (Module.finBasis ℝ E)).finiteDimensional_of_finite

/-- The two retained tangent-slot contractions give the trace of the square of
the actual induced curvature operator. The sum is in an arbitrary tangent basis. -/
theorem metricHodgeStar_twoForm_curvature_slot_trace
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I p)) (X Y : TangentSpace I p) :
    -∑ i : Fin 6, ∑ j : Fin 2, metricHodgeStarTwoFormEndomorphism g o p
      (riemannOp ((LeviCivita g).alternating 2) p X Y
        (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]))
      (Function.update (fun j => b (![pairLeft i, pairRight i] j)) j
        (riemannOp (LeviCivita g) p X Y (b (![pairLeft i, pairRight i] j)))) =
    LinearMap.trace ℝ (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
      ((metricHodgeStarTwoFormEndomorphism g o p).toLinearMap.comp
        ((riemannOp ((LeviCivita g).alternating 2) p X Y).toLinearMap.comp
          (riemannOp ((LeviCivita g).alternating 2) p X Y).toLinearMap)) := by
  exact trace_twoForm_slot_action b
    (metricHodgeStarTwoFormEndomorphism g o p).toLinearMap
    (riemannOp ((LeviCivita g).alternating 2) p X Y).toLinearMap
    (riemannOp (LeviCivita g) p X Y)
    (fun a u => riemannOp_alternating_apply g 2 p X Y a u)

end IndexTheory
