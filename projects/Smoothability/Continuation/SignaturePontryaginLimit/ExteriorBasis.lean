import Continuation.SignatureFiniteParametrix.Diagonal
import Continuation.SignatureExteriorEnergy.Integrated
import Continuation.SignatureStarEndomorphism.Laws

/-! The ordered two-form metric and the trace in the six elementary covectors. -/
noncomputable section
open Bundle Manifold Filter DifferentialGeometry ContinuousAlternatingMap
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators RealInnerProductSpace Topology

namespace IndexTheory
open CurvatureCoordinates4 Analysis

theorem pairLeft_ne_pairRight : ∀ i : Fin 6, pairLeft i ≠ pairRight i := by decide

theorem trace_twoForm_eq_sum {V : Type*} [NormedAddCommGroup V]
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

private theorem sum_fin_two_arrow {α : Type*} [Fintype α] (f : (Fin 2 → α) → ℝ) :
    ∑ j : Fin 2 → α, f j = ∑ m : α, ∑ n : α, f ![m, n] :=
  (Equiv.sum_comp (finTwoArrowEquiv α).symm f).symm.trans (Fintype.sum_prod_type _)

private def pairDelta (p : Fin 6) (m n : Fin 4) : ℝ :=
  (if pairLeft p = m then 1 else 0) * (if pairRight p = n then 1 else 0) -
    (if pairLeft p = n then 1 else 0) * (if pairRight p = m then 1 else 0)

private theorem sum_pairDelta_mul_self (p : Fin 6) :
    ∑ m : Fin 4, ∑ n : Fin 4, pairDelta p m n * pairDelta p m n = 2 := by
  fin_cases p <;> norm_num [pairDelta, Fin.sum_univ_four, pairLeft, pairRight]



private theorem elementaryCovector_pair_apply_basis {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (b : Module.Basis (Fin 4) ℝ V)
    (p : Fin 6) (i j : Fin 4) :
    elementaryCovector b.cDualBasis ![pairLeft p, pairRight p] ![b i, b j] =
      pairDelta p i j := by
  rw [elementaryCovector_apply]
  change Matrix.det !![b.cDualBasis (pairLeft p) (b i), b.cDualBasis (pairLeft p) (b j);
    b.cDualBasis (pairRight p) (b i), b.cDualBasis (pairRight p) (b j)] = _
  rw [Matrix.det_fin_two]
  change b.cDualBasis (pairLeft p) (b i) * b.cDualBasis (pairRight p) (b j) -
    b.cDualBasis (pairLeft p) (b j) * b.cDualBasis (pairRight p) (b i) = _
  simp only [b.cDualBasis_apply_self]
  rfl

private theorem sum_elementaryCovector_pair_mul_self {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (b : Module.Basis (Fin 4) ℝ V) (p : Fin 6) :
    ∑ j : Fin 2 → Fin 4,
      elementaryCovector b.cDualBasis ![pairLeft p, pairRight p] (fun i => b (j i)) *
        elementaryCovector b.cDualBasis ![pairLeft p, pairRight p] (fun i => b (j i)) = 2 := by
  have h (j : Fin 2 → Fin 4) :
      elementaryCovector b.cDualBasis ![pairLeft p, pairRight p] (fun i => b (j i)) =
        pairDelta p (j 0) (j 1) := by
    have hv : (fun i => b (j i)) = ![b (j 0), b (j 1)] := by
      funext i
      fin_cases i <;> rfl
    rw [hv, elementaryCovector_pair_apply_basis]
  have hsum : ∑ j : Fin 2 → Fin 4,
      elementaryCovector b.cDualBasis ![pairLeft p, pairRight p] (fun i => b (j i)) *
        elementaryCovector b.cDualBasis ![pairLeft p, pairRight p] (fun i => b (j i)) =
      ∑ j : Fin 2 → Fin 4, pairDelta p (j 0) (j 1) * pairDelta p (j 0) (j 1) :=
    Finset.sum_congr rfl fun j _ => by rw [h j]
  rw [hsum]
  exact (sum_fin_two_arrow fun j : Fin 2 → Fin 4 =>
    pairDelta p (j 0) (j 1) * pairDelta p (j 0) (j 1)).trans (sum_pairDelta_mul_self p)

section Fibre
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) := tangentSpaceNormedSpace x

omit [T2Space M] in
theorem ordered_twoForm_inner_exterior (g : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (twoFormMetricData g x).inner v w = 2 * metricExteriorInnerAt g x v w := by
  rw [twoFormMetricData_inner]
  simpa only [twoFormTensorAt, Nat.factorial_two, Nat.cast_ofNat] using
    inner0S_eq_factorial_mul_metricExteriorInnerAt g x v w

omit [T2Space M] in
/-- Each of the six basis two-covectors of an orthonormal tangent basis has
tensor fibre norm squared two (its exterior norm squared is one). -/
theorem twoFormMetricData_inner_elementaryCovector_pair
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) (p : Fin 6) :
    (twoFormMetricData g x).inner
      (elementaryCovector b.cDualBasis ![pairLeft p, pairRight p])
      (elementaryCovector b.cDualBasis ![pairLeft p, pairRight p]) = 2 := by
  have h := (factorial_mul_metricExteriorInnerAt g x b hb _ _).trans
    (sum_elementaryCovector_pair_mul_self b p)
  rw [show (Nat.factorial 2 : ℝ) = 2 by norm_num] at h
  rw [ordered_twoForm_inner_exterior]
  exact h

end Fibre

end IndexTheory
