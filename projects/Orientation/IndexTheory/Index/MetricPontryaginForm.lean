import IndexTheory.Index.MovingFrames4
import DifferentialGeometry.Geometry.Curvature.QuadraticTensor
import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import DifferentialGeometry.Tensor.Alternating.Section
import DifferentialGeometry.Geometry.Curvature.Algebraic.TensorMetric

/-!
# Intrinsic metric Pontryagin four-form

The normalized alternatization used by the upstream smooth tensor API differs
from the raw alternating sum in the exterior product. The factor six in degree
`2 + 2` is proved explicitly before constructing the invariant polynomial.
-/

namespace IndexTheory.Index

noncomputable section
open scoped ContDiff BigOperators

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The degree `2 + 2` normalization relating the actual exterior product to
the upstream normalized alternatization, not a convention assumption. -/
theorem twoForm_wedge_eq_six_alternatization
    (α β : V [⋀^Fin 2]→L[ℝ] ℝ) :
    ContinuousAlternatingMap.wedgeProduct α β (ContinuousLinearMap.mul ℝ ℝ) =
      (6 : ℝ) • ContinuousMultilinearMap.alternatizationCLM
        (ContinuousAlternatingMap.tensorProductMap α β (ContinuousLinearMap.mul ℝ ℝ)) := by
  ext v
  have h := ContinuousAlternatingMap.wedge_product_eq_alternatization
    α β (ContinuousLinearMap.mul ℝ ℝ) v
  simp only [ContinuousAlternatingMap.smul_apply]
  rw [h]
  simp only [ContinuousMultilinearMap.alternatizationCLM, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk, ContinuousAlternatingMap.smul_apply,
    ContinuousMultilinearMap.alternatization_apply_apply,
    MultilinearMap.alternatization_apply]
  norm_num [Fintype.card_perm, Nat.factorial, Function.comp_def]
  ring

/-- The four-tensor whose value is the matrix trace of two curvature values.
Alternatization turns this tensor into the exterior trace polynomial. -/
def curvatureTraceTensor {n : Type*} [Fintype n]
    (Ω : Matrix n n (V [⋀^Fin 2]→L[ℝ] ℝ)) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 4 => V) ℝ :=
  ∑ i, ∑ j, ContinuousAlternatingMap.tensorProductMap (Ω i j) (Ω j i)
    (ContinuousLinearMap.mul ℝ ℝ)

/-- Evaluation of the trace tensor in its four ordered arguments. -/
theorem curvatureTraceTensor_apply {n : Type*} [Fintype n]
    (Ω : Matrix n n (V [⋀^Fin 2]→L[ℝ] ℝ)) (v : Fin 4 → V) :
    curvatureTraceTensor Ω v = ∑ i, ∑ j,
      Ω i j ![v 0, v 1] * Ω j i ![v 2, v 3] := by
  classical
  simp only [curvatureTraceTensor, sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change Ω i j (v ∘ Fin.castAdd 2) * Ω j i (v ∘ Fin.natAdd 2) = _
  congr 2 <;> funext k <;> fin_cases k <;> rfl

/-- The trace exterior polynomial equals six times normalized alternatization.
This includes the trace sum, so it applies directly to curvature matrices. -/
theorem curvatureTraceWedge_eq_six_alternatization {n : Type*} [Fintype n]
    (Ω : Matrix n n (V [⋀^Fin 2]→L[ℝ] ℝ)) :
    (∑ i, ∑ j, ContinuousAlternatingMap.wedgeProduct (Ω i j) (Ω j i)
      (ContinuousLinearMap.mul ℝ ℝ)) =
        (6 : ℝ) • ContinuousMultilinearMap.alternatizationCLM (curvatureTraceTensor Ω) := by
  simp only [curvatureTraceTensor, map_sum, Finset.smul_sum,
    twoForm_wedge_eq_six_alternatization]

/-- The exact Chern--Weil coefficient after using normalized alternatization. -/
theorem pontryaginPolynomial_eq_alternatization {n : Type*} [Fintype n]
    (Ω : Matrix n n (V [⋀^Fin 2]→L[ℝ] ℝ)) :
    (-(1 / (8 * Real.pi ^ 2))) •
      (∑ i, ∑ j, ContinuousAlternatingMap.wedgeProduct (Ω i j) (Ω j i)
        (ContinuousLinearMap.mul ℝ ℝ)) =
      (-(3 / (4 * Real.pi ^ 2))) •
        ContinuousMultilinearMap.alternatizationCLM (curvatureTraceTensor Ω) := by
  rw [curvatureTraceWedge_eq_six_alternatization, smul_smul]
  congr 1
  ring

section Metric

open Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor.RSTensor
open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Slot order for `tr(R(X,Y) R(Z,T))` under the upstream convention
`Rm(X,Y,Z,W) = g(W, R(X,Y)Z)`. -/
def curvatureTracePermutation : Equiv.Perm (Fin 8) :=
  Equiv.ofBijective ![4, 5, 0, 2, 6, 7, 3, 1] (by decide)

/-- The actual smooth four-tensor obtained by contracting the square of the
Levi-Civita curvature. Its construction is intrinsic and needs no frame. -/
def metricCurvatureTraceTensor (g : SmoothRiemannianMetric I M) :
    Tensor0SField (I := I) (M := M) ∞ 4 :=
  curvatureQuadraticPairing g curvatureTracePermutation (metricRm04 g) (metricRm04 g)

/-- The first Pontryagin differential form produced from a smooth Riemannian
metric. Smoothness is part of the upstream bundled section, obtained from
metric contraction and normalized alternatization. Identification with the
topological Pontryagin class and closedness are separate statements. -/
def metricPontryaginFourForm (g : SmoothRiemannianMetric I M) :
    DifferentialForm I M 4 :=
  (-(3 / (4 * Real.pi ^ 2))) •
    MultilinearSection.alternatization (metricCurvatureTraceTensor g)

/-- Pointwise evaluation of the intrinsic trace tensor in any basis, using
its actual inverse metric. The remaining four arguments are arbitrary vectors.
-/
theorem metricCurvatureTraceTensor_apply_inBasis {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx ℝ (TangentSpace I x)) (gInv : Idx → Idx → ℝ)
    (hinv : MetricInverseInBasis g x basis gInv) (v : Fin 4 → TangentSpace I x) :
    metricCurvatureTraceTensor g x v =
      ∑ f : Idx, ∑ r : Idx, ∑ e : Idx, ∑ q : Idx,
        gInv f r * gInv e q *
          metricRm04StandardAt g x (v 0) (v 1) (basis e) (basis f) *
          metricRm04StandardAt g x (v 2) (v 3) (basis r) (basis q) := by
  classical
  unfold metricCurvatureTraceTensor curvatureQuadraticPairing
  rw [metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis gInv hinv]
  unfold metricTrace0S2InBasis
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun r _ => ?_
  rw [metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis gInv hinv]
  unfold metricTrace0S2InBasis
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  change gInv f r * (gInv e q *
    Tensor0SSpace.eval
      ((tensor0SFieldProduct ∞ (metricRm04 g) (metricRm04 g) x).domDomCongr
        curvatureTracePermutation)
      (metricTraceInput (I := I) (basis e) (basis q)
        (metricTraceInput (I := I) (basis f) (basis r) v))) = _
  have hroute :
      Tensor0SSpace.eval
        ((tensor0SFieldProduct ∞ (metricRm04 g) (metricRm04 g) x).domDomCongr
          curvatureTracePermutation)
        (metricTraceInput (I := I) (basis e) (basis q)
          (metricTraceInput (I := I) (basis f) (basis r) v)) =
      Tensor0SSpace.eval (tensor0SFieldProduct ∞ (metricRm04 g) (metricRm04 g) x)
        (fun i => metricTraceInput (I := I) (basis e) (basis q)
          (metricTraceInput (I := I) (basis f) (basis r) v)
          (curvatureTracePermutation i)) :=
    Tensor0SSpace.domDomCongr_apply (I := I) curvatureTracePermutation _ _
  rw [hroute, tensor0SField_product_eval]
  have hA :
      (fun i : Fin 8 =>
        metricTraceInput (I := I) (basis e) (basis q)
          (metricTraceInput (I := I) (basis f) (basis r) v)
          (curvatureTracePermutation i)) ∘ Fin.castAdd 4 =
        ![v 0, v 1, basis e, basis f] := by
    funext p
    fin_cases p <;>
      simp [curvatureTracePermutation, Equiv.ofBijective, Fin.castAdd,
        Fin.castLE, metricTraceInput_apply]
  have hB :
      (fun i : Fin 8 =>
        metricTraceInput (I := I) (basis e) (basis q)
          (metricTraceInput (I := I) (basis f) (basis r) v)
          (curvatureTracePermutation i)) ∘ Fin.natAdd 4 =
        ![v 2, v 3, basis r, basis q] := by
    funext p
    fin_cases p <;>
      simp [curvatureTracePermutation, Equiv.ofBijective, Fin.natAdd,
        metricTraceInput_apply]
  rw [hA, hB]
  have hvec (X Y Z W : TangentSpace I x) :
      vec4 (I := I) X Y Z W = ![X, Y, Z, W] := by
    funext i
    fin_cases i <;> simp [vec4]
  simp only [metricRm04_apply, metricRm04StandardAt_apply, Tensor0SSpace.eval_eq, hvec]
  ring

/-- An actual scalar curvature two-form, with the final two Riemann tensor
slots fixed. The input skewness is proved by the Levi-Civita curvature API. -/
def metricCurvatureTwoFormAt (g : SmoothRiemannianMetric I M) (x : M)
    (Z W : TangentSpace I x) : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ := by
  let A := metricRm04StandardAt g x
  have hA : IsAlgCurvForm A := (metricAlgebraicCurvatureTensorAt g x).property
  exact
    { toFun := fun v => A (v 0) (v 1) Z W
      map_update_add' v i a b := by
        fin_cases i
        · simpa using hA.add_left a b (v 1) Z W
        · simpa using hA.add_two (v 0) a b Z W
      map_update_smul' v i c a := by
        fin_cases i
        · simpa using hA.smul_left c a (v 1) Z W
        · have h : A (v 0) (c • a) Z W = c • A (v 0) a Z W := by
            rw [hA.anti_first, hA.smul_left, hA.anti_first a]
            simp only [smul_eq_mul, mul_neg, neg_neg]
          simpa using h
      map_eq_zero_of_eq' v i j hv hij := by
        fin_cases i <;> fin_cases j
        · exact False.elim (hij rfl)
        · change v 0 = v 1 at hv
          rw [hv]
          have h := hA.anti_first (v 1) (v 1) Z W
          linarith
        · change v 1 = v 0 at hv
          rw [hv]
          have h := hA.anti_first (v 0) (v 0) Z W
          linarith
        · exact False.elim (hij rfl)
      cont := by
        change Continuous (fun v : Fin 2 → TangentSpace I x =>
          metricRm04At g x (vec4 (v 0) (v 1) Z W))
        apply (metricRm04At g x).cont.comp
        apply continuous_pi
        intro i
        fin_cases i <;> simp [vec4] <;> fun_prop }

@[simp] theorem metricCurvatureTwoFormAt_apply (g : SmoothRiemannianMetric I M) (x : M)
    (Z W : TangentSpace I x) (v : Fin 2 → TangentSpace I x) :
    metricCurvatureTwoFormAt g x Z W v = metricRm04StandardAt g x (v 0) (v 1) Z W := rfl

/-- Curvature matrix of two-forms in a pointwise metric basis, with row `i`
and column `j` recording `g(eᵢ,R(X,Y)eⱼ)`. -/
def metricCurvatureTwoFormMatrixAt {Idx : Type*}
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx ℝ (TangentSpace I x)) :
    Matrix Idx Idx (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  fun i j => metricCurvatureTwoFormAt g x (basis j) (basis i)

/-- The intrinsic contraction is exactly the curvature-matrix trace tensor
in every orthonormal basis, as an equality of actual continuous four-tensors. -/
theorem metricCurvatureTraceTensor_eq_traceTensor {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx ℝ (TangentSpace I x))
    (horth : ∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0) :
    (metricCurvatureTraceTensor g x :
      ContinuousMultilinearMap ℝ (fun _ : Fin 4 => TangentSpace I x) ℝ) =
        curvatureTraceTensor (metricCurvatureTwoFormMatrixAt g basis) := by
  have hinv : MetricInverseInBasis g x basis (fun i j => if i = j then 1 else 0) := by
    intro i j
    constructor <;> simp [horth]
  apply ContinuousMultilinearMap.ext
  intro v
  rw [curvatureTraceTensor_apply]
  change (metricCurvatureTraceTensor g x) v = _
  rw [metricCurvatureTraceTensor_apply_inBasis g basis _ hinv]
  simp [metricCurvatureTwoFormMatrixAt]

/-- The global smooth metric form evaluates to the standard Cartan polynomial
in each orthonormal basis. All curvature entries come from the Levi-Civita
connection; no frame-invariance or smoothness conclusion is assumed. -/
theorem metricPontryaginFourForm_eq_curvaturePolynomial {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx ℝ (TangentSpace I x))
    (horth : ∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0) :
    metricPontryaginFourForm g x =
      (-(1 / (8 * Real.pi ^ 2))) •
        (∑ i, ∑ j, ContinuousAlternatingMap.wedgeProduct
          (metricCurvatureTwoFormMatrixAt g basis i j)
          (metricCurvatureTwoFormMatrixAt g basis j i) (ContinuousLinearMap.mul ℝ ℝ)) := by
  change (-(3 / (4 * Real.pi ^ 2))) •
    ContinuousMultilinearMap.alternatizationCLM (metricCurvatureTraceTensor g x) = _
  rw [metricCurvatureTraceTensor_eq_traceTensor g basis horth]
  exact (pontryaginPolynomial_eq_alternatization _).symm

omit [CompleteSpace E] [T2Space M] in
/-- On a four-dimensional manifold every five-form vanishes. This is the
finite-dimensional reason that the actual top-degree exterior derivative
below is zero. -/
theorem differentialFiveForm_eq_zero_of_finrank_four
    (hdim : Module.finrank ℝ E = 4) (α : DifferentialForm I M 5) : α = 0 := by
  apply ContMDiffSection.ext
  intro x
  apply ContinuousAlternatingMap.ext
  intro v
  change (α x).toAlternatingMap v = 0
  apply AlternatingMap.map_linearDependent
  intro hv
  have hcard := hv.fintype_card_le_finrank
  have htan : Module.finrank ℝ (TangentSpace I x) = 4 :=
    (DifferentialGeometry.tangentSpaceModelContinuousLinearEquiv
      (I := I) x).toLinearEquiv.finrank_eq.trans hdim
  simp [htan] at hcard

/-- The constructed metric Pontryagin four-form is closed in dimension four.
This top-degree argument does not assert the general-dimensional Bianchi or
Chern--Weil closedness theorem. -/
theorem metricPontryaginFourForm_closed [BoundarylessManifold I M]
    (hdim : Module.finrank ℝ E = 4) (g : SmoothRiemannianMetric I M) :
    DifferentialForm.exteriorDerivative (metricPontryaginFourForm g) = 0 :=
  differentialFiveForm_eq_zero_of_finrank_four hdim _

end Metric

end
end IndexTheory.Index
