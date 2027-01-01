/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/


import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.RadialDerivative

/-! # Fixed-basis formula for the Lichnerowicz heat operator

The finite coordinate expression allows a varying sequence of metrics to be
tested on one fixed tangent basis. Only the inverse Gram matrix, tensor values,
two covariant derivatives, and curvature components enter.
-/

noncomputable section
open Bundle Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.CheegerGromovCompactness
namespace BryantLaw
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]
local notation "Two" => Tensor0SField (I := I) (M := M) (n := ∞) 2

private def middlePerm : Equiv.Perm (Fin 4) where
  toFun := ![0, 2, 3, 1]
  invFun := ![0, 3, 1, 2]
  left_inv := by decide
  right_inv := by decide

private def midRm (g : SmoothRiemannianMetric I M) (x : M) (v w : TangentSpace I x) :
    Tensor0SSpace 2 I x :=
  tensor0SCurry 2 x (tensor0SCurry 3 x ((metricRm04At g x).domDomCongr middlePerm) v) w

omit [I.Boundaryless] [T2Space M] in
private theorem midRm_eval (g : SmoothRiemannianMetric I M) (x : M) (u a b v : TangentSpace I x) :
    midRm g x u v (vec2 (I := I) a b) = metricRm04StandardAt g x u a b v := by
  rw [midRm, tensor0S_curry_apply_cons, tensor0S_curry_apply_cons, metricRm04StandardAt_apply]
  rw [Tensor0SSpace.domDomCongr_apply]
  apply congrArg (metricRm04At g x)
  funext i
  fin_cases i <;> rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] in
private theorem split_vec {x : M} {ι : Type*} (b : Module.Basis ι ℝ (TangentSpace I x))
    (i j : ι) : (fun k : Fin 2 => b (if k = 0 then i else j)) = vec2 (I := I) (b i) (b j) := by
  funext k
  fin_cases k <;> rfl

omit [I.Boundaryless] [T2Space M] in
private theorem curvature_contraction_orthonormal (g : SmoothRiemannianMetric I M)
    {x : M} {A : Tensor0SSpace 2 I x} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) (u v : TangentSpace I x) :
    inner0S g x 2 (midRm g x u v) A =
      ∑ i, ∑ j, metricRm04StandardAt g x u (b i) (b j) v * A (vec2 (I := I) (b i) (b j)) := by
  rw [inner0S_identity_eq_sum g x 2 b (metricInverseInBasis_of_orthonormal g b hb), sum_fin_two_fun]
  simp only [component0S_apply, split_vec, midRm_eval]

omit [I.Boundaryless] [T2Space M] in
private theorem curvature_contraction_basis (g : SmoothRiemannianMetric I M) (x : M)
    (A : Tensor0SSpace 2 I x) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x)) (Z : ι → ι → ℝ)
    (hZ : MetricInverseInBasis g x b Z) (u v : TangentSpace I x) :
    inner0S g x 2 (midRm g x u v) A = ∑ i, ∑ j, ∑ k, ∑ l, Z i k * Z j l *
      metricRm04StandardAt g x u (b i) (b j) v * A (vec2 (I := I) (b k) (b l)) := by
  rw [inner0S_two_eq_coord g x b Z hZ]
  have hv (i j) : (fun a : Fin 2 => if a = 0 then b i else b j) =
      vec2 (I := I) (b i) (b j) := by
    funext a
    fin_cases a <;> rfl
  simp only [hv, midRm_eval]

private theorem ricciSharp_eval_linear (g : SmoothRiemannianMetric I M) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ (TangentSpace I x))
    (Z : ι → ι → ℝ) (hZ : MetricInverseInBasis g x b Z)
    (Q : TangentSpace I x →ₗ[ℝ] ℝ) (v : TangentSpace I x) :
    Q (ricciSharp g x v) = ∑ i, ∑ j, Z i j * ricciTensor g x v (b j) * Q (b i) := by
  conv_lhs => rw [← b.sum_repr (ricciSharp g x v), map_sum]
  simp only [map_smul, smul_eq_mul, basis_repr_eq_sum_inv_inner g x b Z hZ, inner_ricciSharp,
    Finset.sum_mul]

/-- Evaluate the second slot of a covariant two-tensor at a fixed vector. -/
def tensorLeftSlot {x : M} (A : Tensor0SSpace 2 I x) (v : TangentSpace I x) :
    TangentSpace I x →ₗ[ℝ] ℝ := A.toMultilinearMap.toLinearMap (vec2 (I := I) 0 v) 0

/-- Evaluate the first slot of a covariant two-tensor at a fixed vector. -/
def tensorRightSlot {x : M} (A : Tensor0SSpace 2 I x) (v : TangentSpace I x) :
    TangentSpace I x →ₗ[ℝ] ℝ := A.toMultilinearMap.toLinearMap (vec2 (I := I) v 0) 1

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
theorem tensorLeftSlot_apply {x : M} (A : Tensor0SSpace 2 I x) (v w : TangentSpace I x) :
    tensorLeftSlot A w v = A (vec2 (I := I) v w) := by
  apply congrArg A
  funext i
  fin_cases i <;> rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
theorem tensorRightSlot_apply {x : M} (A : Tensor0SSpace 2 I x) (v w : TangentSpace I x) :
    tensorRightSlot A v w = A (vec2 (I := I) v w) := by
  apply congrArg A
  funext i
  fin_cases i <;> rfl

/-- Finite inverse-metric contractions for the component of the operator
with two prescribed inputs `u,v`. The final two contractions are the left and
right Ricci actions. -/
def contractionPolynomial {ι : Type*} [Fintype ι]
    (Z D R A : ι → ι → ℝ) (L P Q W : ι → ℝ) : ℝ :=
  (∑ i, ∑ j, Z i j * D i j) +
    2 * (∑ i, ∑ j, ∑ k, ∑ l, Z i k * Z j l * R i j * A k l) -
    (∑ i, ∑ j, Z i j * L j * P i) - (∑ i, ∑ j, Z i j * Q j * W i)

/-- Formula for the full Lichnerowicz operator in fixed, possibly
non-orthogonal coordinates. Here `e` is any orthonormal frame used in the
definition of `frameLichnerowicz`, whereas `b` is arbitrary. -/
theorem frameLichnerowicz_fixed_basis (g : SmoothRiemannianMetric I M) (A : Two)
    {x : M} {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (e : Module.Basis κ ℝ (TangentSpace I x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (Z : ι → ι → ℝ)
    (hZ : MetricInverseInBasis g x b Z) (u v : TangentSpace I x) :
    frameLichnerowicz g A e u v = contractionPolynomial Z
      (fun i j => iterCov g 2 A 2 x (vec4 (I := I) (b i) (b j) u v))
      (fun i j => metricRm04StandardAt g x u (b i) (b j) v)
      (fun i j => A x (vec2 (I := I) (b i) (b j)))
      (fun j => ricciTensor g x u (b j)) (fun i => A x (vec2 (I := I) (b i) v))
      (fun j => ricciTensor g x v (b j)) (fun i => A x (vec2 (I := I) u (b i))) := by
  have hl := ricciSharp_eval_linear g x b Z hZ (tensorLeftSlot (A x) v) u
  have hr := ricciSharp_eval_linear g x b Z hZ (tensorRightSlot (A x) u) v
  simp only [tensorLeftSlot_apply] at hl
  simp only [tensorRightSlot_apply] at hr
  rw [frameLichnerowicz, ← curvature_contraction_orthonormal g e he, curvature_contraction_basis g x
    (A x) b Z hZ, hl, hr, zero_drift_roughLaplacian, roughLap0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis g b Z hZ]
  unfold contractionPolynomial metricTrace0S2InBasis
  congr 3
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (fun vs => Z i j * iterCov g 2 A 2 x vs)
  funext d
  fin_cases d <;> rfl

/-- Intrinsic right-hand side of the stability equation after moving the drift
to the left. Its scaled limit controls the derivative in the axial direction. -/
def roughCurvatureValue (g : SmoothRiemannianMetric I M) (A : Two) (x : M)
    (u v : TangentSpace I x) : ℝ :=
  weightedRoughLaplacian0S g 0 A x (vec2 (I := I) u v) +
    2 * inner0S g x 2 (midRm g x u v) (A x)

omit [I.Boundaryless] in
theorem roughCurvatureValue_in_basis (g : SmoothRiemannianMetric I M) (A : Two) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ (TangentSpace I x))
    (Z : ι → ι → ℝ) (hZ : MetricInverseInBasis g x b Z) (u v : TangentSpace I x) :
    roughCurvatureValue g A x u v =
      (∑ i, ∑ j, Z i j * iterCov g 2 A 2 x (vec4 (I := I) (b i) (b j) u v)) +
      2 * (∑ i, ∑ j, ∑ k, ∑ l, Z i k * Z j l * metricRm04StandardAt g x u (b i) (b j) v *
        A x (vec2 (I := I) (b k) (b l))) := by
  rw [roughCurvatureValue, curvature_contraction_basis g x (A x) b Z hZ, zero_drift_roughLaplacian,
    roughLap0STensor_apply, metricTraceFirstTwo0SAt_eq_sum_basis g b Z hZ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (fun vs => Z i j * iterCov g 2 A 2 x vs)
  funext d
  fin_cases d <;> rfl

/-- The Lichnerowicz operator on tangent inputs, independent of any frame.
The Riemann action is the tensor inner product in the middle two slots. -/
def lichnerowiczValue (g : SmoothRiemannianMetric I M) (A : Two) (x : M)
    (u v : TangentSpace I x) : ℝ :=
  weightedRoughLaplacian0S g 0 A x (vec2 (I := I) u v) +
    2 * inner0S g x 2 (midRm g x u v) (A x) -
    A x (vec2 (I := I) (ricciSharp g x u) v) - A x (vec2 (I := I) u (ricciSharp g x v))

theorem lichnerowiczValue_eq_frame (g : SmoothRiemannianMetric I M) (A : Two)
    (x : M) {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι ℝ (TangentSpace I x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) (u v : TangentSpace I x) :
    lichnerowiczValue g A x u v = frameLichnerowicz g A e u v := by
  rw [lichnerowiczValue, curvature_contraction_orthonormal g e he]
  rfl

/-- The intrinsic operator in a local orthonormal frame agrees with the
basis-indexed reaction in the cylinder equation. -/
theorem lichnerowiczValue_eq_indexed (g : SmoothRiemannianMetric I M) (A : Two)
    (x : M) {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι ℝ (TangentSpace I x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) (i j : ι) :
    lichnerowiczValue g A x (e i) (e j) =
      weightedRoughLaplacian0S g 0 A x (vec2 (I := I) (e i) (e j)) +
        lichnerowiczReaction g e (A x) i j := by
  rw [lichnerowiczValue_eq_frame g A x e he, frameLichnerowicz, lichnerowiczReaction]
  have hZ := metricInverseInBasis_of_orthonormal g e he
  have hl := ricciSharp_eval_linear g x e _ hZ (tensorLeftSlot (A x) (e j)) (e i)
  have hr := ricciSharp_eval_linear g x e _ hZ (tensorRightSlot (A x) (e i)) (e j)
  simp only [identityInvMetric, diagonalInvMetric, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, tensorLeftSlot_apply] at hl
  simp only [identityInvMetric, diagonalInvMetric, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, tensorRightSlot_apply] at hr
  rw [hl, hr]
  ring

end BryantLaw
