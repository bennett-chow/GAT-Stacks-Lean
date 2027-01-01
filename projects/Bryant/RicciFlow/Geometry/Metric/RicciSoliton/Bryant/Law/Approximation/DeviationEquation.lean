/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.DeviationFactors
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Strain.Linearity

/-! # The steady elliptic equation for Brendle's Ricci deviation

The equation before estimating errors in Zhao–Zhu, *Rigidity of the Bryant
Ricci soliton*, Proposition 2.4. All sums use an actual orthonormal frame
and retain the radial and first-derivative terms of the product rule.
-/

noncomputable section
open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.DeTurck
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Pullback
open DifferentialGeometry.Integral.DivergenceTheorem

namespace BryantBlueprint
local notation "E₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, E₄)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Field" => Tensor0SField (𝕜 := ℝ) (E := E₄) (H := E₄) (I := I₄) (M := M) ∞

open NormalEndChart

omit [IsManifold I₄ ∞ M] [T3Space M] in
private theorem append_one {x : M} (v w : TangentSpace I₄ x) :
    Fin.append (fun _ : Fin 1 => v) (fun _ : Fin 1 => w) = vec2 (I := I₄) v w := by
  funext i; fin_cases i <;> rfl

omit [IsManifold I₄ ∞ M] [T3Space M] in
private theorem append_zero {x : M} (v w : TangentSpace I₄ x) :
    Fin.append (Fin.elim0 : Fin 0 → TangentSpace I₄ x) (vec2 (I := I₄) v w) = vec2 v w := by
  funext i; fin_cases i <;> rfl

omit [T3Space M] in
private theorem product_append {a b : ℕ} (A : Field a) (B : Field b) (x : M)
    (v : Fin a → TangentSpace I₄ x) (w : Fin b → TangentSpace I₄ x) :
    tensor0SFieldProduct ∞ A B x (Fin.append v w) = A x v * B x w := by
  rw [tensor0SField_product_apply]
  have h₁ : (Fin.append v w) ∘ Fin.castAdd b = v := funext (Fin.append_left v w)
  have h₂ : (Fin.append v w) ∘ Fin.natAdd a = w := funext (Fin.append_right v w)
  rw [h₁, h₂]

omit [T3Space M] in
private theorem potentialDualProduct_apply (x : M) (v w : TangentSpace I₄ x) :
    let df := metricDualOneForm g (gradG g f)
    tensor0SFieldProduct ∞ df df x (vec2 (I := I₄) v w) =
      g.inner x (gradFun g f x) v * g.inner x (gradFun g f x) w := by
  dsimp only
  erw [← append_one, product_append, metricDualOneForm_apply, metricDualOneForm_apply]

private theorem SteadySolitonEquations.nabla_potentialDualProduct (hs : SteadySolitonEquations g f)
    (x : M) (u v w : TangentSpace I₄ x) :
    let df := metricDualOneForm g (gradG g f)
    metricNabla0S g (tensor0SFieldProduct ∞ df df) x (Fin.cons u (vec2 (I := I₄) v w)) =
      ricciTensor g x u v * g.inner x (gradFun g f x) w +
      g.inner x (gradFun g f x) v * ricciTensor g x u w := by
  dsimp only
  erw [← append_one, metricNabla0S_product_apply, hs.metricNabla_potentialDual,
    hs.metricNabla_potentialDual, metricDualOneForm_apply, metricDualOneForm_apply]

private theorem SteadySolitonEquations.rough_potentialDualProduct (hs : SteadySolitonEquations g f)
    (x : M) {n : ℕ} (e : Module.Basis (Fin n) ℝ (TangentSpace I₄ x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (v w : TangentSpace I₄ x) :
    let df := metricDualOneForm g (gradG g f)
    weightedRoughLaplacian0S g (-f) (tensor0SFieldProduct ∞ df df) x (vec2 (I := I₄) v w) =
      2 * ∑ i, ricciTensor g x (e i) v * ricciTensor g x (e i) w := by
  dsimp only
  erw [← append_one, weightedRoughLaplacian0S_product g (-f) _ _ x e he,
    hs.weightedRough_potentialDual, hs.weightedRough_potentialDual]
  simp only [hs.metricNabla_potentialDual, zero_mul, mul_zero, zero_add]

/-- Realization of the scalar multiplier as a rank-zero tensor product. -/
theorem brendleDeviation_eq_tensor_product (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄, M; ℝ⟯) :
    let df := metricDualOneForm g (gradG g f)
    brendleDeviation g f = (3 : ℝ) • metricRicci g -
      tensor0SFieldProduct ∞ (scalarCurvatureTensor g) (metricTensorField g -
        tensor0SFieldProduct ∞ df df) := by
  let df := metricDualOneForm g (gradG g f)
  let P := metricTensorField g - tensor0SFieldProduct ∞ df df
  apply DFunLike.ext _ _ fun x => tensor0SSpace_ext (I := I₄) 2 x fun vs => ?_
  change 3 * metricRicci g x vs - metricScalarAt g x * P x vs =
    3 * metricRicci g x vs - tensor0SFieldProduct ∞ (scalarCurvatureTensor g) P x vs
  rw [tensor0SField_product_apply,scalarCurvatureTensor_apply]
  have hv : vs ∘ Fin.natAdd 0 = vs := by funext i; fin_cases i <;> rfl
  rw [hv]

/-- Covariant differential of the deviation on three arbitrary tangent vectors. -/
theorem SteadySolitonEquations.nabla_brendleDeviation (hs : SteadySolitonEquations g f) (x : M)
    (a b c : TangentSpace I₄ x) :
    let df := fun v : TangentSpace I₄ x => g.inner x (gradFun g f x) v
    let R := metricScalarAt g x
    let Rc := ricciTensor g x
    let t : Fin 3 → TangentSpace I₄ x := Fin.cons a (vec2 (I := I₄) b c)
    metricNabla0S g (brendleDeviation g f) x t = 3 * metricNabla0S g (metricRicci g) x t -
      mvfderiv I₄ (metricScalarAt g) x a * (g.inner x b c - df b * df c) +
      R * (Rc a b * df c + df b * Rc a c) := by
  let T := scalarCurvatureTensor g
  let df := metricDualOneForm g (gradG g f)
  let U := tensor0SFieldProduct ∞ df df
  let P := metricTensorField g - U
  let t : Fin 3 → TangentSpace I₄ x := Fin.cons a (vec2 (I := I₄) b c)
  have h3 := metricNabla0S_product_apply g T P x a Fin.elim0 (vec2 (I := I₄) b c)
  rw [append_zero] at h3
  have ht : Fin.cons a (Fin.elim0 : Fin 0 → TangentSpace I₄ x) = fun _ => a := by
    funext i; fin_cases i; rfl
  have hdR : metricNabla0S g T x (Fin.cons a Fin.elim0) = mvfderiv I₄ (metricScalarAt g) x a := by
    rw [ht]; exact scalarCurvatureTensor_covStep_apply x a
  rw [hdR,scalarCurvatureTensor_apply] at h3
  have hP : P x (vec2 (I := I₄) b c) = g.inner x b c -
      g.inner x (gradFun g f x) b * g.inner x (gradFun g f x) c := by
    change metricTensorField g x (vec2 (I := I₄) b c) - U x (vec2 b c) = _
    rw [metricTensorField_apply,show U x (vec2 b c) = _ from potentialDualProduct_apply x b c]
    rfl
  have hmetric : metricNabla0S g (metricTensorField g) = 0 :=
    DifferentialGeometry.CheegerGromovCompactness.iterCov_metric_zero g 0
  have hDP : metricNabla0S g P x t = -metricNabla0S g U x t := by
    rw [show P = metricTensorField g - U from rfl, metricNabla0S_sub,hmetric,zero_sub]
    rfl
  have hU := hs.nabla_potentialDualProduct x a b c
  rw [brendleDeviation_eq_tensor_product,metricNabla0S_sub,metricNabla0S_smul]
  change 3*metricNabla0S g (metricRicci g) x t -
    metricNabla0S g (tensor0SFieldProduct ∞ T P) x t = _
  rw [h3,hP,hDP]
  rw [show metricNabla0S g U x t = _ from hU]
  ring

private theorem deviation_split :
    let R : C^∞⟮I₄, M; ℝ⟯ := ⟨metricScalarAt g, metricScalar_smooth g⟩
    let df := metricDualOneForm g (gradG g f)
    brendleDeviation g f = (3 : ℝ) • metricRicci g -
      (tensor0SFieldSmulByFun ∞ (R : M → ℝ) R.contMDiff (metricTensorField g) -
        tensor0SFieldProduct ∞ (scalarCurvatureTensor g) (tensor0SFieldProduct ∞ df df)) := by
  apply DFunLike.ext _ _ fun x => tensor0SSpace_ext (I := I₄) 2 x ?_
  intro vs
  have hv : vs = vec2 (I := I₄) (vs 0) (vs 1) := by funext i; fin_cases i <;> rfl
  rw [hv, brendleDeviation_apply]
  let df := metricDualOneForm g (gradG g f)
  let u := vs 0
  let v := vs 1
  change _ = 3 * metricRicci g x (vec2 (I := I₄) u v) -
    (metricScalarAt g x * metricTensorField g x (vec2 (I := I₄) u v) -
      tensor0SFieldProduct ∞ (scalarCurvatureTensor g) (tensor0SFieldProduct ∞ df df) x
        (vec2 (I := I₄) u v))
  rw [← append_zero u v, product_append, append_zero, scalarCurvatureTensor_apply,
    show tensor0SFieldProduct ∞ df df x (vec2 u v) = _ from potentialDualProduct_apply x u v,
    metricRicci_apply, metricRicciAt_apply_eq_ricciTensor, metricTensorField_apply]
  simp [u, v, vec2]
  ring

/-- Full rough drift equation for the deviation, with no asymptotic hypotheses. -/
theorem SteadySolitonEquations.weightedRough_brendleDeviation (hs : SteadySolitonEquations g f)
    (x : M) {n : ℕ} (e : Module.Basis (Fin n) ℝ (TangentSpace I₄ x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (v w : TangentSpace I₄ x) :
    let df := fun z : TangentSpace I₄ x => g.inner x (gradFun g f x) z
    let R := metricScalarAt g x
    let S := normSq0S g x 2 (metricRicciAt g x)
    let Rc := ricciTensor g x
    weightedRoughLaplacian0S g (-f) (brendleDeviation g f) x (vec2 (I := I₄) v w) =
      -6 * (∑ i, ∑ j, metricRm04StandardAt g x v (e i) (e j) w * Rc (e i) (e j)) +
      2 * S * (g.inner x v w - df v * df w) +
      2 * R * (∑ i, Rc (e i) v * Rc (e i) w) +
      2 * ∑ i, mvfderiv I₄ (metricScalarAt g) x (e i) *
        (Rc (e i) v * df w + df v * Rc (e i) w) := by
  let R : C^∞⟮I₄, M; ℝ⟯ := ⟨metricScalarAt g, metricScalar_smooth g⟩
  let df := metricDualOneForm g (gradG g f)
  let B := tensor0SFieldProduct ∞ df df
  let T := scalarCurvatureTensor g
  let t := vec2 (I := I₄) v w
  have hR := gradientRicciSoliton_weightedLaplacian_scalar hs.soliton x
  change weightedLaplacian g (-f) R x = _ at hR
  have hd (i) : metricNabla0S g T x (Fin.cons (e i) Fin.elim0) =
      mvfderiv I₄ (metricScalarAt g) x (e i) := by
    have hv : Fin.cons (e i) (Fin.elim0 : Fin 0 → TangentSpace I₄ x) = fun _ => e i := by
      funext k; fin_cases k; rfl
    rw [hv]
    exact scalarCurvatureTensor_covStep_apply x (e i)
  have hprod := weightedRoughLaplacian0S_product g (-f) T B x e he Fin.elim0 t
  change weightedRoughLaplacian0S g (-f) (tensor0SFieldProduct ∞ T B) x
    (Fin.append Fin.elim0 (vec2 (I := I₄) v w)) = _ at hprod
  rw [append_zero] at hprod
  change weightedRoughLaplacian0S g (-f) (tensor0SFieldProduct ∞ T B) x t =
    weightedRoughLaplacian0S g (-f) T x Fin.elim0 * B x t + T x Fin.elim0 *
    weightedRoughLaplacian0S g (-f) B x t +
    2 * ∑ i, metricNabla0S g T x (Fin.cons (e i) Fin.elim0) *
      metricNabla0S g B x (Fin.cons (e i) t) at hprod
  simp_rw [hd, show ∀ i, metricNabla0S g B x (Fin.cons (e i) t) = _ from fun i =>
    hs.nabla_potentialDualProduct x (e i) v w] at hprod
  rw [show weightedRoughLaplacian0S g (-f) T x Fin.elim0 = _ from
    hs.weightedRough_scalarCurvatureTensor x _,
    show B x t = _ from potentialDualProduct_apply x v w,
    show T x Fin.elim0 = _ from scalarCurvatureTensor_apply x _,
    show weightedRoughLaplacian0S g (-f) B x t = _ from hs.rough_potentialDualProduct x e he v w]
    at hprod
  have hmet : weightedRoughLaplacian0S g (-f)
      (tensor0SFieldSmulByFun ∞ (R : M → ℝ) R.contMDiff (metricTensorField g)) x t =
      weightedLaplacian g (-f) R x * g.inner x v w := by
    have H := congrArg (fun h : Tensor0SSpace 2 I₄ x => h t)
      (weightedRoughLaplacian0S_smul_metric g (-f) R x)
    refine H.trans ?_
    rw [Tensor0SSpace.smul_apply, metricTensorField_apply]
    rfl
  dsimp only
  rw [deviation_split, weightedRoughLaplacian0S_sub, weightedRoughLaplacian0S_const_smul,
    Tensor0SSpace.sub_apply, Tensor0SSpace.smul_apply, smul_eq_mul,
    steadyStabilityEquation_metricRicci hs.soliton x e he, weightedRoughLaplacian0S_sub,
    Tensor0SSpace.sub_apply]
  rw [hmet]
  simp_rw [metricRicci_apply, metricRicciAt_apply_eq_ricciTensor]
  rw [hprod, hR]
  ring

end BryantBlueprint
