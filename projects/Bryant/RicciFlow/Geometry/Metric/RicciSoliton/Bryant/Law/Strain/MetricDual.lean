/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.CovariantTensor
import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.Metric
import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Norm.Product
import DifferentialGeometry.Geometry.Connection.ChartFrame.OrthonormalBasis
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.VectorPairing
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.StrainTrace

/-! # Metric duality for the weighted connection Laplacian

We use the covariant tensor representation of a one-form throughout, so that one can
differentiate the drift-harmonic equation using the same connection on all tensor powers.
The first derivative calculation uses the partial evaluation argument in the foundation's
`HamiltonHarnack.TriangularJets`.
-/

noncomputable section
open Bundle Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle

namespace BryantBlueprint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.PDE.DeTurck DifferentialGeometry.PDE.RicciFlow.Pullback
open DifferentialGeometry.TensorLieDeriv DifferentialGeometry.Integral.DivergenceTheorem
local notation "Vec" => Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯
local notation "Field" => Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) ∞

/-- The metric dual of a smooth vector field, as a covariant tensor field. -/
def metricDualOneForm (g : SmoothRiemannianMetric I M) (U : Vec) : Field 1 :=
  partialEval0SField (metricTensorField g) U

omit [I.Boundaryless] [T2Space M] in
theorem metricDualOneForm_apply (g : SmoothRiemannianMetric I M) (U : Vec)
    (x : M) (z : TangentSpace I x) :
    metricDualOneForm g U x (fun _ => z) = g.inner x (U x) z := by
  rw [metricDualOneForm, partialEval0SField_apply, tensor0S_curry_apply_cons,
    metricTensorField_apply]
  rfl

/-- Metric compatibility identifies the derivative of the dual field with the dual
of the covariant derivative. -/
theorem metricNabla_metricDualOneForm (g : SmoothRiemannianMetric I M) (U : Vec)
    (x : M) (v z : TangentSpace I x) :
    metricNabla0S g (metricDualOneForm g U) x (vec2 (I := I) v z) =
      g.inner x ((LeviCivita g) U x v) z := by
  let cov := LeviCivita g
  obtain ⟨V, hV⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I)
    (n := (⊤ : ℕ∞)) x v
  have hD := totalNabla0SFun_apply_section 1 cov V (metricDualOneForm g U) x (fun _ => z)
  have he := nabla_partialEval0S cov (metricTensorField g) (0 : Field 3)
    (zero_realizes_metric cov g (LeviCivita_isMetricCompatible g)) V U x
  change totalNabla0SFun 1 cov (metricDualOneForm g U) x (vec2 (I := I) v z) = _
  have hs : vec2 (I := I) v z = Fin.cons (V x) (fun _ : Fin 1 => z) := by
    funext i
    fin_cases i <;> simp [hV, vec2]
  rw [hs, hD, metricDualOneForm, he, Tensor0SSpace.add_apply, freezeFirstTwoArgs0S_apply,
    tensor0S_curry_apply_cons, metricTensorField_apply, hV]
  exact zero_add _

/-- The Lie strain is the sum of the derivative of the dual one-form and its transpose. -/
theorem lieDerivMetric_eq_symm_metricNabla (g : SmoothRiemannianMetric I M) (U : Vec)
    (x : M) (v z : TangentSpace I x) :
    lieDerivMetric g U x v z =
      metricNabla0S g (metricDualOneForm g U) x (vec2 (I := I) v z) +
      metricNabla0S g (metricDualOneForm g U) x (vec2 (I := I) z v) := by
  rw [cartan_formula_for_lie_deriv_metric, metricNabla_metricDualOneForm,
    metricNabla_metricDualOneForm, g.symm x v]

omit [I.Boundaryless] in
/-- Evaluate the drift Laplacian of any smooth covariant tensor in any orthonormal
basis. Only the leading pair in its second covariant derivative is traced. -/
theorem weightedRoughLaplacian0S_frame (g : SmoothRiemannianMetric I M)
    (p : C^∞⟮I, M; ℝ⟯) {s : ℕ} (A : Field s) (x : M) {n : ℕ}
    (e : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (vs : Fin s → TangentSpace I x) :
    weightedRoughLaplacian0S g p A x vs =
      (∑ i, metricNabla0S g (metricNabla0S g A) x (metricTraceInput (I := I) (e i) (e i) vs)) -
      metricNabla0S g A x (Fin.cons (gradFun g p x) vs) := by
  rw [weightedRoughLaplacian0S]
  rw [Tensor0SSpace.sub_apply, roughLap0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis g e _ (metricInverseInBasis_of_orthonormal g e he),
    tensor0S_curry_apply_cons]
  simp only [metricTrace0S2InBasis, identityInvMetric, diagonalInvMetric, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl


omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
private theorem cons_one_eq_vec2 {x : M} (a b : TangentSpace I x) :
    Fin.cons a (fun _ : Fin 1 => b) = vec2 (I := I) a b := by
  funext i
  fin_cases i <;> rfl

omit [I.Boundaryless] in
/-- Covariant product rule for contracting the first covariant slot against a
vector field. The tensor slots retained by the contraction are unrestricted. -/
theorem metricNabla_partialEval {s : ℕ} (g : SmoothRiemannianMetric I M)
    (A : Field (s + 1)) (Y : Vec) (x : M) (v : TangentSpace I x)
    (vs : Fin s → TangentSpace I x) :
    metricNabla0S g (partialEval0SField A Y) x (Fin.cons v vs) =
      metricNabla0S g A x (metricTraceInput (I := I) v (Y x) vs) +
      A x (Fin.cons ((LeviCivita g) Y x v) vs) := by
  obtain ⟨V, hV⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I)
    (n := (⊤ : ℕ∞)) x v
  subst v
  rw [metricNabla0S_apply, totalNabla0SFun_apply_section s (metricCov g) V,
    nabla_partialEval0S (metricCov g) A (metricNabla0S g A)
      (totalNabla0S_realizes (s + 1) (metricCov g) A _) V Y,
    Tensor0SSpace.add_apply, freezeFirstTwoArgs0S_apply, tensor0S_curry_apply_cons]
  rfl

/-- Second differentiation of the metric dual in the diagonal directions used
by the vector connection Laplacian. The differentiating vector field can vary. -/
theorem metricNabla2_metricDualOneForm_diagonal (g : SmoothRiemannianMetric I M)
    (U Y : Vec) (x : M) (z : TangentSpace I x) :
    metricNabla0S g (metricNabla0S g (metricDualOneForm g U)) x
      (metricTraceInput (I := I) (Y x) (Y x) (fun _ : Fin 1 => z)) =
      g.inner x (secondVectorDerivative g Y U x) z := by
  let dU : Vec := ⟨covApply (LeviCivita g) Y U,
    contMDiffOn_univ.mp (covApply_contMDiffOn (cov := LeviCivita g) Y.contMDiff U.contMDiff)⟩
  let A := metricNabla0S g (metricDualOneForm g U)
  have hYA : partialEval0SField A Y = metricDualOneForm g dU := by
    apply DFunLike.ext _ _ fun y => ?_
    apply ContinuousMultilinearMap.ext
    intro vs
    change partialEval0SField A Y y vs = metricDualOneForm g dU y vs
    have hvs : vs = (fun _ : Fin 1 => vs 0) := funext fun i => congrArg vs (Subsingleton.elim i 0)
    rw [hvs, partialEval0SField_apply, tensor0S_curry_apply_cons,
      cons_one_eq_vec2, metricDualOneForm_apply]
    exact metricNabla_metricDualOneForm g U y (Y y) (vs 0)
  have h := metricNabla_partialEval g A Y x (Y x) (fun _ : Fin 1 => z)
  rw [hYA, cons_one_eq_vec2, metricNabla_metricDualOneForm, cons_one_eq_vec2,
    show A x (vec2 (I := I) ((LeviCivita g) Y x (Y x)) z) = _ from
      metricNabla_metricDualOneForm g U x _ z] at h
  unfold secondVectorDerivative
  rw [map_sub, sub_apply]
  exact eq_sub_of_add_eq h.symm

variable [NeZero (Module.finrank ℝ E)]

/-- Lowering the vector index intertwines the actual weighted vector Laplacian
with the weighted rough Laplacian on covariant tensors of rank one. -/
theorem weightedRoughLaplacian_metricDualOneForm (g : SmoothRiemannianMetric I M)
    (p : C^∞⟮I, M; ℝ⟯) (U : Vec) (x : M) (z : TangentSpace I x) :
    weightedRoughLaplacian0S g p (metricDualOneForm g U) x (fun _ => z) =
      g.inner x (weightedVectorLaplacian g p U x) z := by
  let e := smoothOrthoFrameBasis g x
  let Y (i : Fin (Module.finrank ℝ E)) : Vec :=
    ⟨smoothOrthoFrame g x i, smoothOrthoFrame_isSmooth g x i⟩
  have he (i j) : g.inner x (e i) (e j) = if i = j then 1 else 0 := by
    simpa only [e, smoothOrthoFrameBasis_apply] using smoothOrthoFrame_orthonormal_at_center g x i j
  rw [weightedRoughLaplacian0S_frame g p _ x e he, cons_one_eq_vec2, metricNabla_metricDualOneForm]
  have hY (i) : e i = Y i x := smoothOrthoFrameBasis_apply g x i
  simp_rw [hY, metricNabla2_metricDualOneForm_diagonal]
  change _ = g.inner x ((∑ i, secondVectorDerivative g (Y i) U x) - _) z
  simp only [map_sub, sub_apply, map_sum, sum_apply]

end BryantBlueprint
