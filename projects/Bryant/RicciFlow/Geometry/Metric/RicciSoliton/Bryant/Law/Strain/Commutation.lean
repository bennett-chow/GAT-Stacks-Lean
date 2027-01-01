/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Strain.MetricDual
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Strain.WeightedBianchi

/-! # Ricci commutation for covariant derivatives of the dual one-form

We express both the Ricci identity and differentiation of the drift equation in the
canonical covariant tensor representation. All derivative slots precede the tensor slots.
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

open DifferentialGeometry.Tensor.RicciIdentity
open DifferentialGeometry.Geometry.Curvature.CovariantDerivative

/-- Differentiate the full drift-harmonic tensor equation before evaluating in the
chosen frame. Covariant differentiation of the inverse metric produces no extra terms. -/
theorem derivative_trace_of_weightedRoughLaplacian_zero (g : SmoothRiemannianMetric I M)
    (p : C^∞⟮I, M; ℝ⟯) {s : ℕ} (α : Field s)
    (hα : ∀ x, weightedRoughLaplacian0S g p α x = 0)
    (x : M) {n : ℕ} (e : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (v : TangentSpace I x) (vs : Fin s → TangentSpace I x) :
    let A := metricNabla0S g α
    let B := metricNabla0S g A
    (∑ i, metricNabla0S g B x (Fin.cons v (metricTraceInput (I := I) (e i) (e i) vs))) =
      B x (metricTraceInput (I := I) v (gradFun g p x) vs) +
      A x (Fin.cons ((LeviCivita g) (gradG g p) x v) vs) := by
  let A := metricNabla0S g α
  let B := metricNabla0S g A
  have h : metricTraceFirstTwoField g B = partialEval0SField A (gradG g p) := by
    apply DFunLike.ext _ _ fun y => sub_eq_zero.mp ?_
    exact hα y
  have hd := congrArg (fun T : Field s => metricNabla0S g T x (Fin.cons v vs)) h
  rw [metricNabla_partialEval, grad_g_apply] at hd
  have ht := nabla_metricTraceFirstTwo0S (LeviCivita g) g (LeviCivita_isMetricCompatible g)
    B e _ (metricInverseInBasis_of_orthonormal g e he) v vs
  simp only [identityInvMetric, diagonalInvMetric, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] at ht
  exact ht.symm.trans hd

omit [I.Boundaryless] in
/-- The canonical twice covariantly differentiated field satisfies the Ricci identity
with the full curvature action on every covariant slot. -/
theorem metricNabla2_comm {s : ℕ} (g : SmoothRiemannianMetric I M) (A : Field s) (x : M) :
    Tensor0SRicciIdentityAt (I := I) (metricRm13 g) (A x)
      (metricNabla0S g (metricNabla0S g A) x) := by
  apply tensor0S_ricciIdentity_of_leviCivita g (metricRm13 g) A (metricNabla0S g A)
    (A x) (metricNabla0S g A x) _ (metricCurvatureSections g).rm13Realizes rfl rfl
  constructor
  · intro y X slots
    exact totalNabla0SFun_apply_section s (LeviCivita g) X A y slots
  · intro X slots
    exact totalNabla0SFun_apply_section (s + 1) (LeviCivita g) X (metricNabla0S g A) x slots

/-- The mixed curvature tensor paired with a one-form evaluates that one-form on the
Riemann curvature endomorphism. -/
theorem metricRm13_oneForm_eq_riemannOp (g : SmoothRiemannianMetric I M) (x : M)
    (α : Tensor0SSpace 1 I x) (v w z : TangentSpace I x) :
    metricRm13 g x α (vec3 (I := I) v w z) =
      α (fun _ => riemannOp (LeviCivita g) x v w z) := by
  let cov := LeviCivita g
  have : CovariantDerivative.ContMDiffCovariantDerivative cov ∞ := LeviCivita_isContMDiff g
  change riemannCurvatureAt cov (metricCov_smooth g) x α (vec3 (I := I) v w z) = _
  refine (riemannCurvatureAt_apply_const cov (metricCov_smooth g) α v w z).trans ?_
  rw [connectionRiemannCurvatureField_tangentConst_eq_riemannOp cov (metricCov_smooth g),
    cotangentToDual_apply]

/-- Ricci commutation, expressed as inserting the curvature endomorphism successively
in the individual tensor slots. -/
theorem metricNabla2_comm_apply {s : ℕ} (g : SmoothRiemannianMetric I M) (A : Field s)
    (x : M) (v w : TangentSpace I x) (vs : Fin s → TangentSpace I x) :
    let B := metricNabla0S g (metricNabla0S g A) x
    B (metricTraceInput (I := I) v w vs) - B (metricTraceInput (I := I) w v vs) =
      -∑ i, A x (Function.update vs i (riemannOp (LeviCivita g) x v w (vs i))) := by
  change _ - _ = _
  rw [metricNabla2_comm g A x v w vs]
  simp only [curvatureAction0SAt, metricRm13_oneForm_eq_riemannOp, oneFormAtSlot0S_apply]

/-- Covariant differentiation of the soliton potential equals the negative Ricci
endomorphism on a steady soliton. -/
theorem steady_cov_grad_eq_neg_ricEndo {g : SmoothRiemannianMetric I M} {p : C^∞⟮I, M; ℝ⟯}
    (h : gradientRicciSoliton g p 0) (x : M) (v : TangentSpace I x) :
    (LeviCivita g) (gradG g p) x v = -ricEndoRaisedFib g x v := by
  apply tangentFlatLinear_injective g x
  ext z
  change g.inner x ((LeviCivita g) (gradG g p) x v) z =
    g.inner x (-ricEndoRaisedFib g x v) z
  rw [(g.inner x).map_neg]
  change _ = -(g.inner x (ricEndoRaisedFib g x v) z)
  rw [inner_ricEndoRaisedFib]
  have hsol := h x v z
  rw [hessFun_eq_cov_grad g p.contMDiff x v z] at hsol
  change g.inner x ((LeviCivita g) (gradFun g p) x v) z = _
  linarith only [hsol]

end BryantBlueprint
