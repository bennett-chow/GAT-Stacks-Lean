/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Laplacian.TensorInner
import DifferentialGeometry.Geometry.Operator.CovariantTensor
import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs
/-! # Actual covariant tensor product rules

These identities use the canonical metric derivative twice and its actual
metric trace. No abstract Leibniz or second-derivative field is assumed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
noncomputable section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
namespace RicciFlow.Geometry.Operator
/-- Canonical metric covariant differentiation realizes the genuine derivative. -/
theorem metricNabla0S_realizes {s : ℕ} (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) ∞ s) :
    TotalNabla0SRealizes s (LeviCivita g) A (metricNabla0S g A) :=
  totalNabla0S_realizes s (metricCov g) A
    (totalNabla0S_regularity s (metricCov g) (metricCov_smooth g) A)

/-- Product rule for the actual metric covariant derivative. -/
theorem metricNabla0S_product {p q : ℕ} (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) ∞ p)
    (B : Tensor0SField (I := I) (M := M) ∞ q) :
    metricNabla0S g (tensor0SFieldProduct ∞ A B) =
      tensor0SProductNabla A (metricNabla0S g A) B (metricNabla0S g B) :=
  totalNabla0SRealizes_unique (metricNabla0S_realizes g _)
    (tensor0SProductNabla_realizes (LeviCivita g) A _ B _
      (metricNabla0S_realizes g A) (metricNabla0S_realizes g B))

/-- Second product rule for the actual iterated metric derivative. -/
theorem metricNabla0S_twice_product {p q : ℕ} (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) ∞ p)
    (B : Tensor0SField (I := I) (M := M) ∞ q) :
    metricNabla0S g (metricNabla0S g (tensor0SFieldProduct ∞ A B)) =
      tensor0SProductNabla2 A (metricNabla0S g A) (metricNabla0S g (metricNabla0S g A))
        B (metricNabla0S g B) (metricNabla0S g (metricNabla0S g B)) := by
  rw [metricNabla0S_product]
  exact totalNabla0SRealizes_unique (metricNabla0S_realizes g _)
    (tensor0SProductNabla2_realizes (LeviCivita g) A _ _ B _ _
      (metricNabla0S_realizes g A) (metricNabla0S_realizes g _)
      (metricNabla0S_realizes g B) (metricNabla0S_realizes g _))
end RicciFlow.Geometry.Operator
namespace RicciFlow.Geometry.Operator
/-- The actual rough Laplacian satisfies the tensor-product rule with both
first-derivative cross terms, written in any orthonormal basis. -/
theorem roughLap0SField_product {p q : ℕ} {Idx : Type*}
    [Fintype Idx] [DecidableEq Idx] (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) ∞ p)
    (B : Tensor0SField (I := I) (M := M) ∞ q) (x : M)
    (basis : Module.Basis Idx ℝ (TangentSpace I x))
    (horth : ∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0) :
    roughLap0SField g (tensor0SFieldProduct ∞ A B) x =
      (roughLap0SField g A x).product (B x) +
      (A x).product (roughLap0SField g B x) +
      (2 : ℝ) • ∑ i, (tensor0SCurry p x (metricNabla0S g A x) (basis i)).product
        (tensor0SCurry q x (metricNabla0S g B x) (basis i)) := by
  have htrace {s : ℕ} (T : Tensor0SSpace (s+2) I x) :
      roughLap0STensor g T = metricTrace0S2TensorInBasis basis identityInvMetric T := by
    apply tensor0SSpace_ext s x
    intro tail
    rw [roughLap0STensor_apply, metricTrace0S2TensorInBasis_apply]
    exact metricTraceFirstTwo0SAt_eq_sum_basis g basis _
      (metricInverseInBasis_of_orthonormal g basis horth) T tail
  rw [roughLap0SField_apply, metricNabla0S_twice_product, htrace,
    metricTrace0S2TensorInBasis_tensor0SProductNabla2]
  simp only [roughLap0SField_apply, htrace]
end RicciFlow.Geometry.Operator
namespace RicciFlow.Geometry.Operator
/-- Covariant differentiation of a scalar tensor is its actual differential. -/
theorem metricNabla0S_fromScalarField (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    metricNabla0S g (Tensor0SField.fromScalarField ∞ f hf) = duSec f hf := by
  apply totalNabla0SRealizes_unique (metricNabla0S_realizes g _)
  intro X x slots
  have hslots : slots = Fin.elim0 := Subsingleton.elim _ _
  subst slots
  have hcons : Fin.cons (X x) (Fin.elim0 : Fin 0 → TangentSpace I x) =
      fun _ : Fin 1 => X x := by ext i; fin_cases i; rfl
  rw [hcons, duSec_apply, differential1FormFun_apply_eq_mvfderiv]
  let V : Fin 0 → ContMDiffSection I E ∞ (TangentSpace I : M → Type _) := fun i => i.elim0
  have heval : (fun p => Tensor0SField.fromScalarField ∞ f hf p (fun a => V a p)) = f := by
    funext p
    rfl
  have hempty : (fun a => V a x) = (Fin.elim0 : Fin 0 → TangentSpace I x) :=
    Subsingleton.elim _ _
  have hn := nabla0SFun_eval_smooth_slots (LeviCivita g) X V
    (Tensor0SField.fromScalarField ∞ f hf) x
  simpa only [hempty, heval, Finset.univ_eq_empty, Finset.sum_empty, sub_zero] using hn.symm
end RicciFlow.Geometry.Operator

namespace RicciFlow.Geometry.Operator
/-- The canonical rough Laplacian on scalar tensors equals the scalar Laplacian. -/
theorem roughLap0SField_fromScalarField (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) :
    roughLap0SField g (Tensor0SField.fromScalarField ∞ f hf) x Fin.elim0 =
      laplacian (LeviCivita g) g f x := by
  rw [roughLap0SField_apply, metricNabla0S_fromScalarField, roughLap0STensor_apply]
  exact (scalarLap_smooth (metricCov g) (metricCov_smooth g) g
    (leviCivitaConnectionOfMetric_isMetricCompatible g) f hf (x := x)).symm
end RicciFlow.Geometry.Operator

namespace RicciFlow.Geometry.Operator
/-- Scalar multiplication satisfies the full rough tensor Laplacian product rule. -/
theorem roughLap0SField_smulByFun_apply {s : ℕ} {Idx : Type*}
    [Fintype Idx] [DecidableEq Idx] (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (A : Tensor0SField (I := I) (M := M) ∞ s) (x : M)
    (basis : Module.Basis Idx ℝ (TangentSpace I x))
    (horth : ∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0)
    (tail : Fin s → TangentSpace I x) :
    roughLap0SField g (tensor0SFieldSmulByFun ∞ f hf A) x tail =
      f x * roughLap0SField g A x tail + laplacian (LeviCivita g) g f x * A x tail +
      2 * ∑ i, mvfderiv (I := I) f x (basis i) *
        metricNabla0S g A x (Fin.cons (basis i) tail) := by
  have he : tensor0SFieldSmulByFun ∞ f hf A =
      tensor0SFieldProduct ∞ A (Tensor0SField.fromScalarField ∞ f hf) := by
    apply DFunLike.ext
    intro y
    apply tensor0SSpace_ext s y
    intro slots
    rw [tensor0SField_product_apply A (Tensor0SField.fromScalarField ∞ f hf) y slots]
    simp only [tensor0SField_smulByFun_apply, Tensor0SSpace.smul_apply,
      Tensor0SField.fromScalarField_apply, smul_eq_mul]
    change f y * A y slots = A y slots * f y
    ring
  rw [he]
  have h := congrArg (fun T : Tensor0SSpace s I x => T tail)
    (roughLap0SField_product g A (Tensor0SField.fromScalarField ∞ f hf) x basis horth)
  have htail : tail ∘ Fin.castAdd 0 = tail := rfl
  have hempty : tail ∘ Fin.natAdd s = (Fin.elim0 : Fin 0 → TangentSpace I x) :=
    Subsingleton.elim _ _
  simp only [Tensor0SSpace.add_apply, Tensor0SSpace.product_apply,
    Tensor0SSpace.smul_apply, Tensor0SSpace.sum_apply, Tensor0SField.fromScalarField_apply,
    htail, hempty, roughLap0SField_fromScalarField, metricNabla0S_fromScalarField,
    tensor0S_curry_apply_cons, smul_eq_mul] at h
  have hcons (i : Idx) : Fin.cons (basis i) (Fin.elim0 : Fin 0 → TangentSpace I x) =
      fun _ : Fin 1 => basis i := by ext k; fin_cases k; rfl
  simp only [duSec_apply f hf x, hcons, differential1FormFun_apply_eq_mvfderiv f x] at h
  rw [h]
  simp only [mul_comm]
end RicciFlow.Geometry.Operator
