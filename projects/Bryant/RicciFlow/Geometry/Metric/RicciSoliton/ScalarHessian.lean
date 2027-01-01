/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Identities
import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Norm.Product

/-! # The actual scalar Hessian of a gradient Ricci soliton

The public formula differentiates the actual scalar-curvature identity, retaining
both the derivative of Ricci and the derivative of the potential gradient.
The tensor product-rule proof is adapted from the pinned foundation's private
`gradientRicciSoliton_hessian_scalar` in `WeightedRicci.lean` (10ddf1a).
No reference to a mangled private declaration is used.
-/

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Geometry
open Connection Curvature Operator
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Tensor.RicciIdentity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]

/-- Actual scalar-Hessian product rule for every gradient Ricci soliton, in the
convention `Ric + Hess f = (σ / 2) g`. All geometric derivatives are canonical. -/
theorem gradientRicciSoliton_hessFun_scalar
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯} {σ : Real}
    (h : gradientRicciSoliton (I := I) g f σ) (x : M)
    (X Y : TangentSpace I x) :
    let cov := LeviCivita (I := I) g
    let hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞ := by
      simpa [cov, LeviCivita] using
        (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
          (I := I) (M := M) g)
    let Ric := metricRicci (I := I) (M := M) g
    let nablaRic := totalNabla0S (I := I) 2 cov Ric
      (totalNabla0S_regularity (I := I) 2 cov hcov Ric)
    let gradSection := gradG (I := I) g f
    hessFun g (fun y => metricScalarAt g y) x X Y =
      2 * (nablaRic x (vec3 (I := I) X (gradSection x) Y) +
        Ric x (vec2 (I := I) (cov gradSection x X) Y)) := by
  let cov := LeviCivita (I := I) g
  let hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞ := by
    simpa [cov, LeviCivita] using
      (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) g)
  let scalar : M -> Real := fun y => metricScalarAt (I := I) (M := M) g y
  let hscalar := metricScalar_smooth (I := I) (M := M) g
  let HessScalar := hessianSec (I := I) cov hcov scalar hscalar
  let Ric := metricRicci (I := I) (M := M) g
  let nablaRic := totalNabla0S (I := I) 2 cov Ric
    (totalNabla0S_regularity (I := I) 2 cov hcov Ric)
  let gradSection := gradG (I := I) g f
  have hfield : duSec (I := I) scalar hscalar =
      (2 : Real) • partialEval0SField (I := I) Ric gradSection := by
    apply ContMDiffSection.ext
    intro y
    ext slots
    have hslots : slots = fun _ : Fin 1 => slots 0 := by
      funext q
      fin_cases q
      rfl
    rw [hslots]
    rw [duSec_apply, ContMDiffSection.coe_smul, Pi.smul_apply]
    change differential1FormFun (I := I) scalar y
        (fun _ : Fin 1 => slots 0) =
      (2 • partialEval0SField (I := I) Ric gradSection y)
        (fun _ : Fin 1 => slots 0)
    rw [Tensor0SSpace.smul_apply, partialEval0SField_apply,
      tensor0S_curry_one_apply]
    change differential1FormFun (I := I) scalar y
        (fun _ : Fin 1 => slots 0) =
      2 * metricRicciAt (I := I) (M := M) g y
        (vec2 (I := I) (gradSection y) (slots 0))
    rw [metricRicciAt_apply_eq_ricciTensor]
    simpa [scalar, gradSection] using
      gradientRicciSoliton_differential_scalar (I := I) h y (slots 0)
  obtain ⟨Xsec, hXsec⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x X
  have hder := congrArg
    (fun A => nabla0SFun (I := I) 1 cov Xsec A x) hfield
  rw [nabla0SFun_smul (I := I)] at hder
  have hderEval := congrArg (fun A => A (fun _ : Fin 1 => Y)) hder
  have hleft :
      nabla0SFun (I := I) 1 cov Xsec (duSec (I := I) scalar hscalar) x
          (fun _ : Fin 1 => Y) =
        HessScalar x (vec2 (I := I) X Y) := by
    have hHess := hessianSec_realizesAt (I := I) cov hcov scalar hscalar x
    have hreal := hHess Xsec Y
    simpa [nablaDuAt, hXsec, HessScalar] using hreal.symm
  have hNablaRic : TotalNabla0SRealizes (I := I) 2 cov Ric nablaRic :=
    totalNabla0S_realizes (I := I) 2 cov Ric _
  have hrightTensor := nabla_partialEval0S (I := I) cov Ric nablaRic
    hNablaRic Xsec gradSection x
  have hright := congrArg (fun A => A (fun _ : Fin 1 => Y)) hrightTensor
  have hright' :
      nabla0SFun (I := I) 1 cov Xsec
          (partialEval0SField (I := I) Ric gradSection) x
          (fun _ : Fin 1 => Y) =
        nablaRic x (vec3 (I := I) X (gradSection x) Y) +
          Ric x (vec2 (I := I) (cov gradSection x X) Y) := by
    rw [hXsec] at hright
    rw [Tensor0SSpace.add_apply, freezeFirstTwoArgs0S_apply,
      tensor0S_curry_one_apply] at hright
    have hfirst :
        metricTraceInput (I := I) X (gradSection x) (fun _ : Fin 1 => Y) =
          vec3 (I := I) X (gradSection x) Y := by
      funext q
      fin_cases q <;> rfl
    rw [hfirst] at hright
    exact hright
  rw [Tensor0SSpace.smul_apply, hleft, hright'] at hderEval
  have hHess : HessScalar x (vec2 (I := I) X Y) =
      hessFun g (fun y => metricScalarAt g y) x X Y := by
    rw [hessSec_inner_cov (I := I) cov hcov g (LeviCivita_isMetricCompatible g)
      scalar hscalar x X Y, hessFun_eq_cov_grad g hscalar x X Y]
    rfl
  rw [hHess] at hderEval
  exact hderEval

/-- At a critical point of the soliton potential, the derivative-of-Ricci term
vanishes. The remaining term uses the actual derivative of the actual gradient. -/
theorem gradientRicciSoliton_hessFun_scalar_of_grad_eq_zero
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯} {σ : ℝ}
    (hsol : gradientRicciSoliton g f σ) {x : M} (hcrit : gradFun g f x = 0)
    (X Y : TangentSpace I x) :
    hessFun g (fun y => metricScalarAt g y) x X Y =
      2 * ricciTensor g x ((LeviCivita g) (fun y => gradFun g f y) x X) Y := by
  have hh := gradientRicciSoliton_hessFun_scalar hsol x X Y
  dsimp only at hh
  have hz (T : Tensor0SSpace (𝕜 := ℝ) (I := I) 3 x) :
      T (vec3 (I := I) X 0 Y) = 0 := T.map_coord_zero (i := 1) rfl
  simp only [grad_g_apply, hcrit, hz, zero_add] at hh
  rw [metricRicci_apply, metricRicciAt_apply_eq_ricciTensor] at hh
  exact hh

/-- Scalar criticality follows from criticality of the actual soliton potential. -/
theorem gradientRicciSoliton_mvfderiv_scalar_eq_zero
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯} {σ : ℝ}
    (hsol : gradientRicciSoliton g f σ) {x : M} (hcrit : gradFun g f x = 0) :
    mvfderiv I (fun y => metricScalarAt g y) x = 0 := by
  ext v
  change mvfderiv I (fun y => metricScalarAt g y) x v = 0
  have hh := gradientRicciSoliton_differential_scalar hsol x v
  rw [hcrit] at hh
  simpa only [differential1FormFun_apply_eq_mvfderiv, map_zero,
    zero_apply, mul_zero] using hh

/-- The scalar Hessian at an isotropic critical point, with the exact general
soliton coefficient. This includes shrinkers, steady solitons and expanders. -/
theorem gradientRicciSoliton_hessFun_scalar_of_isotropic_critical
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯} {σ c : ℝ}
    (hsol : gradientRicciSoliton g f σ) {x : M} (hcrit : gradFun g f x = 0)
    (hRic : ∀ v w : TangentSpace I x, ricciTensor g x v w = c * g.inner x v w)
    (X Y : TangentSpace I x) :
    hessFun g (fun y => metricScalarAt g y) x X Y =
      2 * c * (σ / 2 - c) * g.inner x X Y := by
  rw [gradientRicciSoliton_hessFun_scalar_of_grad_eq_zero hsol hcrit,
    hRic, ← hessFun_eq_cov_grad g f.contMDiff]
  have hs := hsol x X Y
  rw [hRic] at hs
  rw [show hessFun g f x X Y = (σ / 2 - c) * g.inner x X Y by linarith]
  ring

/-- In the steady convention, the exact isotropic critical scalar Hessian is
minus twice the square of the Ricci coefficient times the metric. -/
theorem steadySoliton_hessFun_scalar_of_isotropic_critical
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯} {c : ℝ}
    (hsol : gradientRicciSoliton g f 0) {x : M} (hcrit : gradFun g f x = 0)
    (hRic : ∀ v w : TangentSpace I x, ricciTensor g x v w = c * g.inner x v w)
    (X Y : TangentSpace I x) :
    hessFun g (fun y => metricScalarAt g y) x X Y =
      -(2 * c ^ 2) * g.inner x X Y := by
  rw [gradientRicciSoliton_hessFun_scalar_of_isotropic_critical hsol hcrit hRic]
  ring

end DifferentialGeometry.Geometry
