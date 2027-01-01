/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Connection.ConnectionForm.Curvature
import DifferentialGeometry.Geometry.Connection.Trivial
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Local determinant connections

The trace of a complex matrix connection form defines the connection form in
its determinant frame. These results concern first-order differential operators
and their commutator curvature. The global construction in
`AnticanonicalRegularity` uses the holomorphic tangent atlas.
-/

noncomputable section
open scoped BigOperators Matrix.Norms.Elementwise
namespace RicciFlow.Geometry.Kahler
namespace DeterminantConnection
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {n : Type*} [Fintype n]

/-- Real-linear trace on complex matrices. -/
def traceCLM : Matrix n n ℂ →L[ℝ] ℂ :=
  (Matrix.traceLinearMap n ℝ ℂ).toContinuousLinearMap

@[simp] theorem traceCLM_apply (A : Matrix n n ℂ) :
    traceCLM A = Matrix.trace A := rfl

/-- Trace connection one-form in the determinant frame. -/
def traceForm (A : V → V →L[ℝ] Matrix n n ℂ) (x : V) : V →L[ℝ] ℂ :=
  traceCLM.comp (A x)

/-- Curvature matrix, with convention `R(X,Y) = ∇X∇Y - ∇Y∇X`. -/
def curvature (A : V → V →L[ℝ] Matrix n n ℂ) (x X Y : V) : Matrix n n ℂ :=
  fderiv ℝ A x X Y - fderiv ℝ A x Y X + A x X * A x Y - A x Y * A x X

/-- Scalar curvature of a line connection form. -/
def lineCurvature (a : V → V →L[ℝ] ℂ) (x X Y : V) : ℂ :=
  fderiv ℝ a x X Y - fderiv ℝ a x Y X

private theorem fderiv_traceForm (A : V → V →L[ℝ] Matrix n n ℂ)
    {x : V} (hA : DifferentiableAt ℝ A x) (X Y : V) :
    fderiv ℝ (traceForm A) x X Y = Matrix.trace (fderiv ℝ A x X Y) := by
  change fderiv ℝ (fun y => traceCLM.comp (A y)) x X Y = _
  have h := ((hasFDerivAt_const (traceCLM (n := n)) x).clm_comp hA.hasFDerivAt).fderiv
  have h' := congrArg (fun L => L X Y) h
  change fderiv ℝ (fun y => traceCLM.comp (A y)) x X Y =
    traceCLM (fderiv ℝ A x X Y) + (0 : Matrix n n ℂ →L[ℝ] ℂ) (A x Y) at h'
  simpa only [zero_apply, map_zero, add_zero, traceCLM_apply] using h'

/-- Curvature of the determinant coefficient connection is the trace of matrix curvature. -/
theorem lineCurvature_traceForm (A : V → V →L[ℝ] Matrix n n ℂ)
    {x : V} (hA : DifferentiableAt ℝ A x) (X Y : V) :
    lineCurvature (traceForm A) x X Y = Matrix.trace (curvature A x X Y) := by
  simp only [lineCurvature, fderiv_traceForm A hA, curvature, Matrix.trace_sub,
    Matrix.trace_add]
  rw [Matrix.trace_mul_comm (A x Y) (A x X)]
  abel

/-- First-order local line connection on scalar coefficients. -/
def covDeriv (a : V → V →L[ℝ] ℂ) (s : V → ℂ) (X x : V) : ℂ :=
  fderiv ℝ s x X + a x X * s x

/-- Matrix connection induced on determinant coefficients. -/
def determinantCovDeriv (A : V → V →L[ℝ] Matrix n n ℂ)
    (s : V → ℂ) (X x : V) : ℂ := covDeriv (traceForm A) s X x

/-- Multiplication-valued connection one-form on the trivial complex line. -/
def scalarEndomorphismForm (a : V → V →L[ℝ] ℂ) (x : V) :
    V →L[ℝ] ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ).comp (a x)

private theorem fderiv_scalarEndomorphismForm (a : V → V →L[ℝ] ℂ)
    {x : V} (ha : DifferentiableAt ℝ a x) (X Y : V) (z : ℂ) :
    fderiv ℝ (scalarEndomorphismForm a) x X Y z = fderiv ℝ a x X Y * z := by
  change fderiv ℝ (fun y => (ContinuousLinearMap.mul ℝ ℂ).comp (a y)) x X Y z = _
  rw [fderiv_clm_comp (differentiableAt_const (ContinuousLinearMap.mul ℝ ℂ)) ha]
  simp [ContinuousLinearMap.compL_apply]

/-- Curvature is the commutator of the actual local coefficient operator. -/
theorem covDeriv_commutator (a : V → V →L[ℝ] ℂ) {s : V → ℂ} {x : V}
    (ha : DifferentiableAt ℝ a x) (hs : ContDiffAt ℝ 2 s x) (X Y : V) :
    covDeriv a (covDeriv a s Y) X x - covDeriv a (covDeriv a s X) Y x =
      lineCurvature a x X Y * s x := by
  have hA : DifferentiableAt ℝ (scalarEndomorphismForm a) x :=
    (differentiableAt_const (ContinuousLinearMap.mul ℝ ℂ)).clm_comp ha
  have h := DifferentialGeometry.Geometry.Connection.connectionFormCovDeriv_commutator hA hs X Y
  change covDeriv a (covDeriv a s Y) X x - covDeriv a (covDeriv a s X) Y x = _ at h
  rw [h]
  simp only [DifferentialGeometry.Geometry.Connection.connectionFormCurvature,
    fderiv_scalarEndomorphismForm a ha, scalarEndomorphismForm,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', lineCurvature]
  ring

/-- The determinant coefficient operator has trace curvature. -/
theorem determinantCovDeriv_commutator (A : V → V →L[ℝ] Matrix n n ℂ)
    {s : V → ℂ} {x : V} (hA : DifferentiableAt ℝ A x)
    (hs : ContDiffAt ℝ 2 s x) (X Y : V) :
    determinantCovDeriv A (determinantCovDeriv A s Y) X x -
      determinantCovDeriv A (determinantCovDeriv A s X) Y x =
        Matrix.trace (curvature A x X Y) * s x := by
  have ha : DifferentiableAt ℝ (traceForm A) x := (differentiableAt_const traceCLM).clm_comp hA
  exact (covDeriv_commutator (traceForm A) ha hs X Y).trans
    (congrArg (fun z => z * s x) (lineCurvature_traceForm A hA X Y))

/-- Connection form after changing a local line frame by the nonzero scalar `g`. -/
def gaugeForm (a : V → V →L[ℝ] ℂ) (g : V → ℂ) (x : V) : V →L[ℝ] ℂ :=
  a x + (g x)⁻¹ • fderiv ℝ g x

/-- The local line operators transform as a connection under a change of frame. -/
theorem covDeriv_changeFrame (a : V → V →L[ℝ] ℂ) {g s : V → ℂ} {x : V}
    (hg : DifferentiableAt ℝ g x) (hs : DifferentiableAt ℝ s x)
    (hgn : g x ≠ 0) (X : V) :
    covDeriv a (fun y => g y * s y) X x =
      g x * covDeriv (gaugeForm a g) s X x := by
  simp only [covDeriv, fderiv_fun_mul hg hs, add_apply,
    gaugeForm, smul_apply,
    smul_eq_mul]
  field_simp
  ring

section Bundled
open scoped Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- The genuine covariant derivative on a trivial complex line, over a real base,
with complex multiplication connection one-form `a`. -/
def lineCovariantDerivative (a : ∀ x : M, TangentSpace I x →L[ℝ] ℂ) :
    CovariantDerivative I ℂ (Bundle.Trivial M ℂ) where
  toFun s x := mvfderiv I s x + (a x).smulRight (s x)
  isCovariantDerivativeOnUniv := by
    constructor
    · intro s t x hs ht hx
      have hs' : MDifferentiableAt I 𝓘(ℝ, ℂ) s x :=
        (mdifferentiableAt_section (F := ℂ) (E := Bundle.Trivial M ℂ) I s).mp hs
      have ht' : MDifferentiableAt I 𝓘(ℝ, ℂ) t x :=
        (mdifferentiableAt_section (F := ℂ) (E := Bundle.Trivial M ℂ) I t).mp ht
      ext X
      simp only [mvfderiv_add hs' ht', add_apply, ContinuousLinearMap.smulRight_apply,
        Pi.add_apply, smul_eq_mul]
      ring
    · intro s g x hs hg hx
      have hs' : MDifferentiableAt I 𝓘(ℝ, ℂ) s x :=
        (mdifferentiableAt_section (F := ℂ) (E := Bundle.Trivial M ℂ) I s).mp hs
      have hsm : (g • s) x = g x • s x := rfl
      ext X
      simp only [mvfderiv_smul hg hs', hsm, add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply]
      simp only [smul_eq_mul, Complex.real_smul]
      ring

@[simp] theorem lineCovariantDerivative_apply
    (a : ∀ x : M, TangentSpace I x →L[ℝ] ℂ) (s : M → ℂ)
    (x : M) (X : TangentSpace I x) :
    lineCovariantDerivative I M a s x X = mvfderiv I s x X + a x X * s x := rfl

end Bundled
end DeterminantConnection
end RicciFlow.Geometry.Kahler
