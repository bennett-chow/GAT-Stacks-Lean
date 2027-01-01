module

public import GenericTypeI.Category.Access
public import GenericTypeI.Category.SmoothDependence
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.TensorForm
public import DifferentialGeometry.Geometry.Operator.LaplacianRegularity
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricContinuity
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Section 4: a hypothesis-decoupled proof of `thm:access`

This file formalizes the proof of Theorem `thm:access`
(`paper/generic-type-i.tex`, lines 585--658) from the manuscript's external analytic inputs:
the Fischer--Marsden adjoint identity, the linearized Ricci--DeTurck flow and its adjoint
pairing, Kotschwar's backward uniqueness theorem, and smooth dependence of the nonlinear
Ricci--DeTurck flow on finitely many initial parameters.

The internal steps are proved here: the Fischer--Marsden tensor
`B = Hess ψ - (Δψ)g - ψ Ric`, the dual-annihilator argument, and the reduction to the
finite-dimensional inverse function theorem.  The trace identity `(1-n)Δψ = Rψ`, the
pathwise ODE uniqueness and the finite-dimensional inverse-function core are reused from
`GenericTypeI.Category.SmoothDependence` and `GenericTypeI.Category.Access`, where they are
proved unconditionally.  No unproved assumptions or axioms are used.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace GenericTypeI

open Bundle MeasureTheory Set
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology BigOperators
open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.SpaceOfMetrics
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- Pointwise scalar multiplication of a smooth `(0,2)`-tensor field by a function. -/
def smulTensor02 (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) (∞ : ℕ∞ω) φ)
    (T : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : ℕ∞ω)) 2) :
    Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : ℕ∞ω)) 2 :=
  ⟨fun x => φ x • T x, hφ.smul_section T.contMDiff⟩

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M] in
@[simp] lemma smulTensor02_apply (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) (∞ : ℕ∞ω) φ)
    (T : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : ℕ∞ω)) 2) (x : M) (v w : TangentSpace I x) :
    smulTensor02 (I := I) φ hφ T x (vec2 (I := I) v w) =
      φ x * T x (vec2 (I := I) v w) := by
  rfl

/-- The Fischer--Marsden adjoint tensor `B = ∇²ψ - (Δψ)g - ψ Ric`
(`paper/generic-type-i.tex`, line 648), for a smooth function `ψ`, as a smooth `(0,2)`-tensor
field.  The pointwise formula is the primary definition; `fischerMarsdenSymmTensor` below
bundles it as a symmetric field for the backward adjoint flow. -/
noncomputable def fischerMarsdenTensorFun
    (g : SmoothRiemannianMetric I M) (ψ : M → ℝ)
    (hψ : ContMDiff I 𝓘(ℝ, ℝ) (∞ : ℕ∞ω) ψ) :
    Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : ℕ∞ω)) 2 :=
  hessianSec (I := I) (metricCov (I := I) g) (metricCov_smooth (I := I) g)
      ψ hψ
    - smulTensor02 (I := I)
        (fun x => laplacian (I := I) (leviCivitaConnection (I := I) g) g ψ x)
        (contMDiff_laplacian_leviCivita (I := I) g hψ)
        (g.toSymmTensor02Field.toTensor0SField)
    - smulTensor02 (I := I) ψ hψ (metricRicci (I := I) g)

/-- Bundled form of the Fischer--Marsden tensor for a smooth map `ψ : C^∞(M)`. -/
noncomputable def fischerMarsdenTensor
    (g : SmoothRiemannianMetric I M) (ψ : C^∞⟮I, M; ℝ⟯) :
    Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : ℕ∞ω)) 2 :=
  fischerMarsdenTensorFun (I := I) g (ψ : M → ℝ) ψ.contMDiff

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] in
/-- Pointwise value of the Fischer--Marsden tensor:
`B(v,w) = ∇²ψ(v,w) - Δψ g(v,w) - ψ Ric(v,w)` (`paper/generic-type-i.tex`, line 648). -/
lemma fischerMarsdenTensorFun_apply
    (g : SmoothRiemannianMetric I M) (ψ : M → ℝ)
    (hψ : ContMDiff I 𝓘(ℝ, ℝ) (∞ : ℕ∞ω) ψ) (x : M)
    (v w : TangentSpace I x) :
    fischerMarsdenTensorFun (I := I) g ψ hψ x (vec2 (I := I) v w) =
      hessFun (I := I) g ψ x v w
        - laplacian (I := I) (leviCivitaConnection (I := I) g) g ψ x *
            g.inner x v w
        - ψ x * ricciTensor (I := I) g x v w := by
  change hessianSec (I := I) (metricCov (I := I) g) (metricCov_smooth (I := I) g)
      ψ hψ x (vec2 (I := I) v w)
    - smulTensor02 (I := I)
        (fun x => laplacian (I := I) (leviCivitaConnection (I := I) g) g ψ x)
        (contMDiff_laplacian_leviCivita (I := I) g hψ)
        (g.toSymmTensor02Field.toTensor0SField) x (vec2 (I := I) v w)
    - smulTensor02 (I := I) ψ hψ (metricRicci (I := I) g)
        x (vec2 (I := I) v w) =
      hessFun (I := I) g ψ x v w
        - laplacian (I := I) (leviCivitaConnection (I := I) g) g ψ x *
            g.inner x v w
        - ψ x * ricciTensor (I := I) g x v w
  rw [DifferentialGeometry.Geometry.hessianSec_metricCov_eq_hessFun (I := I) g hψ x v w]
  have hg : (g.toSymmTensor02Field.toTensor0SField x) (vec2 (I := I) v w) =
      g.inner x v w := by
    have hvec : vec2 (I := I) v w = ![v, w] := by
      funext i
      fin_cases i <;> rfl
    rw [hvec]
    exact g.toSymmTensor02Field_apply x v w
  simp [metricRicci_apply, metricRicciAt_apply_eq_ricciTensor, hg]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] in
/-- Symmetry of the Fischer--Marsden tensor in its two arguments. -/
lemma fischerMarsdenTensorFun_symm
    (g : SmoothRiemannianMetric I M) (ψ : M → ℝ)
    (hψ : ContMDiff I 𝓘(ℝ, ℝ) (∞ : ℕ∞ω) ψ) (x : M)
    (v w : TangentSpace I x) :
    fischerMarsdenTensorFun (I := I) g ψ hψ x (vec2 (I := I) v w) =
      fischerMarsdenTensorFun (I := I) g ψ hψ x (vec2 (I := I) w v) := by
  rw [fischerMarsdenTensorFun_apply (I := I) g ψ hψ x v w,
    fischerMarsdenTensorFun_apply (I := I) g ψ hψ x w v]
  have hh := (hessFun_symm_of_boundaryless (I := I) g hψ) x v w
  have hg := g.symm x v w
  have hr := ricciTensor_symm (I := I) g x v w
  rw [hh, hg, hr]

/-- Bundle a smooth `(0,2)`-tensor field as a symmetric tensor field, given symmetry of its
pointwise values in the `vec2` presentation. -/
def symmTensor02OfTensor
    (T : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : ℕ∞ω)) 2)
    (hT : ∀ (x : M) (v w : TangentSpace I x),
      T x (vec2 (I := I) v w) = T x (vec2 (I := I) w v)) :
    SymmTensor02Field I M where
  toTensor0SField := T
  symm' := by
    intro x v w
    have hv : vec2 (I := I) v w = ![v, w] := by
      funext i
      fin_cases i <;> rfl
    have hw : vec2 (I := I) w v = ![w, v] := by
      funext i
      fin_cases i <;> rfl
    rw [← hv, ← hw]
    exact hT x v w

/-- The Fischer--Marsden tensor as a symmetric `(0,2)`-tensor field. -/
noncomputable def fischerMarsdenSymmTensor
    (g : SmoothRiemannianMetric I M) (ψ : M → ℝ)
    (hψ : ContMDiff I 𝓘(ℝ, ℝ) (∞ : ℕ∞ω) ψ) : SymmTensor02Field I M :=
  symmTensor02OfTensor (I := I) (fischerMarsdenTensorFun (I := I) g ψ hψ)
    (fischerMarsdenTensorFun_symm (I := I) g ψ hψ)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] in
@[simp] lemma fischerMarsdenSymmTensor_toTensor0SField
    (g : SmoothRiemannianMetric I M) (ψ : M → ℝ)
    (hψ : ContMDiff I 𝓘(ℝ, ℝ) (∞ : ℕ∞ω) ψ) :
    (fischerMarsdenSymmTensor (I := I) g ψ hψ).toTensor0SField =
      fischerMarsdenTensorFun (I := I) g ψ hψ := rfl

section Pairing

/-- The `L²` pairing of symmetric `(0,2)`-tensors against the fixed terminal density, used for
the adjoint equation (`paper/generic-type-i.tex`, line 648). -/
def tensorPairing (g : SmoothRiemannianMetric I M)
    (A B : SymmTensor02Field I M) : ℝ :=
  letI : MeasurableSpace M := borel M
  ∫ x, inner0S (I := I) g x 2 (A.toTensor0SField x) (B.toTensor0SField x)
    ∂riemannianVolumeMeasure (I := I) (M := M) g

/-- The `L²` pairing of the symmetric Fischer--Marsden tensor against a symmetric variation.
It is the same integral as `tensorPairing`, with the argument order used by the adjoint
identity. -/
def adjointPairing (g : SmoothRiemannianMetric I M)
    (B h : SymmTensor02Field I M) : ℝ :=
  letI : MeasurableSpace M := borel M
  ∫ x, inner0S (I := I) g x 2 (B.toTensor0SField x) (h.toTensor0SField x)
    ∂riemannianVolumeMeasure (I := I) (M := M) g

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [ConnectedSpace M] in
/-- Nondegeneracy of the `L²` pairing on symmetric two-tensors: a symmetric tensor whose
pairing with itself integrates to zero vanishes.  This is the elementary Hilbert-space step
used after Kotschwar's theorem in `paper/generic-type-i.tex`, line 650. -/
lemma tensorPairing_self_eq_zero (g : SmoothRiemannianMetric I M)
    (A : SymmTensor02Field I M) (h : tensorPairing (I := I) g A A = 0) : A = 0 := by
  let : MeasurableSpace M := borel M
  have hBorel : BorelSpace M := ⟨rfl⟩
  have hOpen : OpensMeasurableSpace M := inferInstance
  have hFin : IsFiniteMeasureOnCompacts
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  let f : M → ℝ := fun x =>
    inner0S (I := I) g x 2 (A.toTensor0SField x) (A.toTensor0SField x)
  have hcont : Continuous f :=
    inner0S_continuous (I := I) g A.toTensor0SField A.toTensor0SField
  have hnonneg : ∀ x, 0 ≤ f x := fun x => normSq0S_nonneg (I := I) g x 2 _
  have hPos : (riemannianVolumeMeasure (I := I) (M := M) g).IsOpenPosMeasure :=
    riemannianVolumeMeasure_isOpenPosMeasure (I := I) (M := M) g
  have hzero : ∀ x, f x = 0 := by
    intro x
    by_contra hx
    have hc : HasCompactSupport f := HasCompactSupport.of_compactSpace f
    have hposint : 0 < ∫ y, f y ∂riemannianVolumeMeasure (I := I) (M := M) g :=
      hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero
        (μ := riemannianVolumeMeasure (I := I) (M := M) g) hc hnonneg hx
    have hEq : (∫ y, f y ∂riemannianVolumeMeasure (I := I) (M := M) g) =
        tensorPairing (I := I) g A A := rfl
    rw [hEq, h] at hposint
    exact lt_irrefl 0 hposint
  apply SymmTensor02Field.ext_apply
  intro x v w
  have hx := hzero x
  have hA : A.toTensor0SField x = 0 :=
    (normSq0S_eq_zero_iff (I := I) g x 2 (A.toTensor0SField x)).mp hx
  have happ := congrArg (fun T => T (vec2 (I := I) v w)) hA
  have hvec : vec2 (I := I) v w = ![v, w] := by
    funext i
    fin_cases i <;> rfl
  have happ' : (A.toTensor0SField x) ![v, w] = 0 := by
    simpa [hvec] using happ
  have hzeroA : A.apply x v w = 0 := by
    simpa [SymmTensor02Field.apply] using happ'
  rw [hzeroA]
  rfl

end Pairing

/-- The algebraic data of the linearized Ricci--DeTurck flow and its backward adjoint on the
regular slab, together with conservation of the fixed `L²` pairing
(`paper/generic-type-i.tex`, lines 602--648).  The existence, smoothness and PDE for `U` and `W`
are the external linear parabolic input; only the properties used in the adjoint argument are
recorded here. -/
structure LinearizedFlow
    (g : SmoothRiemannianMetric I M) (t_star : ℝ) where
  /-- The forward linearized flow `U(t,0)h` with initial tensor `h`. -/
  U : SymmTensor02Field I M → ℝ → SymmTensor02Field I M
  /-- The backward adjoint flow `w(t)` with terminal value `B`. -/
  W : SymmTensor02Field I M → ℝ → SymmTensor02Field I M
  /-- The regular time is positive. -/
  time_pos : 0 < t_star
  /-- The forward flow starts at the initial tensor. -/
  U_zero : ∀ h, U h 0 = h
  /-- The backward flow ends at the terminal tensor. -/
  W_terminal : ∀ B, W B t_star = B
  /-- The fixed pairing `∫⟨U(t,0)h, w(t)⟩ dμ_*` is independent of `t`. -/
  pairing_const : ∀ (h B : SymmTensor02Field I M) {t : ℝ},
    t ∈ Icc (0 : ℝ) t_star →
      tensorPairing (I := I) g (U h t) (W B t) =
        tensorPairing (I := I) g h (W B 0)

/-- Algebraic sanity model for `LinearizedFlow`: the identity forward and backward maps
satisfy the recorded initial/terminal conditions and preserve the pairing.  This is not a
solution of the linearized PDE; it only witnesses that the structure is not vacuous. -/
def LinearizedFlow.id (g : SmoothRiemannianMetric I M) {t_star : ℝ} (ht : 0 < t_star) :
    LinearizedFlow (I := I) (M := M) g t_star where
  U h _ := h
  W B _ := B
  time_pos := ht
  U_zero := fun _ => rfl
  W_terminal := fun _ => rfl
  pairing_const := fun _ _ _ _ => rfl

/-- The specialization of Kotschwar's backward uniqueness theorem
(`Kotschwar`, Theorem 3, used at `paper/generic-type-i.tex`, lines 642--648) needed here:
a backward-adjoint solution which vanishes at the initial time has zero terminal value. -/
def KotschwarBackwardUniqueness {g : SmoothRiemannianMetric I M} {t_star : ℝ}
    (F : LinearizedFlow (I := I) (M := M) g t_star) : Prop :=
  ∀ B : SymmTensor02Field I M, F.W B 0 = 0 → B = 0

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [CompactSpace M] [ConnectedSpace M] in
/-- The identity model also witnesses non-vacuity of `KotschwarBackwardUniqueness`. -/
lemma kotschwarBackwardUniqueness_id (g : SmoothRiemannianMetric I M) {t_star : ℝ}
    (ht : 0 < t_star) :
    KotschwarBackwardUniqueness (I := I) (M := M) (LinearizedFlow.id (I := I) (M := M) g ht) := by
  intro B h
  change B = 0 at h
  exact h

/-- The Fischer--Marsden adjoint identity of `paper/generic-type-i.tex`, line 648, for the
finite family `ψ`: the `i`-th observation functional is the `L²` pairing of the variation with
`B_i = ∇²ψ_i - (Δψ_i)g - ψ_i Ric`.  The statement is given for every linear combination so that
the dual-annihilator argument can use it directly. -/
def FischerMarsdenFormula
    (g : SmoothRiemannianMetric I M) {t_star : ℝ} {m : ℕ}
    (ψ : Fin m → C^∞⟮I, M; ℝ⟯)
    (F : LinearizedFlow (I := I) (M := M) g t_star)
    (lin : SymmTensor02Field I M →ₗ[ℝ] (Fin m → ℝ)) : Prop :=
  ∀ (c : Fin m → ℝ) (h : SymmTensor02Field I M),
    (∑ i, c i * lin h i) =
      adjointPairing (I := I) g
        (fischerMarsdenSymmTensor (I := I) g (fun x => ∑ i, c i * ψ i x)
          (by
            refine ContMDiff.sum (t := Finset.univ) (f := fun i x => c i * ψ i x) ?_
            intro i _
            exact (contMDiff_const (c := c i)).mul (ψ i).contMDiff))
        (F.U h t_star)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] in
/-- A smooth function whose Fischer--Marsden tensor vanishes is an adjoint solution
(`paper/generic-type-i.tex`, line 648). -/
lemma isAdjointSolution_of_fischerMarsdenTensor_eq_zero
    (g : SmoothRiemannianMetric I M) (ψ : M → ℝ)
    (hψ : ContMDiff I 𝓘(ℝ, ℝ) (∞ : ℕ∞ω) ψ)
    (hB : fischerMarsdenTensorFun (I := I) g ψ hψ = 0) :
    IsAdjointSolution (I := I) g ψ := by
  intro x v w
  have h := congrArg
    (fun T : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : ℕ∞ω)) 2 => T x (vec2 (I := I) v w)) hB
  rw [fischerMarsdenTensorFun_apply (I := I) g ψ hψ x v w] at h
  simpa [IsAdjointSolution] using h

omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] in
/-- The dual-annihilator step of `paper/generic-type-i.tex`, lines 648--653: if a linear
combination of the observation functionals vanishes on every initial symmetric two-tensor,
then the corresponding combination of test functions satisfies the Fischer--Marsden adjoint
equation.  This uses the external Fischer--Marsden identity, the linearized flow pairing,
Kotschwar's backward uniqueness and the nondegeneracy of the `L²` pairing. -/
theorem fischerMarsdenAdjoint_of_linearizedFlow
    (g : SmoothRiemannianMetric I M) {t_star : ℝ} {m : ℕ}
    (ψ : Fin m → C^∞⟮I, M; ℝ⟯)
    (lin : SymmTensor02Field I M →ₗ[ℝ] (Fin m → ℝ))
    (F : LinearizedFlow (I := I) (M := M) g t_star)
    (hFM : FischerMarsdenFormula (I := I) g ψ F lin)
    (hK : KotschwarBackwardUniqueness (I := I) (M := M) F) :
    Adjoint.FischerMarsdenAdjoint (I := I) g ψ lin := by
  intro c hc
  let ψc : M → ℝ := fun x => ∑ i, c i * ψ i x
  have hψc : ContMDiff I 𝓘(ℝ, ℝ) (∞ : ℕ∞ω) ψc := by
    refine ContMDiff.sum (t := Finset.univ) (f := fun i x => c i * ψ i x) ?_
    intro i _
    exact (contMDiff_const (c := c i)).mul (ψ i).contMDiff
  let B : SymmTensor02Field I M := fischerMarsdenSymmTensor (I := I) g ψc hψc
  have hBpair : ∀ h : SymmTensor02Field I M,
      adjointPairing (I := I) g B (F.U h t_star) = 0 := by
    intro h
    rw [← hFM c h]
    exact hc h
  have hW0 : F.W B 0 = 0 := by
    have hvanish : ∀ h : SymmTensor02Field I M,
        tensorPairing (I := I) g h (F.W B 0) = 0 := by
      intro h
      have hpair := F.pairing_const h B (t := t_star) ⟨le_of_lt F.time_pos, le_rfl⟩
      have hterminal : tensorPairing (I := I) g (F.U h t_star) (F.W B t_star) =
          adjointPairing (I := I) g B (F.U h t_star) := by
        simp only [tensorPairing, adjointPairing, F.W_terminal B, inner0S_symm]
      have hzero : adjointPairing (I := I) g B (F.U h t_star) = 0 :=
        hBpair h
      rw [← hpair]
      exact hterminal.trans hzero
    have hself : tensorPairing (I := I) g (F.W B 0) (F.W B 0) = 0 :=
      hvanish (F.W B 0)
    have hzeroField := tensorPairing_self_eq_zero (I := I) g (F.W B 0) hself
    exact hzeroField
  have hBzero : B = 0 := hK B hW0
  have hBzero' : fischerMarsdenTensorFun (I := I) g ψc hψc = 0 := by
    have hcongr := congrArg SymmTensor02Field.toTensor0SField hBzero
    change fischerMarsdenTensorFun (I := I) g ψc hψc = 0 at hcongr
    exact hcongr
  have hsol : IsAdjointSolution (I := I) g ψc :=
    isAdjointSolution_of_fischerMarsdenTensor_eq_zero (I := I) g ψc hψc hBzero'
  simpa [ψc] using hsol

/-- Surjectivity of the observation differential, obtained from the dual-annihilator step and
the finite-dimensional duality argument (`paper/generic-type-i.tex`, lines 648--653). -/
theorem surjective_observationDifferential
    (g : SmoothRiemannianMetric I M) {t_star : ℝ} {m : ℕ}
    (ψ : Fin m → C^∞⟮I, M; ℝ⟯)
    (lin : SymmTensor02Field I M →ₗ[ℝ] (Fin m → ℝ))
    (hn : 2 ≤ Module.finrank ℝ E)
    (hψ : LinearIndependent ℝ (fun i => (ψ i : M → ℝ)))
    (hinterior : (interior (⋃ i : Fin m, tsupport (ψ i))ᶜ).Nonempty)
    (F : LinearizedFlow (I := I) (M := M) g t_star)
    (hFM : FischerMarsdenFormula (I := I) g ψ F lin)
    (hK : KotschwarBackwardUniqueness (I := I) (M := M) F) :
    Function.Surjective lin :=
  Adjoint.surjective_of_fischerMarsdenAdjoint (I := I) g hn ψ hψ hinterior lin
    (fischerMarsdenAdjoint_of_linearizedFlow (I := I) g ψ lin F hFM hK)

section Access

/-- The Euclidean model space of the three-manifold in `thm:access`. -/
abbrev AccessE3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The model with corners of the three-manifold in `thm:access`. -/
abbrev AccessI3 : ModelWithCorners ℝ AccessE3 AccessE3 := 𝓘(ℝ, AccessE3)

variable {N : Type u} [TopologicalSpace N] [ChartedSpace AccessE3 N]
  [IsManifold AccessI3 ∞ N] [CompactSpace N] [T2Space N] [ConnectedSpace N]

/-- Smooth dependence of the nonlinear Ricci--DeTurck flow on the finitely many initial
parameters `b ↦ g(0) + ∑ b_j v_j`, together with the identification of the derivative of the
observation map with the linearized functional `lin` (`paper/generic-type-i.tex`, lines
602--606 and 653--657).  This is the external quasilinear parabolic input; existence,
uniqueness and `C^∞` dependence are all part of the hypothesis, but the local diffeomorphism
conclusion is not. -/
def SmoothDeTurckFamily
    (g0 : Met AccessI3 N) (t_star : ℝ) {m : ℕ}
    (ψ : Fin m → C^∞⟮AccessI3, N; ℝ⟯)
    (lin : SymmTensor02Field AccessI3 N →ₗ[ℝ] (Fin m → ℝ)) : Prop :=
  ∀ v : Fin m → SymmTensor02Field AccessI3 N,
    ∃ (U : Set (Fin m → ℝ)) (_hU : IsOpen U) (_h0 : (0 : Fin m → ℝ) ∈ U)
      (hpos : ∀ b ∈ U, IsPosDefTensor02 (Bridge.initialTensor g0 v b))
      (G : (Fin m → ℝ) → ℝ → SmoothRiemannianMetric AccessI3 N),
      Bridge.IsAccessFamily g0 t_star v U hpos G ∧
      Bridge.SmoothAccessFamily t_star G U ∧
      (letI : MeasurableSpace N := borel N
       let obs := Bridge.accessObservation g0 t_star ψ G
       ContDiffOn ℝ ∞ obs U ∧
       HasFDerivAt obs
         (LinearMap.toContinuousLinearMap (lin.comp (Bridge.parameterLinearMap v))) 0)

/-- The analytic inputs of `thm:access` for one fixed manifold, reference metric, regular time
and finite family of test functions.  Each field is a separate external or internal input:
`lin` is the linearized observation functional, `fm` is the Fischer--Marsden adjoint identity,
`flow` and `kotschwar` are the linearized DeTurck flow with Kotschwar backward uniqueness, and
`smooth` is smooth dependence of the nonlinear flow. -/
structure AccessSetup
    (g0 : Met AccessI3 N) (t_star : ℝ) {m : ℕ}
    (ψ : Fin m → C^∞⟮AccessI3, N; ℝ⟯) where
  /-- The derivative of the terminal scalar-curvature observation functionals. -/
  lin : SymmTensor02Field AccessI3 N →ₗ[ℝ] (Fin m → ℝ)
  /-- The linearized Ricci--DeTurck flow and its backward adjoint pairing. -/
  flow : LinearizedFlow (I := AccessI3) (M := N)
    (maximalFlowMetric g0.toMetric t_star) t_star
  /-- Fischer--Marsden adjoint identity (`FM` §2 (2)--(3), p. 525) on the terminal slice. -/
  fm : FischerMarsdenFormula (I := AccessI3)
    (maximalFlowMetric g0.toMetric t_star) ψ flow lin
  /-- Kotschwar's backward uniqueness theorem (Theorem 3). -/
  kotschwar : KotschwarBackwardUniqueness (I := AccessI3) (M := N) flow
  /-- Smooth dependence of the nonlinear flow on the finite initial parameters. -/
  smooth : SmoothDeTurckFamily g0 t_star ψ lin

/-- The global hypothesis package: for every closed connected three-manifold, regular time and
finite family of linearly independent test functions (with an open complement of their
supports), the analytic inputs `AccessSetup` exist. -/
def AccessInputs : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace AccessE3 M]
    [IsManifold AccessI3 ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M],
    letI : IsManifold AccessI3 1 M :=
      IsManifold.of_le (I := AccessI3) (M := M) (n := (∞ : ℕ∞ω))
        (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    letI : MeasurableSpace M := borel M
    ∀ (g0 : Met AccessI3 M) (t_star : ℝ),
      0 < t_star → ENNReal.ofReal t_star < maximalTime g0.toMetric →
      ∀ (m : ℕ) (ψ : Fin m → C^∞⟮AccessI3, M; ℝ⟯),
        LinearIndependent ℝ (fun i => (ψ i : M → ℝ)) →
        (interior (⋃ i : Fin m, tsupport (ψ i))ᶜ).Nonempty →
        Nonempty (AccessSetup g0 t_star ψ)

/-- Construction of the monolithic analytic bridge from the decoupled inputs.  The only new
mathematical content is the dual-annihilator step `fischerMarsdenAdjoint_of_linearizedFlow`;
everything else is projection from the input package. -/
theorem linearizedVariationBridge_of_accessInputs (h : AccessInputs.{u}) :
    Bridge.LinearizedVariationBridge.{u} := by
  unfold Bridge.LinearizedVariationBridge
  intro M _top _chart _man _compact _t2 _conn
  let : IsManifold AccessI3 1 M :=
    IsManifold.of_le (I := AccessI3) (M := M) (n := (∞ : ℕ∞ω))
      (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  let : MeasurableSpace M := borel M
  intro g0 t_star htstar hT m ψ hψ hinterior
  obtain ⟨A⟩ := h M g0 t_star htstar hT m ψ hψ hinterior
  refine ⟨A.lin, ?_, ?_⟩
  · exact fischerMarsdenAdjoint_of_linearizedFlow
      (maximalFlowMetric g0.toMetric t_star) ψ A.lin A.flow A.fm A.kotschwar
  · intro v
    exact A.smooth v

/-- Hypothesis-decoupled proof of Theorem `thm:access`
(`paper/generic-type-i.tex`, lines 585--658).  The external inputs are the Fischer--Marsden
adjoint identity, the linearized DeTurck flow with Kotschwar backward uniqueness, and smooth
dependence of the nonlinear DeTurck flow.  The internal adjoint/surjectivity and
inverse-function-theorem steps are proved in this file. -/
theorem thmAccess_of (h : AccessInputs.{u}) : ThmAccessStatement.{u} :=
  Bridge.thmAccess_of_linearizedVariation (linearizedVariationBridge_of_accessInputs h)

end Access

end GenericTypeI

