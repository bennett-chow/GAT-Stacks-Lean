module

public import DifferentialGeometry.Geometry.Metric.RicciSoliton.Defs
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.Identities
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Soliton.Canonical
public import DifferentialGeometry.Geometry.Metric.Completeness
public import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
public import DifferentialGeometry.Geometry.Operator.Hessian.Basic
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Gradient

/-!
# Steady gradient Ricci solitons and their canonical Ricci flow

This file formalizes the steady (`lambda = 0`) case of a gradient Ricci soliton in the sign
convention used in the manuscript `generic-type-i.tex`:

* `IsSteadyGradientRicciSoliton h f` says that `h` is complete and `Ric_h = Hess_h f`
  (manuscript line 865, `\nabla^2 f = \Ric`).
* `steadyFlow h f hsol s` is the canonical Ricci flow of a steady soliton,
  `h(s) = phi_s^* h`, where `phi_s` is the flow of the gradient field `-grad f`.
  It satisfies `d/ds h(s) = -2 Ric_{h(s)}` and is defined for all `s : Real`.

DG's `gradientRicciSoliton` uses the standard convention
`Ric_g + Hess_g f = (sigma / 2) g`.  Thus our `Ric = Hess f` is exactly DG's
`gradientRicciSoliton g (-f) 0`, and DG's canonical-flow construction applies verbatim with
`sigma = 0`; `canonicalTimeDomain 0 = univ`.  This is the reason for the sign of the vector
field `-grad f` in the flow below.

The two standard identities are proved from DG's soliton identities:
`R + |grad f|^2` is constant and `dR = -2 Ric(grad f, .)`.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Soliton

open DifferentialGeometry
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection

section HessianNeg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E] [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem hessFun_neg (g : SmoothRiemannianMetric I M) (f : M → Real) :
    hessFun (I := I) g (fun y => - f y) = - hessFun (I := I) g f := by
  have h : (fun y : M => - f y) = (-1 : Real) • f := by
    funext y
    simp
  rw [h, hessFun_smul]
  ext x v w
  simp

end HessianNeg

section Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E] [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

/-- A complete steady gradient Ricci soliton in the manuscript's sign convention:
`Ric_h = Hess_h f`.  Manuscript line 865 writes `\nabla^2 f = \Ric`; the completeness
condition is part of the definition in the packet. -/
def IsSteadyGradientRicciSoliton
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; Real⟯) : Prop :=
  RiemannianMetricComplete (I := I) g ∧
    ∀ x : M, ∀ v w : TangentSpace I x,
      ricciTensor (I := I) g x v w = hessFun (I := I) g f x v w

/-- The pointwise soliton equation of a steady gradient Ricci soliton. -/
theorem isSteadyGradientRicciSoliton_equation
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : IsSteadyGradientRicciSoliton (I := I) g f)
    (x : M) (v w : TangentSpace I x) :
    ricciTensor (I := I) g x v w = hessFun (I := I) g f x v w :=
  h.2 x v w

/-- The bridge to DG's `gradientRicciSoliton`: `Ric = Hess f` is DG's
`Ric + Hess (-f) = 0`. -/
theorem isSteadyGradientRicciSoliton_to_gradientRicciSoliton_neg
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : IsSteadyGradientRicciSoliton (I := I) g f) :
    gradientRicciSoliton (I := I) g (-f) 0 := by
  intro x v w
  have hcoe : (⇑(-f) : M → Real) = fun y => - f y := rfl
  rw [hcoe, hessFun_neg]
  simp only [zero_div, zero_mul, Pi.neg_apply, LinearMap.neg_apply]
  linarith [h.2 x v w]

/-- Conversely, DG's `gradientRicciSoliton g (-f) 0` together with completeness is our
steady soliton predicate. -/
theorem isSteadyGradientRicciSoliton_of_gradientRicciSoliton_neg
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (h : gradientRicciSoliton (I := I) g (-f) 0) :
    IsSteadyGradientRicciSoliton (I := I) g f := by
  refine ⟨hcomplete, ?_⟩
  intro x v w
  have hcoe : (⇑(-f) : M → Real) = fun y => - f y := rfl
  have hx := h x v w
  rw [hcoe, hessFun_neg] at hx
  simp only [zero_div, zero_mul, Pi.neg_apply, LinearMap.neg_apply] at hx
  linarith

/-- The two descriptions of a steady gradient Ricci soliton are equivalent. -/
theorem isSteadyGradientRicciSoliton_iff_gradientRicciSoliton_neg
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯} :
    IsSteadyGradientRicciSoliton (I := I) g f ↔
      RiemannianMetricComplete (I := I) g ∧
        gradientRicciSoliton (I := I) g (-f) 0 := by
  constructor
  · intro h
    exact ⟨h.1, isSteadyGradientRicciSoliton_to_gradientRicciSoliton_neg h⟩
  · rintro ⟨hcomplete, h⟩
    exact isSteadyGradientRicciSoliton_of_gradientRicciSoliton_neg hcomplete h


/-- A steady gradient Ricci soliton is invariant under positive rescaling of the metric.
The potential is unchanged: both `Ric` and `Hess` are unchanged by a constant scaling of the
metric.  This is the metric part of the sanity check in the Bryant packet. -/
theorem isSteadyGradientRicciSoliton_scaleMetric_iff
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (c : Real) (hc : 0 < c) :
    IsSteadyGradientRicciSoliton (I := I) (scaleMetric (I := I) c hc g) f ↔
      IsSteadyGradientRicciSoliton (I := I) g f := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · exact RiemannianMetricComplete.of_lower h.1 (inv_pos.mpr hc) (fun x v => by
        rw [scaleMetric_inner]
        field_simp [ne_of_gt hc]
        exact le_rfl)
    · intro x v w
      have hx := h.2 x v w
      rwa [ricciTensor_scaleMetric, hessFun_scaleMetric] at hx
  · intro h
    refine ⟨RiemannianMetricComplete.scaleMetric h.1 c hc, ?_⟩
    intro x v w
    rw [ricciTensor_scaleMetric, hessFun_scaleMetric]
    exact h.2 x v w

end Basic

section Identities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E] [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

/-- The first standard identity: for a steady gradient Ricci soliton,
`R + |grad f|^2` is constant (manuscript line 865). -/
theorem isSteadyGradientRicciSoliton_scalar_add_normGradSq_constant
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯} [ConnectedSpace M]
    (h : IsSteadyGradientRicciSoliton (I := I) g f) :
    ∃ C : Real, ∀ x : M,
      metricScalarAt (I := I) g x + normGradSqFun (I := I) g f x = C := by
  obtain ⟨C, hC⟩ := gradientRicciSoliton_hamilton_constant
    (I := I) (M := M) (g := g) (f := -f)
      (isSteadyGradientRicciSoliton_to_gradientRicciSoliton_neg h)
  refine ⟨C, fun x => ?_⟩
  have hx := hC x
  have hcoe : (⇑(-f) : M → Real) = fun y => - f y := rfl
  rw [hcoe] at hx
  have hg : gradFun (I := I) g (fun y => - f y) x =
      - gradFun (I := I) g f x :=
    gradFun_neg (I := I) g ((f.contMDiff x).mdifferentiableAt (by simp))
  rw [hg] at hx
  simp only [zero_mul, sub_zero] at hx
  have hinner : g.inner x (- gradFun (I := I) g f x) (- gradFun (I := I) g f x) =
      g.inner x (gradFun (I := I) g f x) (gradFun (I := I) g f x) := by
    simp
  rw [hinner] at hx
  simpa only [normGradSqFun_def] using hx

/-- The second standard identity: for a steady gradient Ricci soliton,
`dR = -2 Ric(grad f, .)` (manuscript lines 865-869).  Here `differential1FormFun` is the
coordinate-free differential of the scalar curvature. -/
theorem isSteadyGradientRicciSoliton_differential_scalar
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : IsSteadyGradientRicciSoliton (I := I) g f)
    (x : M) (v : TangentSpace I x) :
    differential1FormFun (I := I) (fun b : M => metricScalarAt (I := I) g b) x
        (fun _ : Fin 1 => v) =
      -2 * ricciTensor (I := I) g x (gradFun (I := I) g f x) v := by
  have hd := gradientRicciSoliton_differential_scalar
    (I := I) (isSteadyGradientRicciSoliton_to_gradientRicciSoliton_neg h) x v
  have hcoe : (⇑(-f) : M → Real) = fun y => - f y := rfl
  rw [hcoe] at hd
  have hg : gradFun (I := I) g (fun y => - f y) x =
      - gradFun (I := I) g f x :=
    gradFun_neg (I := I) g ((f.contMDiff x).mdifferentiableAt (by simp))
  rw [hg] at hd
  have hric : ricciTensor (I := I) g x (- gradFun (I := I) g f x) v =
      - ricciTensor (I := I) g x (gradFun (I := I) g f x) v := by
    simp
  rw [hric] at hd
  linarith

end Identities

section ScaleMetricOne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem scaleMetric_one_sub_zero_mul
    (g : SmoothRiemannianMetric I M) (s : Real) (h : 0 < 1 - 0 * s) :
    scaleMetric (I := I) (1 - 0 * s) h g = g := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [scaleMetric_inner]
  have hc : (1 - 0 * s : Real) = 1 := by ring
  rw [hc, one_mul]

end ScaleMetricOne

section Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E] [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [T2Space (TangentBundle I M)] [ConnectedSpace M]

/-- The gradient field generating the canonical flow of a steady soliton.  Because the
manuscript writes `Ric = Hess f`, the flow parameter satisfies `d/ds h(s) = -2 Ric`,
so the generating field is `grad (-f) = -grad f`, not `+grad f`. -/
def steadyFlowVectorField
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; Real⟯) (x : M) :
    TangentSpace I x :=
  - gradFun (I := I) g f x

omit [I.Boundaryless] [SigmaCompactSpace M] [T2Space M]
  [T2Space (TangentBundle I M)] [ConnectedSpace M] in
/-- The generating field is `grad (-f)`, the field used by DG's canonical flow. -/
theorem steadyFlowVectorField_eq_gradFun_negFun
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; Real⟯) (x : M) :
    steadyFlowVectorField (I := I) g f x =
      gradFun (I := I) g (fun y => - f y) x := by
  unfold steadyFlowVectorField
  rw [gradFun_neg (I := I) g ((f.contMDiff x).mdifferentiableAt (by simp))]

/-- The flow map `phi_s` of the generating field `-grad f`.  It is DG's canonical flow
map for the soliton `gradientRicciSoliton g (-f) 0`, hence is globally defined because
`g` is complete and the gradient field is smooth. -/
noncomputable def steadyFlowMap
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; Real⟯)
    (hsol : IsSteadyGradientRicciSoliton (I := I) g f) (s : Real) : M → M :=
  canonicalFlowMap (I := I) g (-f) 0 hsol.1
    (isSteadyGradientRicciSoliton_to_gradientRicciSoliton_neg hsol) s

/-- The flow diffeomorphism `phi_s`. -/
noncomputable def steadyFlowDiffeomorph
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; Real⟯)
    (hsol : IsSteadyGradientRicciSoliton (I := I) g f) (s : Real) :
    Diffeomorph I I M M ∞ :=
  canonicalFlowDiffeomorph (I := I) g (-f) 0 hsol.1
    (isSteadyGradientRicciSoliton_to_gradientRicciSoliton_neg hsol) s

/-- The canonical Ricci flow of a steady soliton: `h(s) = phi_s^* h`. -/
noncomputable def steadyFlow
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; Real⟯)
    (hsol : IsSteadyGradientRicciSoliton (I := I) g f) (s : Real) :
    SmoothRiemannianMetric I M :=
  canonicalMetricFamily (I := I) g (-f) 0 hsol.1
    (isSteadyGradientRicciSoliton_to_gradientRicciSoliton_neg hsol) s

/-- The flow map at time zero is the identity. -/
theorem steadyFlowMap_zero
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; Real⟯)
    (hsol : IsSteadyGradientRicciSoliton (I := I) g f) :
    steadyFlowMap (I := I) g f hsol 0 = id := by
  unfold steadyFlowMap
  exact canonicalFlowMap_zero (I := I) g (-f) 0 hsol.1
    (isSteadyGradientRicciSoliton_to_gradientRicciSoliton_neg hsol)

/-- The flow diffeomorphism is the flow map. -/
theorem steadyFlowDiffeomorph_apply
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; Real⟯)
    (hsol : IsSteadyGradientRicciSoliton (I := I) g f) (s : Real) (x : M) :
    steadyFlowDiffeomorph (I := I) g f hsol s x =
      steadyFlowMap (I := I) g f hsol s x := by
  unfold steadyFlowDiffeomorph steadyFlowMap
  exact canonicalFlowDiffeomorph_apply (I := I) g (-f) 0 hsol.1
    (isSteadyGradientRicciSoliton_to_gradientRicciSoliton_neg hsol) s x

/-- The flow diffeomorphism solves the ODE of the generating field:
`d/ds phi_s(x) = -grad f(phi_s(x))`. -/
theorem steadyFlowDiffeomorph_hasMFDerivAt
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; Real⟯)
    (hsol : IsSteadyGradientRicciSoliton (I := I) g f) (s : Real) (x : M) :
    HasMFDerivAt 𝓘(Real, Real) I
      (fun t : Real => steadyFlowDiffeomorph (I := I) g f hsol t x) s
      ((1 : Real →L[Real] Real).smulRight
        (steadyFlowVectorField (I := I) g f
          (steadyFlowDiffeomorph (I := I) g f hsol s x))) := by
  have h := canonicalFlowDiffeomorph_hasMFDerivAt (I := I) g (-f) 0 hsol.1
    (isSteadyGradientRicciSoliton_to_gradientRicciSoliton_neg hsol)
    (t := s) (by simp [canonicalTimeDomain]) x
  have hparam :
      (fun t : Real => canonicalFlowDiffeomorph (I := I) g (-f) 0 hsol.1
        (isSteadyGradientRicciSoliton_to_gradientRicciSoliton_neg hsol)
          (canonicalFlowParameter 0 t) x) =
      (fun t : Real => canonicalFlowDiffeomorph (I := I) g (-f) 0 hsol.1
        (isSteadyGradientRicciSoliton_to_gradientRicciSoliton_neg hsol) t x) := by
    funext t
    rw [canonicalFlowParameter_of_zero]
  rw [hparam] at h
  rw [canonicalFlowParameter_of_zero] at h
  simp only [zero_mul, sub_zero, one_div_one, one_smul] at h
  have hcoe : (⇑(-f) : M → Real) = fun y => - f y := rfl
  rw [hcoe] at h
  rw [← steadyFlowVectorField_eq_gradFun_negFun] at h
  unfold steadyFlowDiffeomorph
  exact h

/-- The flow map satisfies the same ODE. -/
theorem steadyFlowMap_hasMFDerivAt
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; Real⟯)
    (hsol : IsSteadyGradientRicciSoliton (I := I) g f) (s : Real) (x : M) :
    HasMFDerivAt 𝓘(Real, Real) I
      (fun t : Real => steadyFlowMap (I := I) g f hsol t x) s
      ((1 : Real →L[Real] Real).smulRight
        (steadyFlowVectorField (I := I) g f
          (steadyFlowMap (I := I) g f hsol s x))) := by
  have h := steadyFlowDiffeomorph_hasMFDerivAt (I := I) g f hsol s x
  have hfun : (fun t : Real => steadyFlowDiffeomorph (I := I) g f hsol t x) =
      (fun t : Real => steadyFlowMap (I := I) g f hsol t x) := by
    funext t
    exact steadyFlowDiffeomorph_apply (I := I) g f hsol t x
  rw [hfun] at h
  rw [steadyFlowDiffeomorph_apply] at h
  exact h

/-- The canonical family starts at `h`. -/
theorem steadyFlow_zero
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; Real⟯)
    (hsol : IsSteadyGradientRicciSoliton (I := I) g f) :
    steadyFlow (I := I) g f hsol 0 = g := by
  unfold steadyFlow
  exact canonicalMetricFamily_zero (I := I) g (-f) 0 hsol.1
    (isSteadyGradientRicciSoliton_to_gradientRicciSoliton_neg hsol)

/-- The canonical family is the pullback `phi_s^* h`. -/
theorem steadyFlow_eq_pullback
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; Real⟯)
    (hsol : IsSteadyGradientRicciSoliton (I := I) g f) (s : Real) :
    steadyFlow (I := I) g f hsol s =
      Diffeomorph.pullbackMetric (I := I) g
        (steadyFlowDiffeomorph (I := I) g f hsol s) := by
  unfold steadyFlow steadyFlowDiffeomorph
  rw [canonicalMetricFamily_eq (I := I) g (-f) 0 hsol.1
    (isSteadyGradientRicciSoliton_to_gradientRicciSoliton_neg hsol)
    (by simp [canonicalTimeDomain])]
  unfold canonicalMetric
  rw [canonicalFlowParameter_of_zero]
  rw [scaleMetric_one_sub_zero_mul]

/-- The canonical family is complete at every time. -/
theorem steadyFlow_complete
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; Real⟯)
    (hsol : IsSteadyGradientRicciSoliton (I := I) g f) (s : Real) :
    RiemannianMetricComplete (I := I) (steadyFlow (I := I) g f hsol s) := by
  unfold steadyFlow
  exact canonicalMetricFamily_complete (I := I) g (-f) 0 hsol.1
    (isSteadyGradientRicciSoliton_to_gradientRicciSoliton_neg hsol)
    (by simp [canonicalTimeDomain])

/-- The canonical family satisfies the Ricci flow equation in the manuscript's sign and
time orientation: `d/ds h(s) = -2 Ric_{h(s)}`. -/
theorem steadyFlow_ricciFlow
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; Real⟯)
    (hsol : IsSteadyGradientRicciSoliton (I := I) g f) (s : Real) (x : M)
    (v w : TangentSpace I x) :
    HasDerivAt (fun t : Real => (steadyFlow (I := I) g f hsol t).inner x v w)
      ((-2 : Real) * ricciTensor (I := I) (steadyFlow (I := I) g f hsol s) x v w) s := by
  unfold steadyFlow
  have h := canonicalMetricFamily_ricciFlow (I := I) g (-f) 0 hsol.1
    (isSteadyGradientRicciSoliton_to_gradientRicciSoliton_neg hsol)
    (t := s) (by simp [canonicalTimeDomain]) x v w
  simpa using h

end Flow

end DifferentialGeometry.RicciFlow.Soliton
