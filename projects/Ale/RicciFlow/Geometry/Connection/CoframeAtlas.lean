/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted for new contributions by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.OrthonormalFrame.Atlas
import DifferentialGeometry.Geometry.Connection.Trivial
import DifferentialGeometry.Bundle.PartialMfderiv.Composition
import DifferentialGeometry.Bundle.PartialMfderiv.Parameter
import DifferentialGeometry.Bundle.ContinuousLinearMapSection.Basic
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric

/-! # Connections defined by orthonormal coframes

The local formula is `q⁻¹ d(q σ)`. Locally constant changes of coframe
make these formulas agree. In particular, a smooth coframe atlas whose
changes belong to a finite orthogonal subgroup defines an actual connection.
-/

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace LinearIsometryEquiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]

/-- Differentiation in a coframe, pulled back to the original fiber. -/
def coframeDerivative (q : ∀ x, V x ≃ₗᵢ[ℝ] F) (σ : ∀ x, V x) (x : M) :
    TangentSpace I x →L[ℝ] V x :=
  (q x).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (mvfderiv I (fun y => q y (σ y)) x)

@[simp] theorem coframeDerivative_apply (q : ∀ x, V x ≃ₗᵢ[ℝ] F)
    (σ : ∀ x, V x) (x : M) (X : TangentSpace I x) :
    coframeDerivative (I := I) q σ x X = (q x).symm
      (mvfderiv I (fun y => q y (σ y)) x X) := rfl

/-- Every constant vector in the coframe is parallel, without a regularity
assumption on the coframe outside the region of use. -/
@[simp] theorem coframeDerivative_symm (q : ∀ x, V x ≃ₗᵢ[ℝ] F) (v : F) (x : M) :
    coframeDerivative (I := I) q (fun y => (q y).symm v) x = 0 := by
  simp [coframeDerivative, mvfderiv_const]

/-- The local formula agrees under a locally constant orthogonal transition.
Only differentiability of the section in one coframe is needed. -/
theorem coframeDerivative_eq_of_eventuallyEq_transition
    (q r : ∀ x, V x ≃ₗᵢ[ℝ] F) (σ : ∀ x, V x) {x : M}
    (hσ : MDifferentiableAt I 𝓘(ℝ, F) (fun y => q y (σ y)) x)
    (hqr : ∀ᶠ y in 𝓝 x, (q y).symm.trans (r y) = (q x).symm.trans (r x)) :
    coframeDerivative (I := I) r σ x = coframeDerivative (I := I) q σ x := by
  let T := (q x).symm.trans (r x)
  have heq : (fun y => r y (σ y)) =ᶠ[𝓝 x] (fun y => T (q y (σ y))) := by
    filter_upwards [hqr] with y hy
    have h := congrArg (fun L : F ≃ₗᵢ[ℝ] F => L (q y (σ y))) hy
    simpa only [T, trans_apply, symm_apply_apply] using h
  have hd := (mdifferentiableAt_const
    (c := T.toContinuousLinearEquiv.toContinuousLinearMap)).mvfderiv_clm_apply hσ
  simp only [mvfderiv_const, ContinuousLinearMap.comp_zero, add_zero,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv] at hd
  ext X
  simp only [coframeDerivative_apply]
  rw [show mvfderiv I (fun y => r y (σ y)) x =
      mvfderiv I (fun y => T (q y (σ y))) x from heq.mfderiv_eq, hd]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, T, trans_apply, symm_apply_apply]

variable [FiniteDimensional ℝ F]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [IsContMDiffRiemannianBundle I ∞ F V]

/-- Smooth local frame vectors give differentiable coframe coordinates. -/
theorem mdifferentiableAt_coframe_coordinates
    {q : ∀ x, V x ≃ₗᵢ[ℝ] F} {U : Set M} (hU : IsOpen U)
    (hq : ∀ v : F, ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, (q y).symm v⟩ : TotalSpace F V)) U)
    {σ : ∀ x, V x} {x : M} (hx : x ∈ U)
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% σ) x) :
    MDifferentiableAt I 𝓘(ℝ, F) (fun y => q y (σ y)) x := by
  exact (((contMDiffOn_coframe hq).contMDiffAt
    ((hU.preimage (FiberBundle.continuous_proj F V)).mem_nhds hx)).mdifferentiableAt
      (by simp) |>.comp x hσ).snd

/-- The coframe formula satisfies the actual local covariant derivative laws. -/
theorem isCovariantDerivativeOn_coframeDerivative
    {q : ∀ x, V x ≃ₗᵢ[ℝ] F} {U : Set M} (hU : IsOpen U)
    (hq : ∀ v : F, ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, (q y).symm v⟩ : TotalSpace F V)) U) :
    IsCovariantDerivativeOn F (coframeDerivative (I := I) q) U where
  add {σ τ x} hσ hτ hx := by
    have hs := mdifferentiableAt_coframe_coordinates hU hq hx hσ
    have ht := mdifferentiableAt_coframe_coordinates hU hq hx hτ
    have heq : (fun y => q y ((σ + τ) y)) =
        (fun y => q y (σ y)) + (fun y => q y (τ y)) := by
      funext y
      exact map_add _ _ _
    simp only [coframeDerivative, heq, mvfderiv_add hs ht, ContinuousLinearMap.comp_add]
  leibniz {σ g x} hσ hg hx := by
    have hs := mdifferentiableAt_coframe_coordinates hU hq hx hσ
    have heq : (fun y => q y ((g • σ) y)) = g • (fun y => q y (σ y)) := by
      funext y
      exact (q y).map_smul _ _
    ext X
    simp only [coframeDerivative_apply, heq, mvfderiv_smul hg hs,
      add_apply, _root_.smul_apply,
      ContinuousLinearMap.smulRight_apply, map_add, map_smul, symm_apply_apply]

end LinearIsometryEquiv

namespace FiberBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  {ι : Type*}

namespace SmoothCoframeAtlas

variable [FiniteDimensional ℝ F] [IsContMDiffRiemannianBundle I ∞ F V]
  (A : SmoothCoframeAtlas I F V ι)

private def indexAt (x : M) : ι := (A.exists_mem x).choose

omit [VectorBundle ℝ F V] [FiniteDimensional ℝ F]
  [IsContMDiffRiemannianBundle I ∞ F V] in
private theorem mem_indexAt (x : M) : x ∈ A.domain (A.indexAt x) :=
  (A.exists_mem x).choose_spec

/-- The connection obtained by differentiating in any chosen local coframe.
Its covariant derivative laws already hold before chart independence is used. -/
def covariantDerivative : CovariantDerivative I F V where
  toFun σ x := LinearIsometryEquiv.coframeDerivative (A.coframe (A.indexAt x)) σ x
  isCovariantDerivativeOnUniv := by
    constructor
    · intro σ τ x hσ hτ _
      exact (LinearIsometryEquiv.isCovariantDerivativeOn_coframeDerivative
        (A.isOpen_domain (A.indexAt x)) (A.smooth (A.indexAt x))).add hσ hτ (A.mem_indexAt x)
    · intro σ g x hσ hg _
      exact (LinearIsometryEquiv.isCovariantDerivativeOn_coframeDerivative
        (A.isOpen_domain (A.indexAt x)) (A.smooth (A.indexAt x))).leibniz hσ hg (A.mem_indexAt x)

/-- On differentiable sections the constructed connection has the local formula
in every chart, not just the chart selected in its definition. -/
theorem covariantDerivative_eq (hA : A.HasLocallyConstantTransitions)
    (i : ι) {x : M} (hx : x ∈ A.domain i) {σ : ∀ x, V x}
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% σ) x) :
    A.covariantDerivative σ x = LinearIsometryEquiv.coframeDerivative (A.coframe i) σ x := by
  exact LinearIsometryEquiv.coframeDerivative_eq_of_eventuallyEq_transition
    (A.coframe i) (A.coframe (A.indexAt x)) σ
    (LinearIsometryEquiv.mdifferentiableAt_coframe_coordinates (A.isOpen_domain i)
      (A.smooth i) hx hσ) (hA i (A.indexAt x) x hx (A.mem_indexAt x))

/-- The given local orthonormal frames are parallel for the constructed connection. -/
theorem covariantDerivative_frame_eq_zero (hA : A.HasLocallyConstantTransitions)
    (i : ι) (v : F) {x : M} (hx : x ∈ A.domain i) :
    A.covariantDerivative (fun y => (A.coframe i y).symm v) x = 0 := by
  rw [A.covariantDerivative_eq hA i hx
    (((A.smooth i v).contMDiffAt ((A.isOpen_domain i).mem_nhds hx)).mdifferentiableAt (by simp))]
  exact LinearIsometryEquiv.coframeDerivative_symm _ _ _

variable [ContMDiffVectorBundle ∞ F V I] [IsManifold I ∞ M]

/-- The connection is compatible with the actual given fiber inner products.
This conclusion does not require local constancy: each selected formula uses
an orthonormal coframe. -/
theorem isMetricCompatible_covariantDerivative : A.covariantDerivative.IsMetricCompatible := by
  rw [CovariantDerivative.isMetricCompatible_iff]
  intro x X σ τ _ hσ hτ
  let q := A.coframe (A.indexAt x)
  have hs := LinearIsometryEquiv.mdifferentiableAt_coframe_coordinates
    (A.isOpen_domain (A.indexAt x)) (A.smooth (A.indexAt x)) (A.mem_indexAt x) hσ
  have ht := LinearIsometryEquiv.mdifferentiableAt_coframe_coordinates
    (A.isOpen_domain (A.indexAt x)) (A.smooth (A.indexAt x)) (A.mem_indexAt x) hτ
  let L : F →L[ℝ] F →L[ℝ] ℝ := innerSL ℝ
  have hd := congrArg (fun P => P (X x))
    (((mdifferentiableAt_const (c := L)).clm_apply hs).mvfderiv_clm_apply ht)
  have hdL := congrArg (fun P => P (X x))
    ((mdifferentiableAt_const (c := L)).mvfderiv_clm_apply hs)
  simp only [mvfderiv_const, ContinuousLinearMap.comp_zero, add_zero,
    ContinuousLinearMap.comp_apply] at hdL
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, hdL] at hd
  have heq : (fun y => inner ℝ (σ y) (τ y)) =
      fun y => L (q y (σ y)) (q y (τ y)) := by
    funext y
    exact (q y).inner_map_map _ _ |>.symm
  change mvfderiv I (fun y => inner ℝ (σ y) (τ y)) x (X x) = _
  rw [heq, hd]
  change inner ℝ (q x (σ x)) (mvfderiv I (fun y => q y (τ y)) x (X x)) +
      inner ℝ (mvfderiv I (fun y => q y (σ y)) x (X x)) (q x (τ x)) =
    inner ℝ ((q x).symm (mvfderiv I (fun y => q y (σ y)) x (X x))) (τ x) +
      inner ℝ (σ x) ((q x).symm (mvfderiv I (fun y => q y (τ y)) x (X x)))
  rw [← (q x).inner_map_map _ (τ x), ← (q x).inner_map_map (σ x) _]
  simp only [LinearIsometryEquiv.apply_symm_apply, add_comm]

variable [FiniteDimensional ℝ E] [T2Space M]

omit [ContMDiffVectorBundle ∞ F V I] in
/-- Locally constant transitions make the connection smooth, despite the
arbitrary pointwise choice of chart in its definition. -/
theorem contMDiffCovariantDerivative (hA : A.HasLocallyConstantTransitions) :
    CovariantDerivative.ContMDiffCovariantDerivative A.covariantDerivative ∞ := by
  constructor
  constructor
  intro σ hσ
  rw [contMDiffOn_univ] at hσ ⊢
  have hs : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% σ) := by simpa using hσ
  apply DifferentialGeometry.contMDiff_continuousLinearMap_section_of_apply
  intro X x
  obtain ⟨i, hi⟩ := A.exists_mem x
  let f : M → F := fun y => A.coframe i y (σ y)
  have hf : ContMDiffAt I 𝓘(ℝ, F) ∞ f x :=
    (((LinearIsometryEquiv.contMDiffOn_coframe (A.smooth i)).contMDiffAt
      (((A.isOpen_domain i).preimage (FiberBundle.continuous_proj F V)).mem_nhds hi)).comp
        x (hs x)).snd
  have hf' : ContMDiffAt (I.prod I) 𝓘(ℝ, F) ∞ (fun p : M × M => f p.2) (x, x) :=
    hf.comp (x, x) contMDiffAt_snd
  have hp := hf'.partial_mfderiv_apply
    (Φ := fun (_ : M) y => f y)
    (w := fun p : M × M => X p.2)
    (X.contMDiff.contMDiffAt.comp (x, x) contMDiffAt_snd) (by simp)
  have hd : ContMDiffAt I 𝓘(ℝ, F) ∞
      (fun y => mvfderiv I f y (X y)) x :=
    ((contMDiff_snd_tangentBundle_modelSpace F 𝓘(ℝ, F)).contMDiffAt.comp (x, x) hp).comp
      x (contMDiffAt_const.prodMk contMDiffAt_id)
  have hq := ContinuousLinearMap.contMDiffAt_bundle_apply_of_pointwise
    (w₀ := mvfderiv I f x (X x))
    (φ := fun y => (A.coframe i y).symm.toContinuousLinearEquiv.toContinuousLinearMap)
    (fun v => (A.smooth i v).contMDiffAt ((A.isOpen_domain i).mem_nhds hi))
  have hout := hq.comp x (contMDiffAt_id.prodMk hd)
  apply hout.congr_of_eventuallyEq
  filter_upwards [(A.isOpen_domain i).mem_nhds hi] with y hy
  congr 1
  exact congrArg (fun P => P (X y))
    (A.covariantDerivative_eq hA i hy ((hs y).mdifferentiableAt (by simp)))

end SmoothCoframeAtlas

end FiberBundle
