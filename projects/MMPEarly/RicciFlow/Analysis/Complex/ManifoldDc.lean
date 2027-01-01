/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Tensor.Exterior.Basic
import DifferentialGeometry.Tensor.Exterior.Cotangent
import DifferentialGeometry.Tensor.Exterior.Pullback
import DifferentialGeometry.Tensor.Exterior.ZeroForm
import DifferentialGeometry.Geometry.Connection.Realization.SmoothSections
import RicciFlow.Analysis.Complex.SmoothLogNormCurvature
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# The operators `dᶜ` and `ddᶜ` on a manifold

For a smooth field `J` of tangent endomorphisms and a smooth function `φ`, the one-form
`dᶜφ(v) = -dφ(Jv)/2` is constructed as a smooth differential form, and `ddᶜφ` is its
exterior derivative. The field `J` is an input: no complex structure is assumed.

The construction is natural under smooth maps intertwining the endomorphism fields, and on
the complex Euclidean model it agrees with the flat operators `dC` and `ddC`.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry

namespace DifferentialForm

/-- On a normed space, the exterior derivative of a differential form is the exterior
derivative of its coefficient function. -/
theorem exteriorDerivative_modelSpace {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {k : ℕ} (α : DifferentialForm 𝓘(ℝ, V) V k) (x : V) :
    (DifferentialForm.exteriorDerivative α x : V [⋀^Fin (k + 1)]→L[ℝ] ℝ) =
      _root_.extDeriv (fun y : V => (α y : V [⋀^Fin k]→L[ℝ] ℝ)) x := by
  have hxi : ModelWithCorners.IsInteriorPoint 𝓘(ℝ, V) x :=
    BoundarylessManifold.isInteriorPoint
  have h := DifferentialForm.exteriorDerivative_localRepresentation α (x₀ := x) (x := x)
    (mem_extChartAt_source x) hxi
  have hL : ∀ (m : ℕ) (y : V)
      (L : Bundle.continuousAlternatingMap ℝ (Fin m) V (TangentSpace 𝓘(ℝ, V)) ℝ
        (Bundle.Trivial V ℝ) y),
      (trivializationAt (V [⋀^Fin m]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin m) V (TangentSpace 𝓘(ℝ, V)) ℝ
          (Bundle.Trivial V ℝ)) x ⟨y, L⟩).2 = L := by
    intro m y L
    rw [continuousAlternatingMap_trivializationAt_apply, TangentBundle.symmL_model_space]
    ext v
    rfl
  simp only [hL, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq] at h
  exact h

end DifferentialForm

namespace ComplexDifferential

section Cotangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The cotangent field `x ↦ -(1/2) • dφ_x ∘ J_x` underlying `dᶜφ`. -/
def dcCotangent (J : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (φ : M → ℝ) (x : M) :
    TangentSpace I x →L[ℝ] ℝ :=
  (-(1 / 2 : ℝ)) • (mvfderiv I φ x).comp (J x)

/-- Evaluation of the cotangent field underlying `dᶜφ`. -/
theorem dcCotangent_apply (J : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (φ : M → ℝ)
    (x : M) (v : TangentSpace I x) :
    dcCotangent J φ x v = -(mvfderiv I φ x (J x v)) / 2 := by
  simp only [dcCotangent, _root_.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  ring

end Cotangent

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The cotangent field of `dᶜφ` is a smooth section. The manifold need not be Hausdorff. -/
theorem contMDiff_dcCotangent
    (J : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] ℝ) x (dcCotangent (fun y => J y) φ x)) := by
  intro x₀
  have hd := Geometry.Connection.Realization.contMDiff_mvfderiv_section I M ⟨φ, hφ⟩ x₀
  have hJ := J.contMDiff x₀
  rw [contMDiffAt_hom_bundle] at hd hJ ⊢
  refine ⟨contMDiffAt_id, ?_⟩
  have hc : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun _ : M => (-(1 / 2 : ℝ))) x₀ := contMDiffAt_const
  have hsmul := hc.smul (hd.2.clm_comp hJ.2)
  refine hsmul.congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt E (TangentSpace I) x₀)] with x hx
  ext v
  simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, dcCotangent, one_div, neg_smul,
    ContinuousLinearMap.neg_comp, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_neg,
    ContinuousLinearMap.comp_smulₛₗ, map_inv₀, RingHom.id_apply, ContinuousLinearMap.id_comp,
    neg_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, ContMDiffMap.coeFn_mk,
    Pi.smul_apply', Trivialization.continuousLinearMapAt_apply, neg_inj, mul_eq_mul_left_iff,
    inv_eq_zero, OfNat.ofNat_ne_zero, or_false]
  exact congrArg (mvfderiv I φ x) (Trivialization.symmL_continuousLinearMapAt
    (trivializationAt E (TangentSpace I) x₀) hx _).symm

/-- The one-form `dᶜφ` of a smooth function, for a smooth field `J` of tangent
endomorphisms: `dᶜφ(v) = -dφ(Jv)/2`. -/
def manifoldDc
    (J : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) : DifferentialForm I M 1 :=
  DifferentialForm.ofCotangent (dcCotangent (fun x => J x) φ) (contMDiff_dcCotangent J hφ)

/-- Evaluation of `dᶜφ` on a one-tuple of tangent vectors. -/
theorem manifoldDc_apply
    (J : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (x : M) (m : Fin 1 → TangentSpace I x) :
    manifoldDc J φ hφ x m = -(mvfderiv I φ x (J x (m 0))) / 2 := by
  rw [manifoldDc, DifferentialForm.ofCotangent_apply, dcCotangent_apply]

/-- The defining evaluation law of `dᶜφ`. -/
theorem manifoldDc_apply_vec
    (J : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (x : M) (v : TangentSpace I x) :
    manifoldDc J φ hφ x ![v] = -(mvfderiv I φ x (J x v)) / 2 :=
  manifoldDc_apply J hφ x ![v]

/-- A one-form with the evaluation law of `dᶜφ` is `dᶜφ`. -/
theorem eq_manifoldDc_of_apply
    (J : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) {α : DifferentialForm I M 1}
    (h : ∀ (x : M) (v : TangentSpace I x), α x ![v] = -(mvfderiv I φ x (J x v)) / 2) :
    α = manifoldDc J φ hφ := by
  apply ContMDiffSection.ext
  intro x
  apply ContinuousAlternatingMap.ext
  intro m
  have hm : m = ![m 0] := by
    funext i
    rw [Subsingleton.elim i 0]
    rfl
  rw [hm, h, manifoldDc_apply_vec]

/-- Existence and uniqueness of the smooth one-form `dᶜφ`. -/
theorem existsUnique_manifoldDc
    (J : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) :
    ∃! α : DifferentialForm I M 1,
      ∀ (x : M) (v : TangentSpace I x), α x ![v] = -(mvfderiv I φ x (J x v)) / 2 :=
  ⟨manifoldDc J φ hφ, manifoldDc_apply_vec J hφ, fun _ h => eq_manifoldDc_of_apply J hφ h⟩

/-- The two-form `ddᶜφ`, the exterior derivative of `dᶜφ`. -/
def manifoldDdc [BoundarylessManifold I M]
    (J : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) : DifferentialForm I M 2 :=
  DifferentialForm.exteriorDerivative (manifoldDc J φ hφ)

/-- The form `ddᶜφ` is closed. -/
theorem exteriorDerivative_manifoldDdc [BoundarylessManifold I M]
    (J : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) :
    DifferentialForm.exteriorDerivative (manifoldDdc J φ hφ) = 0 :=
  DifferentialForm.exteriorDerivative_sq _

section Naturality

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {I' : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold I' ∞ N]

/-- Pullback by a smooth map intertwining the endomorphism fields commutes with `dᶜ`. -/
theorem pullback_manifoldDc
    (J : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))
    (J' : ContMDiffSection I' (F →L[ℝ] F) ∞
      (fun y : N => TangentSpace I' y →L[ℝ] TangentSpace I' y))
    {f : M → N} (hf : ContMDiff I I' ∞ f)
    (hJ : ∀ (x : M) (v : TangentSpace I x),
      mfderiv I I' f x (J x v) = J' (f x) (mfderiv I I' f x v))
    {φ : N → ℝ} (hφ : ContMDiff I' 𝓘(ℝ, ℝ) ∞ φ) :
    DifferentialForm.pullback f hf (manifoldDc J' φ hφ) =
      manifoldDc J (φ ∘ f) (hφ.comp hf) := by
  apply eq_manifoldDc_of_apply
  intro x v
  rw [DifferentialForm.pullback_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    manifoldDc_apply,
    mvfderiv_comp_apply x (hφ.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp)), hJ]
  rfl

/-- Pullback by a smooth map intertwining the endomorphism fields commutes with `ddᶜ`. -/
theorem pullback_manifoldDdc [BoundarylessManifold I M] [BoundarylessManifold I' N]
    (J : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))
    (J' : ContMDiffSection I' (F →L[ℝ] F) ∞
      (fun y : N => TangentSpace I' y →L[ℝ] TangentSpace I' y))
    {f : M → N} (hf : ContMDiff I I' ∞ f)
    (hJ : ∀ (x : M) (v : TangentSpace I x),
      mfderiv I I' f x (J x v) = J' (f x) (mfderiv I I' f x v))
    {φ : N → ℝ} (hφ : ContMDiff I' 𝓘(ℝ, ℝ) ∞ φ) :
    DifferentialForm.pullback f hf (manifoldDdc J' φ hφ) =
      manifoldDdc J (φ ∘ f) (hφ.comp hf) := by
  rw [manifoldDdc, DifferentialForm.exteriorDerivative_pullback,
    pullback_manifoldDc J J' hf hJ hφ, manifoldDdc]

/-- Naturality of `dᶜ` and `ddᶜ`, for arbitrary one-forms with the two evaluation laws. -/
theorem pullback_eq_of_dc_apply [BoundarylessManifold I M] [BoundarylessManifold I' N]
    (J : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))
    (J' : ContMDiffSection I' (F →L[ℝ] F) ∞
      (fun y : N => TangentSpace I' y →L[ℝ] TangentSpace I' y))
    {f : M → N} (hf : ContMDiff I I' ∞ f)
    (hJ : ∀ (x : M) (v : TangentSpace I x),
      mfderiv I I' f x (J x v) = J' (f x) (mfderiv I I' f x v))
    {φ : N → ℝ} (hφ : ContMDiff I' 𝓘(ℝ, ℝ) ∞ φ)
    {α' : DifferentialForm I' N 1} {α : DifferentialForm I M 1}
    (hα' : ∀ (y : N) (w : TangentSpace I' y), α' y ![w] = -(mvfderiv I' φ y (J' y w)) / 2)
    (hα : ∀ (x : M) (v : TangentSpace I x), α x ![v] = -(mvfderiv I (φ ∘ f) x (J x v)) / 2) :
    DifferentialForm.pullback f hf α' = α ∧
      DifferentialForm.pullback f hf (DifferentialForm.exteriorDerivative α') =
        DifferentialForm.exteriorDerivative α := by
  obtain rfl := eq_manifoldDc_of_apply J' hφ hα'
  obtain rfl := eq_manifoldDc_of_apply J (hφ.comp hf) hα
  exact ⟨pullback_manifoldDc J J' hf hJ hφ, pullback_manifoldDdc J J' hf hJ hφ⟩

end Naturality

end Manifold

section Model

/-- Agreement with the flat operators: on the complex Euclidean model, a one-form with the
evaluation law of `dᶜφ` for multiplication by `i` is `dC φ`, and its exterior derivative is
`ddC φ`. -/
theorem flatModel_dc_agreement (n : ℕ) {φ : Model n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {α : DifferentialForm 𝓘(ℝ, Model n) (Model n) 1}
    (hα : ∀ x v : Model n, α x ![v] = -(fderiv ℝ φ x (complexJ n v)) / 2) :
    (∀ x v : Model n, α x ![v] = dC φ x ![v]) ∧
      (∀ x v w : Model n,
        DifferentialForm.exteriorDerivative α x ![v, w] = ddC φ x ![v, w]) := by
  have h1 : ∀ x v : Model n, α x ![v] = dC φ x ![v] := fun x v => by rw [hα, dC_apply]
  refine ⟨h1, fun x v w => ?_⟩
  have hfun : (fun y : Model n => (α y : RealForm n 1)) = dC φ := by
    funext y
    apply ContinuousAlternatingMap.ext
    intro m
    have hm : m = ![m 0] := by
      funext i
      rw [Subsingleton.elim i 0]
      rfl
    rw [hm]
    exact h1 y (m 0)
  rw [DifferentialForm.exteriorDerivative_modelSpace α x, hfun,
    ← ddC_eq_extDeriv hφ.contDiffAt]
  rfl

end Model

end ComplexDifferential
end DifferentialGeometry
