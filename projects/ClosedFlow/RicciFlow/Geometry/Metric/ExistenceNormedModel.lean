/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Construction.Existence
import DifferentialGeometry.Geometry.Metric.Basic
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-! # Smooth Riemannian metrics exist over a normed model space

The pinned `DifferentialGeometry.Geometry.nonempty_smoothRiemannianMetric` asks for an inner
product on the model space `E`. Here `E` is only a finite-dimensional normed space. The proof
is the same partition-of-unity argument, with the inner product of `E` replaced by the fixed
positive definite form `⟪toEuclidean v, toEuclidean w⟫` on `E`.
-/

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set ContinuousLinearMap
open scoped Manifold Topology ContDiff

namespace RicciFlow.Geometry.MetricExistence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable (E) in
/-- A fixed positive definite symmetric form on the model space. -/
def modelForm : E →L[ℝ] E →L[ℝ] ℝ :=
  (innerSL ℝ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] _ →L[ℝ] ℝ).bilinearComp
    (toEuclidean : E ≃L[ℝ] _).toContinuousLinearMap (toEuclidean : E ≃L[ℝ] _).toContinuousLinearMap

theorem modelForm_apply (v w : E) :
    modelForm E v w = inner ℝ (toEuclidean v) (toEuclidean w) := rfl

theorem modelForm_symm (v w : E) : modelForm E v w = modelForm E w v := by
  rw [modelForm_apply, modelForm_apply, real_inner_comm]

theorem modelForm_pos {v : E} (hv : v ≠ 0) : 0 < modelForm E v v := by
  rw [modelForm_apply, real_inner_self_eq_norm_sq]
  have : (toEuclidean : E ≃L[ℝ] _) v ≠ 0 := (toEuclidean : E ≃L[ℝ] _).map_ne_zero_iff.mpr hv
  positivity

/-- The tangent trivialization at `x₀`, as a linear map on the fibre at `x`. -/
def trivCLM (x₀ x : M) : E →L[ℝ] E :=
  ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x : E →L[ℝ] E)

/-- The local metric on the trivializing set of `x₀`. -/
def localForm (x₀ x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (((modelForm E).bilinearComp (trivCLM (I := I) x₀ x) (trivCLM (I := I) x₀ x)) :
    E →L[ℝ] E →L[ℝ] ℝ)

theorem localForm_apply (x₀ x : M) (v w : TangentSpace I x) :
    localForm (I := I) x₀ x v w =
      modelForm E (trivCLM (I := I) x₀ x v) (trivCLM (I := I) x₀ x w) := rfl

theorem localForm_symm (x₀ x : M) (v w : TangentSpace I x) :
    localForm (I := I) x₀ x v w = localForm (I := I) x₀ x w v := by
  rw [localForm_apply, localForm_apply, modelForm_symm]

theorem localForm_pos (x₀ : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
    (v : TangentSpace I x) (hv : v ≠ 0) :
    0 < localForm (I := I) x₀ x v v := by
  rw [localForm_apply]
  apply modelForm_pos
  change ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x : E →L[ℝ] E) v ≠ 0
  rw [show ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x : E →L[ℝ] E) v
        = (trivializationAt E (TangentSpace I) x₀).continuousLinearEquivAt ℝ x hx v from
      congrFun ((trivializationAt E (TangentSpace I) x₀).coe_continuousLinearEquivAt_eq
        (R := ℝ) hx).symm v]
  exact ((trivializationAt E (TangentSpace I) x₀).continuousLinearEquivAt
    ℝ x hx).map_ne_zero_iff.mpr hv

omit [FiniteDimensional ℝ E] in
theorem oneForm_continuousLinearMapAt' (x₀ : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
    (φ : TangentSpace I x →L[ℝ] ℝ) :
    (trivializationAt (E →L[ℝ] ℝ) (fun y => TangentSpace I y →L[ℝ] ℝ) x₀).continuousLinearMapAt
        ℝ x φ
      = φ.comp ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x) := by
  have hx2 : x ∈
      (trivializationAt (E →L[ℝ] ℝ) (fun y => TangentSpace I y →L[ℝ] ℝ) x₀).baseSet := by
    rw [hom_trivializationAt (RingHom.id ℝ) x₀, Bundle.Trivialization.baseSet_continuousLinearMap]
    exact ⟨hx, mem_baseSet_trivializationAt ℝ (Bundle.Trivial M ℝ) x₀⟩
  ext u
  rw [Bundle.Trivialization.continuousLinearMapAt_apply,
      Bundle.Trivialization.coe_linearMapAt_of_mem _ hx2]
  change ((trivializationAt (E →L[ℝ] ℝ) (fun y => TangentSpace I y →L[ℝ] ℝ) x₀) ⟨x, φ⟩).2 u = _
  rw [hom_trivializationAt (RingHom.id ℝ) x₀, Bundle.Trivialization.continuousLinearMap_apply]
  simp only [ContinuousLinearMap.comp_apply]
  have hxR : x ∈ (trivializationAt ℝ (fun _ : M => ℝ) x₀).baseSet := Set.mem_univ x
  rw [Bundle.Trivialization.continuousLinearMapAt_apply,
      Bundle.Trivialization.coe_linearMapAt_of_mem _ hxR]
  rfl

theorem inCoordinates_localForm (x₀ : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    inCoordinates E (TangentSpace I) (E →L[ℝ] ℝ) (fun y => TangentSpace I y →L[ℝ] ℝ)
        x₀ x x₀ x (localForm (I := I) x₀ x) = modelForm E := by
  set e₁ := trivializationAt E (TangentSpace I) x₀ with he₁
  ext v w
  rw [ContinuousLinearMap.inCoordinates]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
  rw [oneForm_continuousLinearMapAt' x₀ hx]
  simp only [ContinuousLinearMap.comp_apply]
  change modelForm E (trivCLM (I := I) x₀ x (e₁.symmL ℝ x v))
      (trivCLM (I := I) x₀ x (e₁.symmL ℝ x w)) = modelForm E v w
  rw [show trivCLM (I := I) x₀ x (e₁.symmL ℝ x v) = v from
    e₁.continuousLinearMapAt_symmL hx v,
      show trivCLM (I := I) x₀ x (e₁.symmL ℝ x w) = w from
        e₁.continuousLinearMapAt_symmL hx w]

theorem coord_localForm (x₀ : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun y => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x₀
        ⟨x, localForm (I := I) x₀ x⟩).2 = modelForm E := by
  have h := hom_trivializationAt_apply (RingHom.id ℝ) (F₁ := E) (E₁ := TangentSpace I)
    (F₂ := E →L[ℝ] ℝ) (E₂ := fun y => TangentSpace I y →L[ℝ] ℝ) x₀
    ⟨x, localForm (I := I) x₀ x⟩
  rw [congrArg Prod.snd h]
  exact inCoordinates_localForm x₀ hx

theorem localForm_contMDiffOn (x₀ : M) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) (⊤ : ℕ∞)
      (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (localForm (I := I) x₀ x))
      (trivializationAt E (TangentSpace I) x₀).baseSet := by
  have hbsub : (trivializationAt E (TangentSpace I) x₀).baseSet ⊆
      (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun y => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x₀).baseSet := by
    rw [hom_trivializationAt (RingHom.id ℝ) x₀, Bundle.Trivialization.baseSet_continuousLinearMap]
    intro y hy
    refine ⟨hy, ?_⟩
    rw [hom_trivializationAt (RingHom.id ℝ) x₀, Bundle.Trivialization.baseSet_continuousLinearMap]
    exact ⟨hy, mem_baseSet_trivializationAt ℝ (Bundle.Trivial M ℝ) x₀⟩
  rw [Bundle.Trivialization.contMDiffOn_section_iff
      (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun y => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x₀)
      (trivializationAt E (TangentSpace I) x₀).open_baseSet hbsub]
  refine ContMDiffOn.congr (contMDiffOn_const (c := modelForm E)) ?_
  intro x hx
  exact coord_localForm x₀ hx

/-- Symmetric positive definite forms on a tangent space. -/
def posDefForms (x : M) : Set (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  {φ | (∀ v w, φ v w = φ w v) ∧ (∀ v, v ≠ 0 → 0 < φ v v)}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem convex_posDefForms (x : M) : Convex ℝ (posDefForms (I := I) x) := by
  intro φ hφ ψ hψ a b ha hb hab
  refine ⟨?_, ?_⟩
  · intro v w
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [hφ.1 v w, hψ.1 v w]
  · intro v hv
    simp only [add_apply, smul_apply, smul_eq_mul]
    have h1 := hφ.2 v hv
    have h2 := hψ.2 v hv
    rcases lt_or_eq_of_le ha with ha' | ha'
    · have hb1 : 0 < a * φ v v := mul_pos ha' h1
      have hb2 : 0 ≤ b * ψ v v := mul_nonneg hb h2.le
      positivity
    · rw [← ha'] at hab ⊢; simp only [zero_add] at hab ⊢
      rw [hab]; simpa using h2

/-- **A smooth Riemannian metric exists** on a σ-compact Hausdorff manifold modelled on a
finite-dimensional normed space. -/
theorem nonempty_smoothRiemannianMetric [SigmaCompactSpace M] [T2Space M] :
    Nonempty (DifferentialGeometry.SmoothRiemannianMetric I M) := by
  obtain ⟨s, hs⟩ :=
    exists_contMDiffSection_forall_mem_convex_of_local (M := M) (n := (⊤ : ℕ∞)) I
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
      (fun x => posDefForms (I := I) x)
      (fun x => convex_posDefForms (I := I) x)
      (fun x₀ => by
        refine ⟨(trivializationAt E (TangentSpace I) x₀).baseSet,
          (trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds
            (mem_baseSet_trivializationAt E (TangentSpace I) x₀),
          localForm (I := I) x₀, localForm_contMDiffOn x₀, ?_⟩
        intro y hy
        exact ⟨fun v w => localForm_symm (I := I) x₀ y v w,
          fun v hv => localForm_pos (I := I) x₀ hy v hv⟩)
  refine ⟨{
    inner := fun x => s x
    symm := fun x v w => (hs x).1 v w
    pos := fun x v hv => (hs x).2 v hv
    isVonNBounded := fun x => ?_
    contMDiff := s.contMDiff }⟩
  exact DifferentialGeometry.Geometry.posDef_isVonNBounded (E := E)
    ((s x : E →L[ℝ] E →L[ℝ] ℝ)) (fun v hv => (hs x).2 v hv)

end RicciFlow.Geometry.MetricExistence
