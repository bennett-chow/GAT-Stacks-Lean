/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import RicciFlow.Analysis.Calculus.CoframeBracket

/-! # Smooth inverse-coframe fields from actual realization charts

The coframe is only a pointwise continuous linear equivalence. Its smoothness
is obtained from actual smooth charts and their differential pullback laws,
rather than required as an additional assumption.
-/

noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff Manifold
namespace LocalCoframe
variable {P Q E H M : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ P H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [CompleteSpace P] [CompleteSpace Q] [IsManifold I ∞ M] in
set_option backward.isDefEq.respectTransparency false in
/-- An actual coframe pullback identity identifies its inverse field with
the native vector-field pullback. Both inverses are used only where their
invertibility has been established. -/
theorem inverse_coframe_eq_mpullback
    (f : PartialDiffeomorph I 𝓘(ℝ, Q) M Q ∞)
    (theta : Q → Q →L[ℝ] E)
    (omega : ∀ x : M, TangentSpace I x ≃L[ℝ] E)
    (hinverse : ∀ z ∈ f.target, (theta z).IsInvertible)
    (hf : ∀ x ∈ f.source,
      (theta (f x)).comp (mfderiv I 𝓘(ℝ, Q) f x) = (omega x).toContinuousLinearMap)
    (v : E) {x : M} (hx : x ∈ f.source) :
    (omega x).symm v =
      VectorField.mpullback I 𝓘(ℝ, Q) f (fun y => (theta y).inverse v) x := by
  obtain ⟨a, ha⟩ := hinverse (f x) (f.toPartialEquiv.map_source hx)
  obtain ⟨b, hb⟩ := (f.isLocalDiffeomorphAt I 𝓘(ℝ, Q) ∞ hx).isInvertible_mfderiv (by simp)
  apply (omega x).injective
  rw [(omega x).apply_symm_apply]
  change v = omega x ((mfderiv I 𝓘(ℝ, Q) f x).inverse ((theta (f x)).inverse v))
  have he := hf x hx
  rw [← ha, ← hb] at he
  rw [← ha, ← hb, ContinuousLinearMap.inverse_equiv,
    ContinuousLinearMap.inverse_equiv]
  have he' := congrArg (fun T : P →L[ℝ] E => T (b.symm (a.symm v))) he
  have hc : a (b (b.symm (a.symm v))) = v :=
    (congrArg a (b.apply_symm_apply (a.symm v))).trans (a.apply_symm_apply v)
  exact hc.symm.trans he'

/-- A pointwise coframe whose actual realization charts are smooth has
smooth inverse fields. The domain of the target inverse is local, and the
charts are allowed to have different target neighborhoods. -/
theorem contMDiff_inverse_coframe_of_charts {ι : Type*}
    (f : ι → PartialDiffeomorph I 𝓘(ℝ, Q) M Q ∞)
    (hcover : ∀ x : M, ∃ i, x ∈ (f i).source)
    (theta : Q → Q →L[ℝ] E) (htheta : ContDiff ℝ ∞ theta)
    (omega : ∀ x : M, TangentSpace I x ≃L[ℝ] E)
    (hinverse : ∀ i, ∀ z ∈ (f i).target, (theta z).IsInvertible)
    (hf : ∀ i, ∀ x ∈ (f i).source,
      (theta (f i x)).comp (mfderiv I 𝓘(ℝ, Q) (f i) x) =
        (omega x).toContinuousLinearMap)
    (v : E) :
    ContMDiff I I.tangent ∞ (fun x => (⟨x, (omega x).symm v⟩ : TangentBundle I M)) := by
  intro x
  obtain ⟨i, hx⟩ := hcover x
  have hti := hinverse i (f i x) ((f i).toPartialEquiv.map_source hx)
  have hV : ContDiffAt ℝ ∞ (fun y => (theta y).inverse v) (f i x) :=
    (hti.contDiffAt_map_inverse.comp _ htheta.contDiffAt).clm_apply contDiffAt_const
  have hfield := (contMDiffAt_vectorSpace_iff_contDiffAt.mpr hV).mpullback_vectorField_preimage
    ((f i).contMDiffOn.contMDiffAt ((f i).open_source.mem_nhds hx))
    (((f i).isLocalDiffeomorphAt I 𝓘(ℝ, Q) ∞ hx).isInvertible_mfderiv (by simp)) (by simp)
  apply hfield.congr_of_eventuallyEq
  filter_upwards [(f i).open_source.mem_nhds hx] with y hy
  congr 1
  exact inverse_coframe_eq_mpullback (f i) theta omega (hinverse i) (hf i) v hy

set_option backward.isDefEq.respectTransparency false in
/-- The actual manifold bracket of inverse-coframe fields is computed from
the Maurer--Cartan equation in any one realization chart containing the
point. This does not assume a Lie action or a prior field bracket law. -/
theorem mlieBracket_inverse_coframe_of_chart
    (f : PartialDiffeomorph I 𝓘(ℝ, Q) M Q ∞)
    (theta : Q → Q →L[ℝ] E) (htheta : ContDiff ℝ ∞ theta)
    (omega : ∀ x : M, TangentSpace I x ≃L[ℝ] E)
    (hinverse : ∀ z ∈ f.target, (theta z).IsInvertible)
    (hf : ∀ x ∈ f.source,
      (theta (f x)).comp (mfderiv I 𝓘(ℝ, Q) f x) = (omega x).toContinuousLinearMap)
    (B : E →L[ℝ] E →L[ℝ] E)
    (hMC : ∀ y ∈ f.target, ∀ a b : Q,
      fderiv ℝ theta y a b - fderiv ℝ theta y b a + B (theta y a) (theta y b) = 0)
    (u v : E) {x : M} (hx : x ∈ f.source) :
    VectorField.mlieBracket I (fun y => (omega y).symm u)
      (fun y => (omega y).symm v) x = (omega x).symm (B u v) := by
  let : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  let A : Q → E →L[ℝ] Q := fun y => (theta y).inverse
  have hA : ContDiffOn ℝ ∞ A f.target := by
    intro y hy
    exact ((hinverse y hy).contDiffAt_map_inverse.comp y htheta.contDiffAt).contDiffWithinAt
  have hinv (y : Q) (hy : y ∈ f.target) :
      (theta y).comp (A y) = ContinuousLinearMap.id ℝ E ∧
        (A y).comp (theta y) = ContinuousLinearMap.id ℝ Q := by
    obtain ⟨e, he⟩ := hinverse y hy
    dsimp [A]
    rw [← he, ContinuousLinearMap.inverse_equiv]
    constructor <;> ext w <;> simp
  have he (w : E) : (fun y => (omega y).symm w) =ᶠ[𝓝 x]
      VectorField.mpullback I 𝓘(ℝ, Q) f (fun y => A y w) := by
    filter_upwards [f.open_source.mem_nhds hx] with y hy
    exact inverse_coframe_eq_mpullback f theta omega hinverse hf w hy
  have hV (w : E) : ContMDiffAt 𝓘(ℝ, Q) (𝓘(ℝ, Q)).tangent ∞
      (fun y => (⟨y, A y w⟩ : TangentBundle 𝓘(ℝ, Q) Q)) (f x) :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr
      ((hA.contDiffAt (f.open_target.mem_nhds (f.toPartialEquiv.map_source hx))).clm_apply
        contDiffAt_const)
  rw [(he u).mlieBracket_vectorField_eq (he v),
    ← VectorField.mpullback_mlieBracket
      ((hV u).mdifferentiableAt (by simp)) ((hV v).mdifferentiableAt (by simp))
      (f.contMDiffOn.contMDiffAt (f.open_source.mem_nhds hx)) (by simp)]
  rw [inverse_coframe_eq_mpullback f theta omega hinverse hf (B u v) hx]
  change (mfderiv I 𝓘(ℝ, Q) f x).inverse
      (VectorField.mlieBracket 𝓘(ℝ, Q) (fun y => A y u) (fun y => A y v) (f x)) =
    (mfderiv I 𝓘(ℝ, Q) f x).inverse (A (f x) (B u v))
  congr 1
  rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin,
    VectorField.lieBracketWithin_univ]
  exact lieBracket_inverse_coframe theta A B f.open_target
    (htheta.differentiable (by simp)).differentiableOn
    (hA.differentiableOn (by simp)) hinv hMC u v (f.toPartialEquiv.map_source hx)

end LocalCoframe
