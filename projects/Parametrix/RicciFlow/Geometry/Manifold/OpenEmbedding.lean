/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.ParametricCompactTransport
import DifferentialGeometry.Topology.Embedding.Diffeomorph
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Opens

/-!
# Retaining an open smooth embedding as a partial diffeomorphism

The inverse smoothness is derived from the actual smooth embedding. No inverse
map or local metric identity is assumed. A point of the open source supplies the
nonemptiness needed to extend the maps outside their exact domains.
-/
set_option autoImplicit false
noncomputable section
open Set Function Manifold TopologicalSpace
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Manifold
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N]

/-- An actual open smooth embedding has a partial diffeomorphism with precisely
the original source and image, and precisely the original differential. -/
theorem exists_partialDiffeomorph_of_open_smooth_embedding
    (U : Opens M) [Nonempty U] (f : U → N)
    (hf : IsSmoothEmbedding I J ∞ f) (ho : IsOpen (range f)) :
    ∃ e : PartialDiffeomorph I J M N ∞,
      e.source = (U : Set M) ∧ e.target = range f ∧
      (∀ x : U, e x = f x) ∧
      ∀ (x : U) (v : TangentSpace I x), mfderiv I J e (x : M) v = mfderiv I J f x v := by
  let V : Opens N := ⟨range f, ho⟩
  let h : U ≃ₜ V := hf.isEmbedding.toHomeomorph
  have hinv (y : V) : f (h.symm y) = (y : N) :=
    congrArg Subtype.val (h.apply_symm_apply y)
  let d : Diffeomorph I J U V ∞ :=
    { toEquiv := h.toEquiv
      contMDiff_toFun := fun x => DifferentialGeometry.codRestr_contMDiffAt
        (fun z => (h z).2) hf.contMDiff.contMDiffAt
      contMDiff_invFun := (ContMDiff.iff_comp_isImmersion hf.isImmersion).mpr
        ⟨h.symm.continuous, contMDiff_subtype_val.congr hinv⟩ }
  let : Nonempty V := ⟨h (Classical.choice (inferInstance : Nonempty U))⟩
  let q := DifferentialGeometry.PartialDiffeomorph.liftTargetOpen
    d.toPartialDiffeomorph rfl
  let e := (DifferentialGeometry.PartialDiffeomorph.liftTargetOpen q.symm rfl).symm
  have he (x : U) : e x = f x := by
    change (d (Function.invFun (Subtype.val : U → M) (x : M)) : N) = f x
    rw [Function.leftInverse_invFun Subtype.val_injective]
    rfl
  refine ⟨e, rfl, rfl, he, ?_⟩
  intro x v
  rw [← DifferentialGeometry.mfderiv_restrict_open e U x]
  have hfun : (fun z : U => e (z : M)) = f := funext he
  rw [hfun]
  rfl

/-- Transport by the given open embedding itself, with zero value outside its
actual image. The definition also covers an empty source. -/
def openEmbeddingTransport {P : Type*} {U : Opens M} (f : U → N)
    (u : P → M → ℝ) (p : P) (z : N) : ℝ := by
  classical
  exact if hz : ∃ x : U, f x = z then u p ((Classical.choose hz : U) : M) else 0

omit [TopologicalSpace N] in
/-- The given embedding recovers the exact original value. -/
theorem openEmbeddingTransport_apply {P : Type*} {U : Opens M}
    (f : U → N) (hf : Injective f) (u : P → M → ℝ) (p : P) (x : U) :
    openEmbeddingTransport f u p (f x) = u p (x : M) := by
  have hx : ∃ z : U, f z = f x := ⟨x, rfl⟩
  rw [openEmbeddingTransport, dite_eq_left hx]
  rw [hf (Classical.choose_spec hx)]

/-- The original embedding transport is exactly the partial-diffeomorphism
transport; no choice of off-domain extension changes it. -/
theorem compactTransport_eq_openEmbeddingTransport {P : Type*} {U : Opens M}
    (f : U → N) (hf : Injective f) (e : PartialDiffeomorph I J M N ∞)
    (heS : e.source = (U : Set M)) (heT : e.target = range f)
    (heF : ∀ x : U, e x = f x) (u : P → M → ℝ) :
    compactTransport e u = openEmbeddingTransport f u := by
  funext p z
  by_cases hz : z ∈ range f
  · obtain ⟨x, rfl⟩ := hz
    rw [openEmbeddingTransport_apply f hf, ← heF x,
      compactTransport_apply e u p (x : M) (heS.symm ▸ x.2)]
  · have hzt : z ∉ e.target := heT.symm ▸ hz
    change ¬ ∃ x : U, f x = z at hz
    rw [openEmbeddingTransport, dite_eq_right hz, compactTransport,
      indicator_of_notMem hzt]

end RicciFlow.Geometry.Manifold
