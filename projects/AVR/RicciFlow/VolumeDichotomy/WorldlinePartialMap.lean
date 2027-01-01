/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Topology.Manifold.OpenEmbedding
import DifferentialGeometry.Topology.Manifold.OpenSubtypeDiffeomorph

/-! # The actual partial diffeomorphism associated to an open worldline carrier -/
noncomputable section
open Set Function TopologicalSpace
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Manifold
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N]

/-- An actual injective local diffeomorphism defined on an open carrier gives a
partial diffeomorphism of the full ambient slices. Its source is exactly that
carrier and its values there are the original map. -/
theorem worldline_exists_partialDiffeomorph_of_open_carrier
    (U : Opens M) (p : U) (φ : U → N) (hφ : IsLocalDiffeomorph I J ∞ φ)
    (hinj : Injective φ) :
    ∃ Φ : PartialDiffeomorph I J M N ∞,
      Φ.source = (U : Set M) ∧ Φ.target = range φ ∧
      ∀ x : U, Φ x = φ x := by
  let V := hφ.image
  let e := diffeomorphOntoImage φ hφ hinj
  let iU := openSubtypePartialDiffeomorph I U ⟨p⟩
  let iV := openSubtypePartialDiffeomorph J V ⟨e p⟩
  let Φ := (iU.symm.trans e.toPartialDiffeomorph).trans iV
  have hiU : iU.target = (U : Set M) := openSubtypePartialDiffeomorph_target _ _ _
  have hiV : iV.target = (V : Set N) := openSubtypePartialDiffeomorph_target _ _ _
  refine ⟨Φ, ?_, ?_, ?_⟩
  · ext x
    change ((x ∈ iU.target ∧ iU.symm x ∈ (univ : Set U)) ∧
      e (iU.symm x) ∈ (univ : Set V)) ↔ x ∈ U
    simp only [mem_univ, and_true, hiU]
    rfl
  · ext y
    change (y ∈ iV.target ∧ (iV.symm y ∈ (univ : Set V) ∧
      e.symm (iV.symm y) ∈ (univ : Set U))) ↔ y ∈ range φ
    simp only [mem_univ, and_self, and_true, hiV]
    rfl
  · intro x
    have hi : iU.symm x = x := openSubtypePartialDiffeomorph_symm_apply _ _ _ x.2
    change (e (iU.symm x) : N) = φ x
    rw [hi]
    rfl


/-- The full-slice partial map has exactly the differential of the original
open-carrier map. This is the genuine derivative used in ball capture. -/
theorem worldline_partialDiffeomorph_mfderiv_open_carrier
    (U : Opens M) (φ : U → N) (Φ : PartialDiffeomorph I J M N ∞)
    (hsource : (U : Set M) ⊆ Φ.source) (heq : ∀ x : U, Φ x = φ x)
    (x : U) :
    mfderiv I J (Φ : M → N) (x : M) = mfderiv I J φ x := by
  have hfun : (Φ : M → N) ∘ (Subtype.val : U → M) = φ := funext heq
  have hΦ := (Φ.contMDiffOn_toFun.contMDiffAt
    (Φ.open_source.mem_nhds (hsource x.2))).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp x hΦ
    (DifferentialGeometry.hasMFDerivAt_subtype_val U x).mdifferentiableAt
  rw [hfun, DifferentialGeometry.mfderiv_subtype_val] at hcomp
  ext v
  have hv := congrArg (fun L => L v) hcomp
  change mfderiv I J φ x v = mfderiv I J (Φ : M → N) (x : M) v at hv
  exact hv.symm

end RicciFlow.VolumeDichotomy
