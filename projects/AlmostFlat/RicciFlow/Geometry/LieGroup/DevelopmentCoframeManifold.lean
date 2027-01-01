/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.ProductDifferential
import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.Basic

/-! # Actual C¹ coframe inverse on a manifold source -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Manifold Set
open scoped Manifold ContDiff
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ P K} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J 1 N]

/-- An invertible actual logarithmic differential of a C¹ map on a manifold
gives a genuine local C¹ inverse through the native finite-regularity theorem. -/
theorem isLocalDiffeomorphAt_C1_of_leftTrivializedDifferential_equiv_on_manifold
    (f : N → G) {U : Set N} (hf : ContMDiffOn J I 1 f U) (hU : IsOpen U)
    {x : N} (hx : x ∈ U) (e : P ≃L[ℝ] E)
    (he : ∀ v : TangentSpace J x,
      leftTrivializedDifferential (I := I) (J := J) f x v = e v) :
    IsLocalDiffeomorphAt J I 1 f x := by
  let A : P ≃L[ℝ] E := e.trans
    (show E ≃L[ℝ] E from leftTranslateTangentEquiv (I := I) (f x))
  have hd : mfderiv J I f x = A.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro v
    apply (leftTranslateTangentEquiv (I := I) (f x)).symm.injective
    change leftTrivializedDifferential (I := I) (J := J) f x v =
      (leftTranslateTangentEquiv (I := I) (f x)).symm
        (leftTranslateTangentEquiv (I := I) (f x) (e v))
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact he v
  have hmd := (hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hinv : (mfderiv J I f x).IsInvertible := ⟨A, hd.symm⟩
  have hcoord : (fderiv ℝ (writtenInExtChartAt J I x f) (extChartAt J x x)).IsInvertible := by
    rwa [hmd.mfderiv, J.range_eq_univ, fderivWithin_univ] at hinv
  obtain ⟨Φ, hxΦ, _, heq⟩ :=
    DifferentialGeometry.Coordinates.exists_partialDiffeomorph_of_contMDiffOn
      (n := 1) le_rfl (by simp) hU hx hf hcoord
  exact ⟨Φ, hxΦ, heq⟩

end LieGroup
