/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.CoframeAtlas
import RicciFlow.Geometry.Manifold.AtlasIdentity
import RicciFlow.Geometry.Manifold.CoframeVectorField

/-! # The actual smooth coframe on a realization atlas

The new coframe is the differential pullback by the actual C1 identity
comparison. Its realization charts, smooth inverse fields and exact relation
to the original coframe are all retained.
-/

noncomputable section
open Set Filter Manifold DifferentialGeometry.Topology.Manifold
open scoped Topology ContDiff Manifold
namespace LocalCoframe
variable {P Q E H M ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ P H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

omit [CompleteSpace P] [IsManifold I 1 M] in
set_option backward.isDefEq.respectTransparency false in
/-- Actual C1 realization charts produce a pointwise coframe in the new
smooth atlas, its smooth inverse fields, and its exact differential relation
to the old coframe. The new charts are the very same partial homeomorphisms.
No smoothness of the old coframe is assumed. -/
theorem exists_coframe_on_realization_atlas
    (f : ι → PartialDiffeomorph I 𝓘(ℝ, Q) M Q 1)
    (hcover : ∀ x : M, ∃ i, x ∈ (f i).source)
    (theta : Q → Q →L[ℝ] E) (htheta : ContDiff ℝ ∞ theta)
    (omega : ∀ x : M, TangentSpace I x ≃L[ℝ] E)
    (hinverse : ∀ i, ∀ z ∈ (f i).target, (theta z).IsInvertible)
    (hf : ∀ i, ∀ x ∈ (f i).source,
      (theta (f i x)).comp (mfderiv I 𝓘(ℝ, Q) (f i) x) =
        (omega x).toContinuousLinearMap) :
    let _ := chartedSpaceOfOpenCover (fun i => (f i).toOpenPartialHomeomorph) hcover
    let _ : IsManifold 𝓘(ℝ, Q) ∞ M :=
      isManifold_coframe_charts f hcover theta htheta hinverse
        (fun x => (omega x).toContinuousLinearMap) hf
    ∃ omegaNew : ∀ x : M, TangentSpace 𝓘(ℝ, Q) x ≃L[ℝ] E,
    ∃ g : ι → PartialDiffeomorph 𝓘(ℝ, Q) 𝓘(ℝ, Q) M Q ∞,
      (∀ i, (g i).toOpenPartialHomeomorph = (f i).toOpenPartialHomeomorph) ∧
      (∀ i, ∀ x ∈ (g i).source,
        (theta (g i x)).comp (mfderiv 𝓘(ℝ, Q) 𝓘(ℝ, Q) (g i) x) =
          (omegaNew x).toContinuousLinearMap) ∧
      (∀ v : E, ContMDiff 𝓘(ℝ, Q) (𝓘(ℝ, Q)).tangent ∞
        (fun x => (⟨x, (omegaNew x).symm v⟩ : TangentBundle 𝓘(ℝ, Q) M))) ∧
      ∀ x : M, (omegaNew x).toContinuousLinearMap.comp
        (mfderiv I 𝓘(ℝ, Q) (id : M → M) x) = (omega x).toContinuousLinearMap := by
  let _ := chartedSpaceOfOpenCover (fun i => (f i).toOpenPartialHomeomorph) hcover
  let : IsManifold 𝓘(ℝ, Q) ∞ M :=
    isManifold_coframe_charts f hcover theta htheta hinverse
      (fun x => (omega x).toContinuousLinearMap) hf
  have hatlas (i : ι) : (f i).toOpenPartialHomeomorph ∈ IsManifold.maximalAtlas 𝓘(ℝ, Q) ∞ M :=
    IsManifold.subset_maximalAtlas ⟨i, rfl⟩
  let g (i : ι) : PartialDiffeomorph 𝓘(ℝ, Q) 𝓘(ℝ, Q) M Q ∞ :=
    { (f i).toPartialEquiv with
      open_source := (f i).open_source
      open_target := (f i).open_target
      contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas (hatlas i)
      contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas (hatlas i) }
  obtain ⟨e, he, hi⟩ := exists_identity_diffeomorph_of_partialDiffeomorph_cover f hcover
  let omegaNew (x : M) : TangentSpace 𝓘(ℝ, Q) x ≃L[ℝ] E :=
    (e.symm.mfderivToContinuousLinearEquiv (by simp) x).trans (omega (e.symm x))
  have hnew (i : ι) (x : M) (hx : x ∈ (g i).source) :
      (theta (g i x)).comp (mfderiv 𝓘(ℝ, Q) 𝓘(ℝ, Q) (g i) x) =
        (omegaNew x).toContinuousLinearMap := by
    have hix : e.symm x = x := congrFun hi x
    have hixs : e.symm x ∈ (f i).source := by rw [hix]; exact hx
    have hfe : ((f i) ∘ e.symm : M → Q) = g i := by
      funext y
      change f i (e.symm y) = f i y
      rw [congrFun hi y]
      rfl
    have hcomp := mfderiv_comp x
      (((f i).contMDiffOn.contMDiffAt ((f i).open_source.mem_nhds hixs)).mdifferentiableAt
        (by simp))
      (e.symm.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    rw [hfe] at hcomp
    rw [hcomp, ← ContinuousLinearMap.comp_assoc]
    change ((theta (f i x)).comp (mfderiv I 𝓘(ℝ, Q) (f i) (e.symm x))).comp
      (mfderiv 𝓘(ℝ, Q) I e.symm x) = (omegaNew x).toContinuousLinearMap
    have ht : theta (f i x) = theta (f i (e.symm x)) := by rw [hix]
    rw [ht, hf i _ hixs]
    rfl
  refine ⟨omegaNew, g, fun _ => rfl, hnew, ?_, ?_⟩
  · exact contMDiff_inverse_coframe_of_charts g hcover theta htheta omegaNew hinverse hnew
  · intro x
    have hex : e x = x := congrFun he x
    have hc := congrArg (fun T : P →L[ℝ] P => T)
      (mfderiv_comp x
        (e.symm.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
        (e.contMDiff.contMDiffAt.mdifferentiableAt (by simp)))
    have hid : (e.symm ∘ e : M → M) = id := by funext y; exact e.symm_apply_apply y
    rw [hid, mfderiv_id, hex] at hc
    change (omega (e.symm x)).toContinuousLinearMap.comp
      ((mfderiv 𝓘(ℝ, Q) I e.symm x).comp
        (mfderiv I 𝓘(ℝ, Q) id x)) = _
    rw [← he, ← hc, ContinuousLinearMap.comp_id, congrFun hi x]
    rfl

end LocalCoframe
