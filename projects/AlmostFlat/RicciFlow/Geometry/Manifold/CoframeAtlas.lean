/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.CoframeRegularity
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import DifferentialGeometry.Topology.Manifold.OpenCoverAtlas

/-! # A smooth atlas from actual C1 coframe realization charts

The common source form need not be smooth in the original atlas. Cancelling
its actual pullback equations proves smooth transition maps and yields a new
smooth atlas on the unchanged topological space.
-/

noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff Manifold
namespace LocalCoframe
variable {P Q E H M : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ P H}
  [TopologicalSpace M] [ChartedSpace H M]

set_option backward.isDefEq.respectTransparency false in
/-- Actual C1 realization charts of a manifold pulling back a smooth target
coframe to the same source form have smooth transition maps. -/
theorem contDiffOn_manifold_transition_of_common_pullback
    (f g : PartialDiffeomorph I 𝓘(ℝ, Q) M Q 1)
    (theta : Q → Q →L[ℝ] E) (htheta : ContDiff ℝ ∞ theta)
    (hinverse : ∀ z ∈ g.target, (theta z).IsInvertible)
    (omega : ∀ x : M, TangentSpace I x →L[ℝ] E)
    (hf : ∀ y ∈ f.source, (theta (f y)).comp (mfderiv I 𝓘(ℝ, Q) f y) = omega y)
    (hg : ∀ y ∈ g.source, (theta (g y)).comp (mfderiv I 𝓘(ℝ, Q) g y) = omega y) :
    ContDiffOn ℝ ∞ (f.symm.trans g) (f.symm.trans g).source := by
  let T := f.symm.trans g
  have hT : ContDiffOn ℝ 1 T T.source := contMDiffOn_iff_contDiffOn.mp T.contMDiffOn
  apply contDiffOn_of_pullback_eq T.open_source g.open_target theta htheta.contDiffOn
    hinverse theta htheta.contDiffOn hT.differentiableOn_one
    (fun x hx => g.toPartialEquiv.map_source hx.2)
  intro x hx
  have hxf : x ∈ f.target := hx.1
  have hyf : f.symm x ∈ f.source := f.toPartialEquiv.map_target hxf
  have hyg : f.symm x ∈ g.source := hx.2
  have hfd := (f.contMDiffOn.contMDiffAt (f.open_source.mem_nhds hyf)).mdifferentiableAt
    (by simp)
  have hgd := (g.contMDiffOn.contMDiffAt (g.open_source.mem_nhds hyg)).mdifferentiableAt
    (by simp)
  have hfi := (f.symm.contMDiffOn.contMDiffAt
    (f.open_target.mem_nhds hxf)).mdifferentiableAt (by simp)
  have hTD : fderiv ℝ T x = (mfderiv I 𝓘(ℝ, Q) g (f.symm x)).comp
      (mfderiv 𝓘(ℝ, Q) I f.symm x) := by
    simpa only [mfderiv_eq_fderiv] using! mfderiv_comp x hgd hfi
  have he : (f ∘ f.symm : Q → Q) =ᶠ[𝓝 x] id := by
    filter_upwards [f.open_target.mem_nhds hxf] with z hz
    exact f.toPartialEquiv.right_inv hz
  have hcancel : (mfderiv I 𝓘(ℝ, Q) f (f.symm x)).comp
      (mfderiv 𝓘(ℝ, Q) I f.symm x) = ContinuousLinearMap.id ℝ Q := by
    have h := mfderiv_comp x hfd hfi
    rw [mfderiv_eq_fderiv] at h
    exact h.symm.trans (he.fderiv_eq.trans fderiv_id)
  change (theta (g (f.symm x))).comp (fderiv ℝ T x) = theta x
  rw [hTD, ← ContinuousLinearMap.comp_assoc, hg _ hyg, ← hf _ hyf,
    ContinuousLinearMap.comp_assoc, hcancel, ContinuousLinearMap.comp_id]
  exact congrArg theta (f.toPartialEquiv.right_inv hxf)

/-- An actual covering family of C1 realization charts gives a smooth atlas
on the same topological space. The atlas is the pinned open-cover atlas of
these very charts, rather than an independently supplied smooth structure. -/
theorem isManifold_coframe_charts {ι : Type*}
    (f : ι → PartialDiffeomorph I 𝓘(ℝ, Q) M Q 1)
    (hcover : ∀ x : M, ∃ i, x ∈ (f i).source)
    (theta : Q → Q →L[ℝ] E) (htheta : ContDiff ℝ ∞ theta)
    (hinverse : ∀ i, ∀ z ∈ (f i).target, (theta z).IsInvertible)
    (omega : ∀ x : M, TangentSpace I x →L[ℝ] E)
    (hf : ∀ i, ∀ y ∈ (f i).source,
      (theta (f i y)).comp (mfderiv I 𝓘(ℝ, Q) (f i) y) = omega y) :
    let _ := DifferentialGeometry.Topology.Manifold.chartedSpaceOfOpenCover
      (fun i => (f i).toOpenPartialHomeomorph) hcover
    IsManifold 𝓘(ℝ, Q) ∞ M := by
  apply DifferentialGeometry.Topology.Manifold.isManifold_chartedSpaceOfOpenCover
  intro i j
  exact contDiffOn_manifold_transition_of_common_pullback
    (f i) (f j) theta htheta (hinverse j) omega (hf i) (hf j)

end LocalCoframe
