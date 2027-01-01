/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.CoframeRegularity
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.SmoothInverse

/-! # Smooth changes between actual C1 coframe realization charts

The common source one-form need not be smooth. Its cancellation in the actual
chain rule makes every chart change preserve the smooth target coframe, and
the full differential equation then upgrades the chart change to smoothness.
-/

noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff Manifold
namespace LocalCoframe
variable {P Q E : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Actual C1 realization charts pulling back the same smooth coframe to the
same source form have a smooth transition on its true overlap domain. -/
theorem contDiffOn_transition_of_common_pullback
    (f g : PartialDiffeomorph 𝓘(ℝ, P) 𝓘(ℝ, Q) P Q 1)
    (theta : Q → Q →L[ℝ] E) (htheta : ContDiff ℝ ∞ theta)
    (hinverse : ∀ z ∈ g.target, (theta z).IsInvertible)
    (omega : P → P →L[ℝ] E)
    (hf : ∀ y ∈ f.source, (theta (f y)).comp (fderiv ℝ f y) = omega y)
    (hg : ∀ y ∈ g.source, (theta (g y)).comp (fderiv ℝ g y) = omega y) :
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
  have hfd : DifferentiableAt ℝ f (f.symm x) :=
    (contMDiffAt_iff_contDiffAt.mp
      (f.contMDiffOn.contMDiffAt (f.open_source.mem_nhds hyf))).differentiableAt_one
  have hgd : DifferentiableAt ℝ g (f.symm x) :=
    (contMDiffAt_iff_contDiffAt.mp
      (g.contMDiffOn.contMDiffAt (g.open_source.mem_nhds hyg))).differentiableAt_one
  have hfi : DifferentiableAt ℝ f.symm x :=
    (contMDiffAt_iff_contDiffAt.mp
      (f.symm.contMDiffOn.contMDiffAt (f.open_target.mem_nhds hxf))).differentiableAt_one
  have hTD : fderiv ℝ T x = (fderiv ℝ g (f.symm x)).comp (fderiv ℝ f.symm x) := by
    exact (hgd.hasFDerivAt.comp x hfi.hasFDerivAt).fderiv
  have he : (f ∘ f.symm : Q → Q) =ᶠ[𝓝 x] id := by
    filter_upwards [f.open_target.mem_nhds hxf] with z hz
    exact f.toPartialEquiv.right_inv hz
  have hcancel : (fderiv ℝ f (f.symm x)).comp (fderiv ℝ f.symm x) =
      ContinuousLinearMap.id ℝ Q := by
    calc _ = fderiv ℝ (f ∘ f.symm : Q → Q) x :=
        (hfd.hasFDerivAt.comp x hfi.hasFDerivAt).fderiv.symm
      _ = fderiv ℝ id x := he.fderiv_eq
      _ = _ := fderiv_id
  change (theta (g (f.symm x))).comp (fderiv ℝ T x) = theta x
  rw [hTD, ← ContinuousLinearMap.comp_assoc, hg _ hyg, ← hf _ hyf,
    ContinuousLinearMap.comp_assoc, hcancel, ContinuousLinearMap.comp_id]
  exact congrArg theta (f.toPartialEquiv.right_inv hxf)

end LocalCoframe
