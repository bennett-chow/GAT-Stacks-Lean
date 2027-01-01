/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! # Smooth compactly supported maps with prescribed differential -/

noncomputable section
open Set Filter Bundle
open scoped Manifold ContDiff Topology

namespace Manifold

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Any continuous linear map on a tangent space is the differential of a
smooth compactly supported map. The differential is the intrinsic one. -/
theorem exists_contMDiff_mfderiv_eq (x : M) (L : TangentSpace I x →L[ℝ] F) :
    ∃ f : M → F, ContMDiff I 𝓘(ℝ, F) ∞ f ∧ HasCompactSupport f ∧
      mfderiv I 𝓘(ℝ, F) f x = L := by
  let χ : SmoothBumpFunction I x := Classical.choice inferInstance
  let p : M → E := fun y => χ y • extChartAt I x y
  have hp : ContMDiff I 𝓘(ℝ, E) ∞ p := χ.contMDiff_smul contMDiffOn_extChartAt
  have hc : HasCompactSupport p := χ.hasCompactSupport.mono'
    (subset_tsupport p |>.trans (tsupport_smul_subset_left _ _))
  have he : p =ᶠ[𝓝 x] extChartAt I x := by
    filter_upwards [χ.eventuallyEq_one] with y hy
    change χ y • extChartAt I x y = extChartAt I x y
    rw [hy, Pi.one_apply, one_smul]
  have hd : mfderiv I 𝓘(ℝ, E) p x = ContinuousLinearMap.id ℝ E := by
    have hh := he.mfderiv_eq (I := I) (I' := 𝓘(ℝ, E))
    rw [mfderiv_extChartAt_self] at hh
    ext v
    exact congrArg (fun A => A v) hh
  let L' : E →L[ℝ] F := L
  refine ⟨L' ∘ p, L'.contDiff.contMDiff.comp hp, hc.comp_left (map_zero L'), ?_⟩
  rw [mfderiv_comp x L'.differentiableAt.mdifferentiableAt
    (hp.mdifferentiableAt (by simp)), L'.mfderiv_eq, hd]
  ext v
  rfl

end Manifold
