/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.RegularLevelCurve
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Curves in a regular manifold level

At a single regular point, each vector killed by the differential is the
velocity of a smooth local level curve. Only the germ of the function at the
point is used; other points on the same level may be critical.
-/

open Set Filter Manifold
open scoped Topology ContDiff Manifold
noncomputable section
namespace BryantBlueprint.SphericalEnd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Realize a prescribed tangent in the kernel of a regular differential by a
two-times differentiable curve remaining in the actual level near zero. -/
theorem exists_curve_on_regular_manifold_level {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x) (v w : TangentSpace I x)
    (hv : mvfderiv I f x v = 0) (hw : mvfderiv I f x w ≠ 0) :
    ∃ γ : ℝ → M, γ 0 = x ∧ ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ 0 ∧
      mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) = v ∧
      (f ∘ γ) =ᶠ[𝓝 0] fun _ => f x := by
  let A := extChartAt I x
  let p := A x
  let F := f ∘ A.symm
  have hleft : A.symm p = x := A.left_inv (mem_extChartAt_source x)
  have hs : ContMDiffAt 𝓘(ℝ, E) I 2 A.symm p := by
    simpa only [I.range_eq_univ, contMDiffWithinAt_univ] using
      (contMDiffWithinAt_extChartAt_symm_range_self (I := I) (n := 2) x)
  have hF : ContDiffAt ℝ 2 F p := ((hleft ▸ hf).comp p hs).contDiffAt
  have hd : fderiv ℝ F p = mvfderiv I f x := by
    rw [(hf.mdifferentiableAt (by norm_num)).mvfderiv, I.range_eq_univ, fderivWithin_univ]
    rfl
  obtain ⟨η, hη0, hηv, hηreg, hconst⟩ := exists_curve_on_regular_level hF
    (hd ▸ hv) (hd ▸ hw)
  let γ := A.symm ∘ η
  have hγ0 : γ 0 = x := (congrArg A.symm hη0).trans hleft
  have hinv : mfderiv 𝓘(ℝ, E) I A.symm p = ContinuousLinearMap.id ℝ E := by
    simpa only [A, p, I.range_eq_univ, mfderivWithin_univ] using!
      (mfderivWithin_range_extChartAt_symm (I := I) (x := x))
  have hηv' : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) η 0 (1 : ℝ) = v := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ η 0 1 = v
    exact hηv.deriv
  refine ⟨γ, hγ0, (hη0 ▸ hs).comp 0 hηreg.contMDiffAt, ?_, ?_⟩
  · rw [show γ = A.symm ∘ η from rfl, mfderiv_comp 0
      ((hη0 ▸ hs).mdifferentiableAt (by norm_num))
      (hηreg.contMDiffAt.mdifferentiableAt (by norm_num))]
    change mfderiv 𝓘(ℝ, E) I A.symm (η 0) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) η 0 (1 : ℝ)) = v
    rw [hηv', hη0, hinv]
    rfl
  · change (F ∘ η) =ᶠ[𝓝 0] fun _ => f x
    simpa only [F, Function.comp_apply, hleft] using hconst

end BryantBlueprint.SphericalEnd
