/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.CoframeAffine
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! # Actual coframe parameter derivatives of products of transformations -/

noncomputable section
open Set Manifold
open scoped ContDiff Manifold
namespace LocalCoframe
variable {P S E F H M : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  [TopologicalSpace M] [ChartedSpace H M]

set_option backward.isDefEq.respectTransparency false in
/-- Fixed coframe-affine left composition preserves independence of the
parameter differential from the initial point. -/
theorem coframe_pullback_left_comp
    (omega : ∀ y : M, TangentSpace I y ≃L[ℝ] E) (g : M ≃ₜ M)
    (hg : g ∈ Homeomorph.coframeAffineSubgroup omega)
    (A : P → M → M) (p₀ : M)
    (hA : ∀ p, ContMDiff 𝓘(ℝ, P) I ∞ (fun t => A t p))
    (hApull : ∀ p t,
      (omega (A t p)).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ, P) I (fun s => A s p) t) =
      (omega (A t p₀)).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ, P) I (fun s => A s p₀) t)) (p : M) (t : P) :
    (omega (g (A t p))).toContinuousLinearMap.comp
      (mfderiv 𝓘(ℝ, P) I (fun s => g (A s p)) t) =
    (omega (g (A t p₀))).toContinuousLinearMap.comp
      (mfderiv 𝓘(ℝ, P) I (fun s => g (A s p₀)) t) := by
  obtain ⟨hg, -, K, hK⟩ := hg
  have hd (q : M) : mfderiv 𝓘(ℝ, P) I (fun s => g (A s q)) t =
      (mfderiv I I g (A t q)).comp (mfderiv 𝓘(ℝ, P) I (fun s => A s q) t) :=
    mfderiv_comp t (hg.mdifferentiableAt (by simp)) ((hA q).mdifferentiableAt (by simp))
  rw [hd p, hd p₀, ← ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc, hK, hK,
    ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, hApull p t]

set_option backward.isDefEq.respectTransparency false in
/-- Product families retain initial-point-independent coframe parameter
pullbacks. The mixed differential is the sum of the first parameter
contribution and the actual affine transport of the second contribution. -/
theorem coframe_pullback_family_mul
    (omega : ∀ y : M, TangentSpace I y ≃L[ℝ] E)
    (A : P → M ≃ₜ M) (B : S → M ≃ₜ M) (p₀ : M)
    (hAaffine : ∀ t, A t ∈ Homeomorph.coframeAffineSubgroup omega)
    (hA : ContMDiff (𝓘(ℝ, P).prod I) I ∞ (fun q : P × M => A q.1 q.2))
    (hB : ∀ p, ContMDiff 𝓘(ℝ, S) I ∞ (fun t => B t p))
    (hApull : ∀ p t,
      (omega (A t p)).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ, P) I (fun s => A s p) t) =
      (omega (A t p₀)).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ, P) I (fun s => A s p₀) t))
    (hBpull : ∀ p t,
      (omega (B t p)).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ, S) I (fun s => B s p) t) =
      (omega (B t p₀)).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ, S) I (fun s => B s p₀) t)) (p : M) (q : P × S) :
    (omega (A q.1 (B q.2 p))).toContinuousLinearMap.comp
      (mfderiv 𝓘(ℝ, P × S) I (fun t => A t.1 (B t.2 p)) q) =
    (omega (A q.1 (B q.2 p₀))).toContinuousLinearMap.comp
      (mfderiv 𝓘(ℝ, P × S) I (fun t => A t.1 (B t.2 p₀)) q) := by
  have hC (z : M) : ContMDiff 𝓘(ℝ, P × S) I ∞
      (fun t : P × S => A t.1 (B t.2 z)) :=
    hA.comp (contDiff_fst.contMDiff.prodMk ((hB z).comp contDiff_snd.contMDiff))
  obtain ⟨hAt, -, K, hK⟩ := hAaffine q.1
  ext w
  change P × S at w
  have hd (z : M) :
      mfderiv 𝓘(ℝ, P × S) I (fun t => A t.1 (B t.2 z)) q w =
      mfderiv 𝓘(ℝ, P) I (fun t => A t (B q.2 z)) q.1 w.1 +
      mfderiv 𝓘(ℝ, S) I (fun t => A q.1 (B t z)) q.2 w.2 := by
    have hC' : ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, S)) I ∞
        (fun t : P × S => A t.1 (B t.2 z)) := by
      have hz := hC z
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hz
      exact hz
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact mfderiv_prod_eq_add_apply ((hC' q).mdifferentiableAt (by simp)) (v := w)
  change omega (A q.1 (B q.2 p))
      (mfderiv 𝓘(ℝ, P × S) I (fun t => A t.1 (B t.2 p)) q w) =
    omega (A q.1 (B q.2 p₀))
      (mfderiv 𝓘(ℝ, P × S) I (fun t => A t.1 (B t.2 p₀)) q w)
  rw [hd p, hd p₀, map_add, map_add]
  congr 1
  · exact (congrArg (fun T : P →L[ℝ] E => T w.1)
      (hApull (B q.2 p) q.1)).trans
      (congrArg (fun T : P →L[ℝ] E => T w.1) (hApull (B q.2 p₀) q.1)).symm
  · have hcomp (z : M) : mfderiv 𝓘(ℝ, S) I (fun t => A q.1 (B t z)) q.2 =
        (mfderiv I I (A q.1) (B q.2 z)).comp
          (mfderiv 𝓘(ℝ, S) I (fun t => B t z) q.2) :=
      mfderiv_comp q.2 (hAt.mdifferentiableAt (by simp)) ((hB z).mdifferentiableAt (by simp))
    rw [hcomp p, hcomp p₀]
    have hpoint (z : M) := congrArg (fun T => T
      (mfderiv 𝓘(ℝ, S) I (fun t => B t z) q.2 w.2)) (hK (B q.2 z))
    change omega (A q.1 (B q.2 p))
        (mfderiv I I (A q.1) (B q.2 p) (mfderiv 𝓘(ℝ, S) I (fun t => B t p) q.2 w.2)) =
      omega (A q.1 (B q.2 p₀))
        (mfderiv I I (A q.1) (B q.2 p₀)
          (mfderiv 𝓘(ℝ, S) I (fun t => B t p₀) q.2 w.2))
    exact (hpoint p).trans ((congrArg K
      (congrArg (fun T : S →L[ℝ] E => T w.2) (hBpull p q.2))).trans (hpoint p₀).symm)

end LocalCoframe
