/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Conformal.Scalar
import DifferentialGeometry.Geometry.Metric.Euclidean
import DifferentialGeometry.Geometry.Metric.Pullback.Composition

/-! # Recovering both the soliton metric and its potential from the flat conformal metrics

The same translation that aligns the Euclidean radii aligns the potentials and cancels
the conformal factors in the metric pullback.
-/

open Set Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
noncomputable section
namespace BryantBlueprint

local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "δ" => DifferentialGeometry.euclideanMetric (E := Euc 4)

/-- Euclidean translation sending the given center to the origin. -/
def translateCenter (a : Euc 4) : Euc 4 ≃ₘ⟮I₄, I₄⟯ Euc 4 where
  toEquiv :=
    { toFun := fun x => x - a
      invFun := fun x => x + a
      left_inv := fun x => sub_add_cancel x a
      right_inv := fun x => add_sub_cancel_right x a }
  contMDiff_toFun := (contDiff_id.sub contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff

/-- The center translation preserves the actual constant metric. -/
theorem pullback_translateCenter (a : Euc 4) :
    Diffeomorph.pullbackMetricCross δ (translateCenter a) = δ := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [Diffeomorph.pullbackMetricCross_inner, euclideanMetric_inner, euclideanMetric_inner]
  have hd : mfderiv I₄ I₄ (translateCenter a) x = ContinuousLinearMap.id ℝ (Euc 4) := by
    change mfderiv I₄ I₄ (fun y : Euc 4 => y - a) x = _
    rw [mfderiv_eq_fderiv]
    rw [show fderiv ℝ (fun y : Euc 4 => y - a) x = ContinuousLinearMap.id ℝ (Euc 4) from
      ((hasFDerivAt_id x).sub_const a).fderiv]
    rfl
  rw [hd]
  rfl

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [TopologicalSpace N] [ChartedSpace (Euc 4) N] [IsManifold I₄ ∞ N] [T3Space N]
  {g : SmoothRiemannianMetric I₄ M} {gB : SmoothRiemannianMetric I₄ N}
  {f : C^∞⟮I₄, M; ℝ⟯} {fB : C^∞⟮I₄, N; ℝ⟯}

omit [T3Space N] in
/-- An isometry of two equally conformally rescaled metrics, preserving the potential,
is an isometry of the original metric and potential pair. -/
theorem identifies_of_conformal_pullback (T : M ≃ₘ⟮I₄, I₄⟯ N) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hf : ∀ x, fB (T x) = f x)
    (hmetric : Diffeomorph.pullbackMetricCross
      (conformalMetricOfContDiff gB (fun y => φ (fB y)) (hφ.contMDiff.comp fB.contMDiff)) T =
      conformalMetricOfContDiff g (fun y => φ (f y)) (hφ.contMDiff.comp f.contMDiff)) :
    Identifies g f gB fB := by
  refine ⟨T, SmoothRiemannianMetric.ext_inner fun x v w => ?_, hf⟩
  have he := congrArg (fun m : SmoothRiemannianMetric I₄ M => m.inner x v w) hmetric
  change (Diffeomorph.pullbackMetricCross _ T).inner x v w = _ at he
  rw [Diffeomorph.pullbackMetricCross_inner, conformalMetricOfContDiff_inner,
    conformalMetricOfContDiff_inner, hf] at he
  rw [Diffeomorph.pullbackMetricCross_inner]
  exact mul_left_cancel₀ (Real.exp_pos _).ne' he

/-- Once Euclidean eikonal rigidity locates the center, the two Euclidean coordinate maps
give one global diffeomorphism pulling back both the metric and its normalized potential. -/
theorem identifies_of_euclidean_radii {φ ρ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hρ : InjOn ρ (Ici 0))
    (hf : ∀ p, 0 ≤ f p) (hfB : ∀ q, 0 ≤ fB q)
    (E : M ≃ₘ⟮I₄, I₄⟯ Euc 4) (D : N ≃ₘ⟮I₄, I₄⟯ Euc 4) (a : Euc 4)
    (hE : Diffeomorph.pullbackMetricCross δ E =
      conformalMetricOfContDiff g (fun p => φ (f p)) (hφ.contMDiff.comp f.contMDiff))
    (hD : Diffeomorph.pullbackMetricCross δ D =
      conformalMetricOfContDiff gB (fun p => φ (fB p)) (hφ.contMDiff.comp fB.contMDiff))
    (hrad : ∀ p, ρ (f p) = dist (E p) a) (href : ∀ q, ρ (fB q) = ‖D q‖) :
    Identifies g f gB fB := by
  let T := (E.trans (translateCenter a)).trans D.symm
  have hTD : T.trans D = E.trans (translateCenter a) := by
    apply _root_.Diffeomorph.ext
    intro p
    exact D.apply_symm_apply _
  apply identifies_of_conformal_pullback (g := g) (gB := gB) T hφ
  · intro p
    apply hρ (hfB _) (hf _)
    rw [href, hrad, dist_eq_norm]
    exact congrArg norm (DFunLike.congr_fun hTD p)
  · rw [← hD, Diffeomorph.pullbackMetricCross_trans, hTD,
      ← Diffeomorph.pullbackMetricCross_trans, pullback_translateCenter, hE]

end BryantBlueprint
