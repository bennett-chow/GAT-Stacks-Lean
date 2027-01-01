/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.LevelContact
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.ManifoldLevelCurve
import DifferentialGeometry.Geometry.Comparison.Variation.Curve.PrescribedTangentInOpenSet
import DifferentialGeometry.Analysis.Calculus.Derivative.Curve
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Oriented first and second variation at a regular level

A smooth function minimized on the superlevel side has nonnegative derivative
in every strictly outward direction. Its differential at contact is a
nonnegative multiple of the potential differential; the same multiplier
compares their tangential Hessians.
-/

open Set Filter Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Calculus DifferentialGeometry.Geometry.Riemannian.Variation
noncomputable section
namespace BryantBlueprint.SphericalEnd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem slope_nonneg_at_superlevel {f r : ℝ → ℝ} {d e : ℝ}
    (hf : HasDerivAt f d 0) (hr : HasDerivAt r e 0) (hd : 0 < d)
    (hc : ∀ᶠ t in 𝓝 0, f 0 ≤ f t → r 0 ≤ r t) : 0 ≤ e := by
  have hf' := (hasDerivAt_iff_tendsto_slope_left_right.mp hf).2
  have hr' := (hasDerivAt_iff_tendsto_slope_left_right.mp hr).2
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hr'
  filter_upwards [self_mem_nhdsWithin, hf'.eventually (Ioi_mem_nhds hd),
    hc.filter_mono nhdsWithin_le_nhds] with t ht hpos h
  simp only [slope_def_field, sub_zero] at hpos ⊢
  exact div_nonneg (sub_nonneg.mpr (h (le_of_lt (sub_pos.mp
    ((div_pos_iff_of_pos_right ht).mp hpos))))) ht.le

/-- A constrained minimum on the superlevel side gives the signed Lagrange
multiplier and the Hessian comparison for every tangent to the level. -/
theorem exists_nonneg_multiplier_at_superlevel_contact (g : SmoothRiemannianMetric I M)
    {f r : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x)
    (hr : ContMDiffAt I 𝓘(ℝ, ℝ) 2 r x) (w : TangentSpace I x)
    (hw : 0 < mvfderiv I f x w) (hc : ∀ᶠ y in 𝓝 x, f x ≤ f y → r x ≤ r y) :
    ∃ b : ℝ, 0 ≤ b ∧ mvfderiv I r x = b • mvfderiv I f x ∧
      ∀ v : TangentSpace I x, mvfderiv I f x v = 0 →
        b * abstractHessian g f x v v ≤ abstractHessian g r x v v := by
  have along {F : M → ℝ} (hF : ContMDiffAt I 𝓘(ℝ, ℝ) 2 F x) {γ : ℝ → M}
      (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ 0) (h0 : γ 0 = x) (v : TangentSpace I x)
      (hv : mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) = v) :
      HasDerivAt (F ∘ γ) (mvfderiv I F x v) 0 := by
    have h := hasDerivAt_comp_mfderiv_along I F γ 0
      ((h0 ▸ hF).mdifferentiableAt (by norm_num)) (hγ.mdifferentiableAt (by norm_num))
    change HasDerivAt (F ∘ γ) (mvfderiv I F (γ 0) (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ))) 0 at h
    rwa [hv, h0] at h
  have on_curve {γ : ℝ → M} (hγ : ContinuousAt γ 0) (h0 : γ 0 = x) :
      ∀ᶠ t in 𝓝 0, (f ∘ γ) 0 ≤ (f ∘ γ) t → (r ∘ γ) 0 ≤ (r ∘ γ) t := by
    simpa only [Function.comp_apply, h0] using (h0 ▸ hγ.tendsto).eventually hc
  obtain ⟨γ, hγ, _, h0, hv⟩ := exists_smooth_curve (I := I) x w univ isOpen_univ (mem_univ x)
  have hs := (hγ.of_le (show (2 : ℕ∞ω) ≤ ∞ by norm_num)).contMDiffAt (x := 0)
  have hrw := slope_nonneg_at_superlevel (along hf hs h0 w hv) (along hr hs h0 w hv)
    hw (on_curve hγ.continuous.continuousAt h0)
  have minimum {γ : ℝ → M} (hγ : ContinuousAt γ 0) (h0 : γ 0 = x)
      (heq : (f ∘ γ) =ᶠ[𝓝 0] fun _ => f x) : IsLocalMin (r ∘ γ) 0 := by
    filter_upwards [on_curve hγ h0, heq] with t ht he
    exact ht (le_of_eq ((congrArg f h0).trans he.symm))
  have vanish (v : TangentSpace I x) (hv : mvfderiv I f x v = 0) : mvfderiv I r x v = 0 := by
    obtain ⟨σ, h0, hσ, hd, heq⟩ := exists_curve_on_regular_manifold_level hf v w hv hw.ne'
    have hh := minimum hσ.continuousAt h0 heq
    exact (along hr hσ h0 v hd).deriv.symm.trans hh.deriv_eq_zero
  let b := mvfderiv I r x w / mvfderiv I f x w
  have hfactor : mvfderiv I r x = b • mvfderiv I f x := by
    ext v
    let c := mvfderiv I f x v / mvfderiv I f x w
    have hk : mvfderiv I f x (v - c • w) = 0 := by
      simp only [map_sub, map_smul, smul_eq_mul, c, div_mul_cancel₀ _ hw.ne', sub_self]
    have h := vanish _ hk
    simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h
    change mvfderiv I r x v = b * mvfderiv I f x v
    rw [h]
    dsimp only [b, c]
    ring
  refine ⟨b, div_nonneg hrw hw.le, hfactor, fun v hv => ?_⟩
  obtain ⟨σ, h0, hσ, hd, heq⟩ := exists_curve_on_regular_manifold_level hf v w hv hw.ne'
  have hh := abstractHessian_le_at_level_contact g hσ (h0 ▸ hf) (h0 ▸ hr)
    (h0 ▸ heq) (minimum hσ.continuousAt h0 heq) (h0 ▸ hfactor)
  change b * abstractHessian g f (σ 0) (mfderiv 𝓘(ℝ, ℝ) I σ 0 (1 : ℝ))
    (mfderiv 𝓘(ℝ, ℝ) I σ 0 (1 : ℝ)) ≤ abstractHessian g r (σ 0)
      (mfderiv 𝓘(ℝ, ℝ) I σ 0 (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I σ 0 (1 : ℝ)) at hh
  rwa [hd, h0] at hh

end BryantBlueprint.SphericalEnd
