/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.LeviContact
import RicciFlow.Analysis.Elliptic.DiskPenalty
import Mathlib.Tactic.Module

/-! # Local disk forms for time-dependent backgrounds -/

open Filter Matrix
open scoped ContDiff Topology

namespace Complex

/-- Multiplication by a constant passes through the two second derivatives. -/
theorem diskLevi_const_mul (c : ℝ) (f : ℂ → ℝ) (z : ℂ) :
    diskLevi (fun w => c * f w) z = c * diskLevi f z := by
  simp only [diskLevi, deriv_const_mul_field']
  ring

variable {ι X : Type*} [Fintype ι] {γ : (ι → ℂ) → ℂ → X}
  {u v : X → ℝ} {G W : Matrix ι ι ℂ}

/-- The Hermitian coefficients in the same family of coordinate disks.
Only a germ at zero must agree with the scalar pullback. -/
def IsDiskForm (γ : (ι → ℂ) → ℂ → X) (u : X → ℝ) (G : Matrix ι ι ℂ) : Prop :=
  ∀ w, ∃ f : ℂ → ℝ, ContDiff ℝ ∞ f ∧ f =ᶠ[𝓝 0] u ∘ γ w ∧
    star w ⬝ᵥ G *ᵥ w = (diskLevi f 0 : ℂ)

/-- Linear combinations of potentials in a single chart. -/
theorem IsDiskForm.mix (hu : IsDiskForm γ u G) (hv : IsDiskForm γ v W) (a b : ℝ) :
    IsDiskForm γ (fun x => a * u x + b * v x) (a • G + b • W) := by
  intro w
  obtain ⟨f, cf, ef, df⟩ := hu w
  obtain ⟨g, cg, eg, dg⟩ := hv w
  have ca : ContDiff ℝ ∞ (fun z => a * f z) := contDiff_const.mul cf
  have cb : ContDiff ℝ ∞ (fun z => b * g z) := contDiff_const.mul cg
  refine ⟨_, ca.add cb, ?_, ?_⟩
  · filter_upwards [ef, eg] with z hz hy
    simp only [Function.comp_apply] at hz hy ⊢
    rw [hz, hy]
  · rw [diskLevi_add ca cb, diskLevi_const_mul, diskLevi_const_mul,
      add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
      df, dg, ofReal_add, ofReal_mul, ofReal_mul, real_smul, real_smul]

/-- The affine background cancels at the shifted time. The third
potential is the pole in the class at the positive restart node. -/
theorem IsDiskForm.comparison {x : X} (center : ∀ w, γ w 0 = x)
    {ℓ : X → ℝ} {A B P : Matrix ι ι ℂ} {a t s c d σ : ℝ}
    (hu : IsDiskForm γ u (G - (A + t • B)))
    (hv : IsDiskForm γ v (W - (A + s • B)))
    (hp : IsDiskForm γ ℓ (P - (A + a • B)))
    (time : t = a + c * (s - a)) (scale : d = σ * (c - 1)) :
    HasLeviDisks (fun y => σ * (u y - c * v y) + d * ℓ y) x
      (σ • (G - c • W) + d • P) := by
  have h := (hu.mix hv 1 (-c)).mix hp σ d
  have e : σ • ((1 : ℝ) • (G - (A + t • B)) + -c • (W - (A + s • B))) +
      d • (P - (A + a • B)) = σ • (G - c • W) + d • P := by
    rw [time, scale]
    module
  rw [e] at h
  simp only [one_mul, neg_mul, ← sub_eq_add_neg] at h
  intro w
  obtain ⟨f, cf, eq, form⟩ := h w
  exact ⟨γ w, f, center w, cf.continuous, eq, form⟩

end Complex
