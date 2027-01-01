/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity
import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Relative-error profile composition of an upper support

A nonnegative decreasing C2 profile turns an upper support into a lower support.
The relative derivative bounds on the profile give both a heat-operator bound
and a squared-gradient bound proportional to the cutoff value itself. The
argument uses only the separate derivatives furnished by a Calabi support.

The profile and upper support are explicit inputs. This theorem constructs their
composition and proves its contact, order, regularity and quantitative bounds;
it does not assert the existence of the required profile or geometric support.
-/

set_option autoImplicit false
noncomputable section
open Bundle Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped ContDiff Manifold Topology
namespace RicciFlow.Analysis.Parabolic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Compose a relative-error decreasing profile with an upper heat support. -/
theorem relative_profile_lower_support
    (g : SmoothRiemannianMetric I M) {d r : ℝ → M → ℝ} {t : ℝ} {x : M}
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφanti : Antitone φ)
    (hφ0 : ∀ s, 0 ≤ φ s) {C B : ℝ} (hC : 0 ≤ C)
    (hφgrad : ∀ s, (deriv φ s) ^ 2 ≤ C * φ s)
    (hφlap : ∀ s, -C * φ s ≤ deriv (deriv φ) s)
    (hre : r t x = d t x)
    (hru : ∀ᶠ p : ℝ × M in 𝓝 (t, x), d p.1 p.2 ≤ r p.1 p.2)
    (hrt : DifferentiableAt ℝ (fun s => r s x) t)
    (hrs : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (r t) y)
    (hrg : MDiffAt (T% fun y => gradientFun g (r t) y) x)
    (hrP : 0 ≤ deriv (fun s => r s x) t - laplacian (LeviCivita g) g (r t) x)
    (hrB : g.inner x (gradientFun g (r t) x) (gradientFun g (r t) x) ≤ B) :
    let q : ℝ → M → ℝ := fun s y => φ (r s y)
    q t x = φ (d t x) ∧
    (∀ᶠ p : ℝ × M in 𝓝 (t, x), 0 ≤ q p.1 p.2 ∧ q p.1 p.2 ≤ φ (d p.1 p.2)) ∧
    DifferentiableAt ℝ (fun s => q s x) t ∧
    (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (q t) y) ∧
    MDiffAt (T% fun y => gradientFun g (q t) y) x ∧
    (deriv (fun s => q s x) t - laplacian (LeviCivita g) g (q t) x ≤
      C * B * φ (d t x)) ∧
    g.inner x (gradientFun g (q t) x) (gradientFun g (q t) x) ≤ C * B * φ (d t x) := by
  have hφd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hφdd : Differentiable ℝ (deriv φ) := (hφ.deriv' (n := 1)).differentiable (by simp)
  have hnorm : 0 ≤ g.inner x (gradientFun g (r t) x) (gradientFun g (r t) x) := by
    by_cases hv : gradientFun g (r t) x = 0
    · rw [hv]
      simp
    · exact (g.pos x _ hv).le
  dsimp only
  refine ⟨by rw [hre], ?_, (hφd (r t x)).comp t hrt, ?_,
    grad_comp_mdiffAt g hφd (hφdd (r t x)) hrs hrg, ?_, ?_⟩
  · filter_upwards [hru] with p hp
    exact ⟨hφ0 _, hφanti hp⟩
  · filter_upwards [hrs] with y hy
    exact (hφd (r t y)).mdifferentiableAt.comp y hy
  · have ht : deriv (fun s => φ (r s x)) t = deriv φ (r t x) * deriv (fun s => r s x) t :=
      ((hφd (r t x)).hasDerivAt.comp t hrt.hasDerivAt).deriv
    rw [ht,
      laplacian_comp_at (LeviCivita g) g hφd (hφdd (r t x)) hrs hrg]
    have hfirst := mul_nonpos_of_nonpos_of_nonneg (hφanti.deriv_nonpos (x := r t x)) hrP
    have hsecond := mul_le_mul_of_nonneg_right (hφlap (r t x)) hnorm
    have hbound := mul_le_mul_of_nonneg_left hrB (mul_nonneg hC (hφ0 (r t x)))
    rw [← hre]
    nlinarith only [hfirst, hsecond, hbound]
  · rw [gradientFun_comp g (hφd (r t x)) hrs.self_of_nhds]
    simp only [map_smul, smul_apply, smul_eq_mul]
    have hfirst := mul_le_mul_of_nonneg_right (hφgrad (r t x)) hnorm
    have hbound := mul_le_mul_of_nonneg_left hrB (mul_nonneg hC (hφ0 (r t x)))
    rw [← hre]
    nlinarith only [hfirst, hbound]
end RicciFlow.Analysis.Parabolic
