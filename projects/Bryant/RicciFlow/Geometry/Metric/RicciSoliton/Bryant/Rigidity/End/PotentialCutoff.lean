/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.WeightedLaplacian
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Support

/-! # Uniform cutoff estimates on outward potential sublevels

Rescaling one fixed smooth bump function constructs cutoffs equal to one on `f ≤ T`
and zero on `f = 2 T`. The potential satisfies `|df| ≤ 1` and `Δ_p f = 1`.
-/

noncomputable section
open Bundle Manifold Set Topology
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.DivergenceTheorem

namespace BryantBlueprint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Chain rule for the actual weighted Laplacian on a scalar composition. -/
theorem weightedLaplacian_scalar_comp (g : SmoothRiemannianMetric I M)
    (p f : C^∞⟮I, M; ℝ⟯) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : M) :
    weightedLaplacian g p ⟨φ ∘ f, hφ.contMDiff.comp f.contMDiff⟩ x =
      deriv φ (f x) * weightedLaplacian g p f x +
        deriv (deriv φ) (f x) * normGradSqFun g f x := by
  let F : C^∞⟮I, M; ℝ⟯ := ⟨φ ∘ f, hφ.contMDiff.comp f.contMDiff⟩
  have hf (y : M) := (f.contMDiff y).mdifferentiableAt (by simp)
  have hcomp := laplacian_comp (LeviCivita g) g (hφ.differentiable (by simp))
    ((hφ.deriv' : ContDiff ℝ ∞ (deriv φ)).differentiable (by simp) (f x)) hf
    ((gradientFun_contMDiffAt g (f.contMDiff x)).mdifferentiableAt (by simp))
  have hF : ΔG g F x = laplacian (LeviCivita g) g (fun y => φ (f y)) x :=
    (laplacian_levi_eq g F.contMDiff x).symm
  have hfg : gradFun g F x = deriv φ (f x) • gradFun g f x :=
    gradFun_comp g (hφ.differentiable (by simp) (f x)) (hf x)
  have hlf : laplacian (LeviCivita g) g f x = ΔG g f x := laplacian_levi_eq g f.contMDiff x
  change weightedLaplacian g p F x = _
  rw [weightedLaplacian_apply, weightedLaplacian_apply, hF, hcomp, hfg, map_smul, smul_eq_mul,
    hlf]
  change _ = deriv φ (f x) * (ΔG g f x - _) + deriv (deriv φ) (f x) *
    g.inner x (gradientFun g f x) (gradientFun g f x)
  ring

/-- The fixed one-dimensional bump shared by all soliton charts. -/
def potentialCutoffBump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

theorem exists_potentialCutoffBump_bounds :
    ∃ K > (0 : ℝ), ∀ y : ℝ,
      |deriv potentialCutoffBump y| ≤ K ∧ |deriv (deriv potentialCutoffBump) y| ≤ K := by
  have h₁ : ContDiff ℝ ∞ (deriv potentialCutoffBump) := potentialCutoffBump.contDiff.deriv'
  have h₂ : ContDiff ℝ ∞ (deriv (deriv potentialCutoffBump)) := h₁.deriv'
  have bound (p : ℝ → ℝ) (hp : HasCompactSupport p) (hpc : Continuous p) :
      ∃ K, ∀ y, |p y| ≤ K := by
    obtain ⟨K, hK⟩ := ((hp.isCompact_range hpc).image continuous_abs).bddAbove
    exact ⟨K, fun y => hK ⟨p y, ⟨y, rfl⟩, rfl⟩⟩
  obtain ⟨K₁, hK₁⟩ := bound _ potentialCutoffBump.hasCompactSupport.deriv h₁.continuous
  obtain ⟨K₂, hK₂⟩ := bound _ potentialCutoffBump.hasCompactSupport.deriv.deriv h₂.continuous
  exact ⟨max 1 (max K₁ K₂), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun y => ⟨(hK₁ y).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hK₂ y).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩

/-- The actual cutoff, with a formula independent of the manifold and metric. -/
def potentialCutoff (T : ℝ) (f : C^∞⟮I, M; ℝ⟯) : C^∞⟮I, M; ℝ⟯ :=
  ⟨potentialCutoffBump ∘ (T⁻¹ • f : C^∞⟮I, M; ℝ⟯),
    potentialCutoffBump.contDiff.contMDiff.comp (T⁻¹ • f).contMDiff⟩

/-- Uniform estimates for the same cutoff in every chart. Its constant depends only on
the first two derivatives of the fixed scalar bump. -/
theorem potentialCutoff_estimates (g : SmoothRiemannianMetric I M) (p f : C^∞⟮I, M; ℝ⟯)
    (hf₀ : ∀ x, 0 ≤ f x) (hE : ∀ x, normGradSqFun g f x ≤ 1)
    (hL : ∀ x, weightedLaplacian g p f x = 1) (B : ℝ) (hB : 0 < B)
    (hb : ∀ y : ℝ, |deriv potentialCutoffBump y| ≤ B ∧ |deriv (deriv potentialCutoffBump) y| ≤ B)
    (T : ℝ) (hT : 1 ≤ T) :
    let ψ := potentialCutoff T f
    (∀ x, 0 ≤ ψ x) ∧ (∀ x, f x ≤ T → ψ x = 1) ∧ (∀ x, f x = 2 * T → ψ x = 0) ∧
      ∀ x, -((4 * B + 8 * B ^ 2) / T) ≤
        weightedLaplacian g p (ψ * ψ) x - 8 * normGradSqFun g ψ x := by
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  let j := T⁻¹
  have hj : 0 < j := inv_pos.mpr hTpos
  have hj1 : j ≤ 1 := inv_le_one_of_one_le₀ hT
  let F : C^∞⟮I, M; ℝ⟯ := j • f
  let ψ : C^∞⟮I, M; ℝ⟯ :=
    ⟨potentialCutoffBump ∘ F, potentialCutoffBump.contDiff.contMDiff.comp F.contMDiff⟩
  refine ⟨fun x => potentialCutoffBump.nonneg, ?_, ?_, ?_⟩
  · intro x hx
    apply potentialCutoffBump.one_of_mem_closedBall
    change |j * f x - 0| ≤ 1
    rw [sub_zero, abs_of_nonneg (mul_nonneg hj.le (hf₀ x))]
    change T⁻¹ * f x ≤ 1
    rw [← div_eq_inv_mul, div_le_one hTpos]
    exact hx
  · intro x hx
    apply potentialCutoffBump.zero_of_le_dist
    change (2 : ℝ) ≤ |T⁻¹ * f x - 0|
    rw [hx]
    field_simp
    norm_num
  · intro x
    change -((4 * B + 8 * B ^ 2) / T) ≤
      weightedLaplacian g p (ψ * ψ) x - 8 * normGradSqFun g ψ x
    let d := deriv potentialCutoffBump (F x)
    let e := deriv (deriv potentialCutoffBump) (F x)
    have hF : normGradSqFun g F x = j ^ 2 * normGradSqFun g f x := by
      change g.inner x (gradFun g (j • (f : M → ℝ)) x) (gradFun g (j • (f : M → ℝ)) x) = _
      rw [Geometry.Operator.gradFun_const_smul g _ ((f.contMDiff x).mdifferentiableAt (by simp))]
      simp only [map_smul, smul_apply, smul_eq_mul]
      change _ = j ^ 2 * g.inner x (gradFun g f x) (gradFun g f x)
      ring
    have hψ : normGradSqFun g ψ x = d ^ 2 * normGradSqFun g F x := by
      have hg : gradFun g ψ x = d • gradFun g F x :=
        gradFun_comp g
          ((potentialCutoffBump.contDiff : ContDiff ℝ ∞ potentialCutoffBump).differentiable
            (by simp) (F x))
          ((F.contMDiff x).mdifferentiableAt (by simp))
      rw [normGradSqFun_def, hg]
      simp only [map_smul, smul_apply, smul_eq_mul]
      change _ = d ^ 2 * g.inner x (gradFun g F x) (gradFun g F x)
      ring
    have hLc : weightedLaplacian g p ψ x = d * j + e * normGradSqFun g F x := by
      change weightedLaplacian g p ⟨potentialCutoffBump ∘ F, _⟩ x = _
      rw [weightedLaplacian_scalar_comp g p F potentialCutoffBump.contDiff,
        show weightedLaplacian g p F x = j * weightedLaplacian g p f x from
          weightedLaplacian_const_smul g p f j x, hL, mul_one]
    have hEF0 := normGradSqFun_nonneg g F x
    have hEF : normGradSqFun g F x ≤ j := by
      rw [hF]
      calc
        _ ≤ j ^ 2 * 1 := mul_le_mul_of_nonneg_left (hE x) (sq_nonneg _)
        _ ≤ j := by nlinarith [mul_nonneg hj.le (sub_nonneg.mpr hj1)]
    have hd := (hb (F x)).1
    have he := (hb (F x)).2
    have hEL : normGradSqFun g ψ x ≤ B ^ 2 * j := by
      rw [hψ]
      exact mul_le_mul (sq_le_sq.mpr (by simpa only [abs_of_pos hB] using hd))
        hEF hEF0 (sq_nonneg _)
    have hLψ : -(2 * B * j) ≤ weightedLaplacian g p ψ x := by
      rw [hLc]
      have hd' := mul_le_mul_of_nonneg_right (abs_le.mp hd).1 hj.le
      have he' := mul_le_mul_of_nonneg_right (abs_le.mp he).1 hEF0
      have hb' := mul_le_mul_of_nonneg_left hEF hB.le
      linarith
    have hcut := mul_le_mul_of_nonneg_left hLψ (show 0 ≤ ψ x from potentialCutoffBump.nonneg)
    have hcut' := mul_le_mul_of_nonneg_right (show ψ x ≤ 1 from potentialCutoffBump.le_one)
      (show 0 ≤ 2 * B * j by positivity)
    rw [weightedLaplacian_mul]
    change -((4 * B + 8 * B ^ 2) / T) ≤ ψ x * _ + ψ x * _ +
      2 * normGradSqFun g ψ x - 8 * normGradSqFun g ψ x
    rw [div_eq_mul_inv]
    change -((4 * B + 8 * B ^ 2) * j) ≤ _
    nlinarith only [hcut, hcut', hEL, normGradSqFun_nonneg g ψ x]

/-- For every `T ≥ 1` there is a smooth scalar cutoff with a lower bound on exactly the
combination used by the Bochner square estimate. The constant is independent of `T`. -/
theorem exists_potential_cutoffs (g : SmoothRiemannianMetric I M) (p f : C^∞⟮I, M; ℝ⟯)
    (hf₀ : ∀ x, 0 ≤ f x) (hE : ∀ x, normGradSqFun g f x ≤ 1)
    (hL : ∀ x, weightedLaplacian g p f x = 1) :
    ∃ K > (0 : ℝ), ∀ T : ℝ, 1 ≤ T → ∃ ψ : C^∞⟮I, M; ℝ⟯,
      (∀ x, 0 ≤ ψ x) ∧ (∀ x, f x ≤ T → ψ x = 1) ∧ (∀ x, f x = 2 * T → ψ x = 0) ∧
      ∀ x, -(K / T) ≤ weightedLaplacian g p (ψ * ψ) x - 8 * normGradSqFun g ψ x := by
  obtain ⟨B, hB, hb⟩ := exists_potentialCutoffBump_bounds
  exact ⟨4 * B + 8 * B ^ 2, by positivity, fun T hT =>
    ⟨potentialCutoff T f, potentialCutoff_estimates g p f hf₀ hE hL B hB hb T hT⟩⟩

end BryantBlueprint
