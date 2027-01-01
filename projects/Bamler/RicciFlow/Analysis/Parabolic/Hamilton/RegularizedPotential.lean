/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Hamilton.InformationInequality

/-! # The exact potential after positive regularization -/
set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The potential for which `u + ε` solves the exact regularized equation. -/
def regularizedPotential (q u : M → ℝ) (ε : ℝ) : M → ℝ :=
  fun x => q x * (u x / (u x + ε))

omit [TopologicalSpace M] in
/-- Positive regularization does not increase the absolute potential bound. -/
theorem regularizedPotential_abs_le (q u : M → ℝ) {ε Q : ℝ} (hε : 0 < ε)
    (x : M) (hu : 0 ≤ u x) (hq : |q x| ≤ Q) :
    |regularizedPotential q u ε x| ≤ Q := by
  have hw : 0 < u x + ε := add_pos_of_nonneg_of_pos hu hε
  have hratio : u x / (u x + ε) ≤ 1 := (div_le_one hw).mpr (by linarith)
  unfold regularizedPotential
  rw [abs_mul, abs_of_nonneg (div_nonneg hu hw.le)]
  exact (mul_le_mul_of_nonneg_left hratio (abs_nonneg _)).trans (by simpa using hq)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The adjusted potential is spatially smooth wherever the regularization is positive. -/
theorem regularizedPotential_contMDiff {q u : M → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q) (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (hpos : ∀ x, 0 ≤ u x) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (regularizedPotential q u ε) := by
  rw [← contMDiffOn_univ]
  exact hq.contMDiffOn.mul (hu.contMDiffOn.div₀ (hu.add contMDiff_const).contMDiffOn
    (fun x _ => (add_pos_of_nonneg_of_pos (hpos x) hε).ne'))

/-- Exact gradient of the effective potential, with the regularization term retained. -/
theorem gradient_regularizedPotential
    (g : SmoothRiemannianMetric I M) {q u : M → ℝ} {ε : ℝ} (x : M)
    (hq : MDifferentiableAt I 𝓘(ℝ, ℝ) q x)
    (hu : MDifferentiableAt I 𝓘(ℝ, ℝ) u x) (hne : u x + ε ≠ 0) :
    gradientFun g (regularizedPotential q u ε) x =
      (q x * ε / (u x + ε) ^ 2) • gradientFun g u x +
        (u x / (u x + ε)) • gradientFun g q x := by
  let F := fun z : ℝ => z / (z + ε)
  have hd : HasDerivAt F (ε / (u x + ε) ^ 2) (u x) := by
    convert (hasDerivAt_id (u x)).div ((hasDerivAt_id (u x)).add_const ε) hne using 1 <;>
      simp only [F, id_eq, one_mul, mul_one, add_sub_cancel_left]
    rfl
  have hm : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => F (u y)) x :=
    hd.differentiableAt.mdifferentiableAt.comp x hu
  change gradientFun g (fun y => q y * F (u y)) x = _
  rw [gradientFun_mul g hq hm,
    gradientFun_comp g hd.differentiableAt hu, hd.deriv, smul_smul]
  congr 2
  ring

/-- The effective potential gradient has an information-density error that can
be absorbed into the Hamilton reaction coefficient, independently of amplitude. -/
theorem regularizedPotential_gradient_le
    (g : SmoothRiemannianMetric I M) {q u : M → ℝ} {ε Q G : ℝ}
    (hε : 0 < ε) (hQ : 0 ≤ Q) (x : M)
    (hq : MDifferentiableAt I 𝓘(ℝ, ℝ) q x)
    (hu : MDifferentiableAt I 𝓘(ℝ, ℝ) u x) (hpos : 0 ≤ u x)
    (hqbound : |q x| ≤ Q)
    (hqgrad : g.inner x (gradientFun g q x) (gradientFun g q x) ≤ G) :
    g.inner x (gradientFun g (regularizedPotential q u ε) x)
      (gradientFun g (regularizedPotential q u ε) x) ≤
      2 * G + 2 * Q ^ 2 *
        (g.inner x (gradientFun g u x) (gradientFun g u x) / (u x + ε) ^ 2) := by
  let w := u x + ε
  have hw : 0 < w := add_pos_of_nonneg_of_pos hpos hε
  let α := u x / w
  let β := q x * ε / w ^ 2
  have hα0 : 0 ≤ α := div_nonneg hpos hw.le
  have hα1 : α ≤ 1 := (div_le_one hw).mpr (by dsimp only [w]; linarith)
  have hαsq : α ^ 2 ≤ 1 := by nlinarith only [hα0, hα1]
  have hβ : |β| ≤ Q / w := by
    dsimp only [β]
    rw [abs_div, abs_mul, abs_of_pos hε, abs_of_nonneg (sq_nonneg w)]
    apply (div_le_iff₀ (sq_pos_of_pos hw)).mpr
    have hεw : ε ≤ w := by dsimp only [w]; linarith
    have hh := (mul_le_mul_of_nonneg_right hqbound hε.le).trans
      (mul_le_mul_of_nonneg_left hεw hQ)
    convert hh using 1
    field_simp
  have hβsq : β ^ 2 ≤ (Q / w) ^ 2 := by
    have hq0 : 0 ≤ Q / w := div_nonneg hQ hw.le
    nlinarith only [hβ, sq_abs β, abs_nonneg β, hq0]
  let v := β • gradientFun g u x
  let z := α • gradientFun g q x
  have hsum : g.inner x (v + z) (v + z) ≤ 2 * g.inner x v v + 2 * g.inner x z z := by
    have hh := metric_inner_self_nonneg g x (v - z)
    simp only [map_sub, sub_apply] at hh
    simp only [map_add, add_apply]
    rw [g.symm x z v] at hh ⊢
    linarith
  have h1 := mul_le_mul_of_nonneg_right hβsq
    (metric_inner_self_nonneg g x (gradientFun g u x))
  have h2 := (mul_le_mul_of_nonneg_right hαsq
    (metric_inner_self_nonneg g x (gradientFun g q x))).trans
      (by simpa only [one_mul] using hqgrad)
  rw [gradient_regularizedPotential g x hq hu hw.ne']
  change g.inner x (v + z) (v + z) ≤ _
  have hvv : g.inner x v v = β ^ 2 * g.inner x (gradientFun g u x) (gradientFun g u x) := by
    dsimp only [v]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  have hzz : g.inner x z z = α ^ 2 * g.inner x (gradientFun g q x) (gradientFun g q x) := by
    dsimp only [z]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  rw [hvv, hzz] at hsum
  have hid : (Q / w) ^ 2 * g.inner x (gradientFun g u x) (gradientFun g u x) =
      Q ^ 2 * (g.inner x (gradientFun g u x) (gradientFun g u x) / w ^ 2) := by
    rw [div_pow]
    ring
  rw [hid] at h1
  nlinarith only [hsum, h1, h2]

end RicciFlow.Analysis.Parabolic
