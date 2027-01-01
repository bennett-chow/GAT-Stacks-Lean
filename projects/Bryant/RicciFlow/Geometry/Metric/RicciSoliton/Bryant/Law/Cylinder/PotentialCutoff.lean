/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex - assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.InteriorDerivative

/-! # A cutoff with intrinsic drift bounds on a potential band

The cutoff is a squared quadratic polynomial in the normalized potential
coordinate. On the smaller concentric band it is at least one half. The
gradient and positive - drift Laplacian bounds are uniform at every center. -/

noncomputable section
open Set Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open BryantBlueprint

namespace BryantLaw
private def profile (m r s : ℝ) := (1 - ((s - m) / r) ^ 2) ^ 2
private theorem profile_smooth (m r : ℝ) : ContDiff ℝ ∞ (profile m r) := by
  unfold profile
  fun_prop

private theorem profile_deriv (m r s : ℝ) :
    deriv (profile m r) s = (-4 / r) * ((s - m) / r) * (1 - ((s - m) / r) ^ 2) := by
  have h := (((hasDerivAt_id s).sub_const m).div_const r).pow 2
  have hh := ((hasDerivAt_const s (1 : ℝ)).sub h).pow 2
  change HasDerivAt (profile m r) _ s at hh
  rw [hh.deriv]
  dsimp
  ring

private theorem profile_deriv2 (m r s : ℝ) :
    deriv (deriv (profile m r)) s = (12 * ((s - m) / r) ^ 2 - 4) / r ^ 2 := by
  rw [show deriv (profile m r) = fun s => (-4 / r) * ((s - m) / r) * (1 - ((s - m) / r) ^ 2)
    from funext (profile_deriv m r)]
  have h := ((hasDerivAt_id s).sub_const m).div_const r
  have hh := (h.const_mul (-4 / r)).mul ((hasDerivAt_const s (1 : ℝ)).sub (h.pow 2))
  change HasDerivAt (fun y => (-4 / r) * ((y - m) / r) * (1 - ((y - m) / r) ^ 2)) _ s at hh
  rw [hh.deriv]
  dsimp
  ring

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- Polynomial cutoff on the band between heights `m - r` and `m + r`. -/
def potentialBandCutoff (f : C^∞⟮I₄, M; ℝ⟯) (m r : ℝ) : C^∞⟮I₄, M; ℝ⟯ :=
  ⟨fun x => profile m r (f x), (profile_smooth m r).contMDiff.comp f.contMDiff⟩

omit [T3Space M] [IsManifold I₄ ∞ M] in
theorem potentialBandCutoff_boundary (m : ℝ) {r : ℝ} (hr : 0 < r) (x : M)
    (hx : f x = m - r ∨ f x = m + r) : potentialBandCutoff f m r x = 0 := by
  change (1 - ((f x - m) / r) ^ 2) ^ 2 = 0
  rcases hx with h | h <;> rw [h] <;> field_simp <;> ring

omit [T3Space M] [IsManifold I₄ ∞ M] in
theorem potentialBandCutoff_range (m : ℝ) {r : ℝ} (hr : 0 < r) (x : M)
    (h₁ : m - r ≤ f x) (h₂ : f x ≤ m + r) :
    0 ≤ potentialBandCutoff f m r x ∧ potentialBandCutoff f m r x ≤ 1 := by
  let z := (f x - m) / r
  have hz : |z| ≤ 1 := abs_le.mpr ⟨(le_div_iff₀ hr).mpr (by linarith),
    (div_le_iff₀ hr).mpr (by linarith)⟩
  have hsq : z ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg z) hz 2
  change 0 ≤ (1 - z ^ 2) ^ 2 ∧ (1 - z ^ 2) ^ 2 ≤ 1
  exact ⟨sq_nonneg _, (sq_le_one_iff_abs_le_one _).mpr (abs_le.mpr
    ⟨by linarith, by linarith [sq_nonneg z]⟩)⟩

omit [T3Space M] [IsManifold I₄ ∞ M] in
theorem potentialBandCutoff_interior (m : ℝ) {r : ℝ} (hr : 0 < r) (x : M)
    (h₁ : m - r / 2 ≤ f x) (h₂ : f x ≤ m + r / 2) : 1 / 2 ≤ potentialBandCutoff f m r x := by
  let z := (f x - m) / r
  have hz : |z| ≤ 1 / 2 := abs_le.mpr ⟨(le_div_iff₀ hr).mpr (by linarith),
    (div_le_iff₀ hr).mpr (by linarith)⟩
  have hsq : z ^ 2 ≤ 1 / 4 := by
    have := pow_le_pow_left₀ (abs_nonneg z) hz 2
    rw [sq_abs] at this
    linarith
  change 1 / 2 ≤ (1 - z ^ 2) ^ 2
  nlinarith only [hsq, sq_nonneg (z ^ 2)]
/-- Gradient and drift-Laplacian bounds for the cutoff, in the actual soliton
metric. The drift estimate is of order inverse radius. -/
theorem potentialBandCutoff_derivatives (hs : PositiveSolitonChart g f) (m : ℝ) {r : ℝ}
    (hr : 0 < r) (x : M) (h₁ : m - r ≤ f x) (h₂ : f x ≤ m + r) :
    let ψ := potentialBandCutoff f m r
    g.inner x (gradFun g ψ x) (gradFun g ψ x) ≤ (16 / r ^ 2) * ψ x ∧
      -(4 / r + 4 / r ^ 2) ≤ weightedLaplacian g (-f) ψ x := by
  let z := (f x - m) / r
  let P := 1 - z ^ 2
  have hz : |z| ≤ 1 := abs_le.mpr ⟨(le_div_iff₀ hr).mpr (by linarith),
    (div_le_iff₀ hr).mpr (by linarith)⟩
  have hsq : z ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg z) hz 2
  have hP : 0 ≤ P := sub_nonneg.mpr hsq
  have hP' : P ≤ 1 := sub_le_self _ (sq_nonneg _)
  have hG := metric_inner_self_nonneg g x (gradFun g f x)
  have hS := hs.hamilton x
  have hR := hs.scalar_pos x
  have he : g.inner x (gradFun g f x) (gradFun g f x) = 1 - metricScalarAt g x := by linarith
  have hG₁ : g.inner x (gradFun g f x) (gradFun g f x) ≤ 1 := by linarith
  have hg := gradientFun_comp g ((profile_smooth m r).differentiable (by simp) (f x))
    (f.contMDiff.mdifferentiable (by simp) x)
  change gradFun g (potentialBandCutoff f m r) x = _ at hg
  rw [profile_deriv] at hg
  have hd : |z * P| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hP]
    exact (mul_le_mul_of_nonneg_right hz hP).trans (by simpa using hP')
  constructor
  · simp only [hg, map_smul, smul_apply, smul_eq_mul]
    change (-4 / r * z * P) * ((-4 / r * z * P) *
      g.inner x (gradFun g f x) (gradFun g f x)) ≤ 16 / r ^ 2 * P ^ 2
    have hl := mul_le_mul_of_nonneg_left hG₁ (sq_nonneg (-4 / r * z * P))
    have hs' := mul_le_mul_of_nonneg_right hsq (sq_nonneg P)
    field_simp at hl ⊢
    nlinarith only [hl, hs']
  · rw [show weightedLaplacian g (-f) (potentialBandCutoff f m r) x = _ from
      hs.weightedLaplacian_profile (profile_smooth m r) x, profile_deriv, profile_deriv2, ← he]
    change -(4 / r + 4 / r ^ 2) ≤ -4 / r * z * P +
      (12 * z ^ 2 - 4) / r ^ 2 * g.inner x (gradFun g f x) (gradFun g f x)
    have hfirst := (abs_le.mp hd).2
    have hmix : 0 ≤ z ^ 2 * g.inner x (gradFun g f x) (gradFun g f x) :=
      mul_nonneg (sq_nonneg _) hG
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hfirst hr.le, hmix, hG₁]

end BryantLaw
