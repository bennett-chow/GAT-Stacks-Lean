/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Decay.Annular

/-! # An interior Bernstein estimate on a compact potential band

The first-derivative bound in a rescaled annulus can be proved using the
stationary drift operator. The lower Bochner inequalities for two adjacent
derivative orders are combined with a cutoff whose gradient square is bounded
by a constant times the cutoff. The free positive parameter is chosen on the
inverse-radius scale. -/

noncomputable section
open Set Filter Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open BryantBlueprint

namespace BryantLaw

private theorem absorb_cutoff_cross {X q w m v : ℝ} (hq : 0 ≤ q) (hw : 0 ≤ w)
    (hm : 0 ≤ m) (hv : 0 ≤ v) (hX : X ^ 2 ≤ 4 * (q * w) * (m * v)) :
    -(2 * m * v) ≤ 2 * q * w + 2 * X := by
  have h₁ := Real.sq_sqrt (mul_nonneg hq hw)
  have h₂ := Real.sq_sqrt (mul_nonneg hm hv)
  have he : X ^ 2 ≤ (2 * (Real.sqrt (q * w) * Real.sqrt (m * v))) ^ 2 := by
    rw [mul_pow, mul_pow, h₁, h₂]
    linarith only [hX]
  have hp : 0 ≤ 2 * (Real.sqrt (q * w) * Real.sqrt (m * v)) := by positivity
  have hb := sq_le_sq.mp he
  rw [abs_of_nonneg hp] at hb
  nlinarith only [(abs_le.mp hb).1, h₁, h₂,
    sq_nonneg (Real.sqrt (q * w) - Real.sqrt (m * v))]

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T2Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- A localized first derivative bound on a compact band. Here `u,v,w` stand
for the squared norms at orders zero, one and two. No boundary estimate on
`v` is needed. -/
theorem bernstein_on_band_with_drift (p : C^∞⟮I₄, M; ℝ⟯) (C : NormalEndChart g f)
    {a b : ℝ} (ha : C.start < a)
    (u v ψ : C^∞⟮I₄, M; ℝ⟯) (w : M → ℝ) {K J m E F U δ : ℝ}
    (hK : 0 ≤ K) (hJ : 0 ≤ J) (hm : 0 ≤ m) (hE : 0 ≤ E) (hF : 0 ≤ F) (hδ : 0 < δ)
    (hu : ∀ x, a ≤ f x → f x ≤ b → 0 ≤ u x ∧ u x ≤ U)
    (hv : ∀ x, 0 ≤ v x) (hw : ∀ x, 0 ≤ w x)
    (hψ : ∀ x, a ≤ f x → f x ≤ b → 0 ≤ ψ x ∧ ψ x ≤ 1)
    (hbd : ∀ x, f x = a ∨ f x = b → ψ x = 0)
    (hbochner : ∀ x, a < f x → f x < b →
      2 * v x - E ≤ weightedLaplacian g p u x ∧
      2 * w x - K * v x - F ≤ weightedLaplacian g p v x)
    (hkato : ∀ x, a < f x → f x < b →
      g.inner x (gradFun g v x) (gradFun g v x) ≤ 4 * v x * w x)
    (hcut : ∀ x, a < f x → f x < b →
      g.inner x (gradFun g ψ x) (gradFun g ψ x) ≤ m * ψ x ∧
      -J ≤ weightedLaplacian g p ψ x) :
    let A := (K + J + 2 * m + δ) / 2
    ∀ x, a ≤ f x → f x ≤ b → ψ x * v x ≤ A * U + (F + A * E) / δ := by
  intro A
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let G := ψ * v + A • u
  intro x hax hxb
  obtain ⟨y, hy, hymax⟩ := (C.isCompact_band ha b).exists_isMaxOn
    (show {z : M | a ≤ f z ∧ f z ≤ b}.Nonempty from ⟨x, hax, hxb⟩)
    G.contMDiff.continuous.continuousOn
  have hxy : ψ x * v x ≤ G y := (le_add_of_nonneg_right
    (mul_nonneg hA (hu x hax hxb).1)).trans (hymax ⟨hax, hxb⟩)
  apply hxy.trans
  have huy := mul_le_mul_of_nonneg_left (hu y hy.1 hy.2).2 hA
  change ψ y * v y + A * u y ≤ A * U + (F + A * E) / δ
  by_cases hboundary : f y = a ∨ f y = b
  · rw [hbd y hboundary, zero_mul, zero_add]
    exact huy.trans (le_add_of_nonneg_right (div_nonneg (add_nonneg hF (mul_nonneg hA hE)) hδ.le))
  have hya := lt_of_le_of_ne hy.1 (fun e => hboundary (.inl e.symm))
  have hyb := lt_of_le_of_ne hy.2 (fun e => hboundary (.inr e))
  have hN : {z : M | a ≤ f z ∧ f z ≤ b} ∈ 𝓝 y := by
    filter_upwards [f.contMDiff.continuous.continuousAt.eventually_const_lt hya,
      f.contMDiff.continuous.continuousAt.eventually_lt_const hyb] with z h₁ h₂
    exact ⟨h₁.le, h₂.le⟩
  have hmax := weightedLaplacian_nonpos_of_localMax g p G (hymax.isLocalMax hN)
  dsimp only [G] at hmax
  rw [weightedLaplacian_add, weightedLaplacian_mul, weightedLaplacian_const_smul] at hmax
  have hψy := hψ y hy.1 hy.2
  have hb := hbochner y hya hyb
  have hc := hcut y hya hyb
  let X := g.inner y (gradFun g ψ y) (gradFun g v y)
  have hX : X ^ 2 ≤ 4 * (ψ y * w y) * (m * v y) := by
    apply (SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq g y _ _).trans
    convert mul_le_mul hc.1 (hkato y hya hyb) (metric_inner_self_nonneg g y _)
      (mul_nonneg hm hψy.1) using 1
    ring
  have hcross := absorb_cutoff_cross hψy.1 (hw y) hm (hv y) hX
  have hvy : v y ≤ (F + A * E) / δ := by
    apply (le_div_iff₀ hδ).mpr
    dsimp only [X] at hcross
    have hk : K * (ψ y * v y) ≤ K * v y := by
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hv y) hψy.2) hK
    have hf : ψ y * F ≤ F := mul_le_of_le_one_left hF hψy.2
    have hcoef : 2 * A = K + J + 2 * m + δ := by dsimp [A]; ring
    nlinarith only [hmax, hcross, mul_le_mul_of_nonneg_left hb.2 hψy.1,
      mul_le_mul_of_nonneg_left hc.2 (hv y), mul_le_mul_of_nonneg_left hb.1 hA,
      hk, hf, congrArg (fun c : ℝ => c * v y) hcoef]
  linarith only [huy, (mul_le_of_le_one_left (hv y) hψy.2).trans hvy]

/-- Localized Bernstein estimate for the canonical soliton drift. -/
theorem bernstein_on_band (C : NormalEndChart g f) {a b : ℝ} (ha : C.start < a)
    (u v ψ : C^∞⟮I₄, M; ℝ⟯) (w : M → ℝ) {K J m E F U δ : ℝ}
    (hK : 0 ≤ K) (hJ : 0 ≤ J) (hm : 0 ≤ m) (hE : 0 ≤ E) (hF : 0 ≤ F) (hδ : 0 < δ)
    (hu : ∀ x, a ≤ f x → f x ≤ b → 0 ≤ u x ∧ u x ≤ U)
    (hv : ∀ x, 0 ≤ v x) (hw : ∀ x, 0 ≤ w x)
    (hψ : ∀ x, a ≤ f x → f x ≤ b → 0 ≤ ψ x ∧ ψ x ≤ 1)
    (hbd : ∀ x, f x = a ∨ f x = b → ψ x = 0)
    (hbochner : ∀ x, a < f x → f x < b →
      2 * v x - E ≤ weightedLaplacian g (-f) u x ∧
      2 * w x - K * v x - F ≤ weightedLaplacian g (-f) v x)
    (hkato : ∀ x, a < f x → f x < b →
      g.inner x (gradFun g v x) (gradFun g v x) ≤ 4 * v x * w x)
    (hcut : ∀ x, a < f x → f x < b →
      g.inner x (gradFun g ψ x) (gradFun g ψ x) ≤ m * ψ x ∧
      -J ≤ weightedLaplacian g (-f) ψ x) :
    let A := (K + J + 2 * m + δ) / 2
    ∀ x, a ≤ f x → f x ≤ b → ψ x * v x ≤ A * U + (F + A * E) / δ :=
  bernstein_on_band_with_drift (-f) C ha u v ψ w hK hJ hm hE hF hδ hu hv hw hψ hbd
    hbochner hkato hcut

end BryantLaw
