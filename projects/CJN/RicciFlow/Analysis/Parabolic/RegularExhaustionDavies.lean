/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Parabolic.RegularExhaustionWeightedHeat
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Davies estimates for smooth weights

The weighted energy estimate bounds the actual heat pairing for data separated by
a bounded smooth function. The gradient bound and separation remain explicit.
-/

noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M)
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure I M g)

private def expWeight (ψ : C^∞⟮I, M; ℝ⟯) (ℓ : ℝ) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x => Real.exp (ℓ * ψ x), Real.contDiff_exp.contMDiff.comp
    ((contMDiff_const : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun _ : M => ℓ)).mul ψ.contMDiff)⟩

omit [I.Boundaryless] in
private theorem expWeight_memLp (ψ : C^∞⟮I, M; ℝ⟯) {B : ℝ}
    (hB : ∀ x, |ψ x| ≤ B) (ℓ : ℝ) :
    MemLp (expWeight I ψ ℓ : M → ℝ) ∞ (riemannianVolumeMeasure I M g) := by
  apply memLp_top_of_bound (expWeight I ψ ℓ).contMDiff.continuous.aestronglyMeasurable
    (Real.exp (|ℓ| * B))
  apply Eventually.of_forall
  intro x
  change ‖Real.exp (ℓ * ψ x)‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  exact (le_abs_self _).trans ((abs_mul ℓ (ψ x)).le.trans
    (mul_le_mul_of_nonneg_left (hB x) (abs_nonneg ℓ)))

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem expWeight_gradient (ψ : C^∞⟮I, M; ℝ⟯) {C : ℝ}
    (hgrad : ∀ x, normGradSqFun g ψ x ≤ C) (ℓ : ℝ) (x : M) :
    normGradSqFun g (expWeight I ψ ℓ) x ≤ (ℓ ^ 2 * C) * expWeight I ψ ℓ x ^ 2 := by
  have hd : HasDerivAt (fun r : ℝ => Real.exp (ℓ * r))
      (Real.exp (ℓ * ψ x) * ℓ) (ψ x) := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id (ψ x)).const_mul ℓ).exp
  have hg : gradientFun g (expWeight I ψ ℓ) x =
      (Real.exp (ℓ * ψ x) * ℓ) • gradientFun g ψ x := by
    change gradientFun g (fun y => Real.exp (ℓ * ψ y)) x = _
    rw [gradientFun_comp g hd.differentiableAt (ψ.contMDiff.mdifferentiable (by simp) x), hd.deriv]
  change g.inner x (gradientFun g (expWeight I ψ ℓ) x)
    (gradientFun g (expWeight I ψ ℓ) x) ≤ _
  rw [hg]
  simp only [map_smul, smul_apply, smul_eq_mul]
  have hb := mul_le_mul_of_nonneg_left (hgrad x) (sq_nonneg (Real.exp (ℓ * ψ x) * ℓ))
  change (Real.exp (ℓ * ψ x) * ℓ) ^ 2 *
    g.inner x (gradientFun g ψ x) (gradientFun g ψ x) ≤ _ at hb
  change _ ≤ (ℓ ^ 2 * C) * Real.exp (ℓ * ψ x) ^ 2
  nlinarith only [hb]

/-- Exponential-weight estimate for the actual exhaustion heat operator. -/
theorem regularExhaustionHeat_davies_pairing (ψ : C^∞⟮I, M; ℝ⟯) {B C a b ℓ t : ℝ}
    (hB : ∀ x, |ψ x| ≤ B) (hgrad : ∀ x, normGradSqFun g ψ x ≤ C)
    (hℓ : 0 ≤ ℓ) (ht : 0 < t) (F G : L2)
    (hF : ∀ᵐ x ∂riemannianVolumeMeasure I M g, F x ≠ 0 → ψ x ≤ a)
    (hG : ∀ᵐ x ∂riemannianVolumeMeasure I M g, G x ≠ 0 → b ≤ ψ x) :
    |⟪regularExhaustionHeat I g t ht F, G⟫_ℝ| ≤
      Real.exp (ℓ ^ 2 * C * t + ℓ * (a - b)) * ‖F‖ * ‖G‖ := by
  let hp := expWeight_memLp I g ψ hB ℓ
  let hn := expWeight_memLp I g ψ hB (-ℓ)
  have hinv : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      expWeight I ψ ℓ x * expWeight I ψ (-ℓ) x = 1 := by
    apply Eventually.of_forall
    intro x
    change Real.exp (ℓ * ψ x) * Real.exp (-ℓ * ψ x) = 1
    rw [← Real.exp_add, show ℓ * ψ x + -ℓ * ψ x = 0 by ring, Real.exp_zero]
  have hFb : ‖hp.mulLp F‖ ≤ Real.exp (ℓ * a) * ‖F‖ := by
    apply hp.norm_mulLp_le_on_support
    filter_upwards [hF] with x hx hFx
    change |Real.exp (ℓ * ψ x)| ≤ _
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hx hFx) hℓ)
  have hGb : ‖hn.mulLp G‖ ≤ Real.exp (-ℓ * b) * ‖G‖ := by
    apply hn.norm_mulLp_le_on_support
    filter_upwards [hG] with x hx hGx
    change |Real.exp (-ℓ * ψ x)| ≤ _
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hx hGx) (neg_nonpos.mpr hℓ))
  rw [← hp.inner_mulLp_mulLp hn hinv]
  calc
    |⟪hp.mulLp (regularExhaustionHeat I g t ht F), hn.mulLp G⟫_ℝ| ≤
        ‖hp.mulLp (regularExhaustionHeat I g t ht F)‖ * ‖hn.mulLp G‖ :=
      abs_real_inner_le_norm _ _
    _ ≤ (Real.exp (ℓ ^ 2 * C * t) * ‖hp.mulLp F‖) * ‖hn.mulLp G‖ :=
      mul_le_mul_of_nonneg_right
        (regularExhaustionHeat_weighted_norm_le I g (expWeight I ψ ℓ) hp ht
          (expWeight_gradient I g ψ hgrad ℓ) F) (norm_nonneg _)
    _ ≤ (Real.exp (ℓ ^ 2 * C * t) * (Real.exp (ℓ * a) * ‖F‖)) *
        (Real.exp (-ℓ * b) * ‖G‖) := by gcongr
    _ = Real.exp (ℓ ^ 2 * C * t + ℓ * (a - b)) * ‖F‖ * ‖G‖ := by
      rw [show ℓ ^ 2 * C * t + ℓ * (a - b) =
        (ℓ ^ 2 * C * t + ℓ * a) + -ℓ * b by ring, Real.exp_add, Real.exp_add]
      ring

/-- Optimizing the exponential weight gives decay across a smooth separating function. -/
theorem regularExhaustionHeat_davies_separation (ψ : C^∞⟮I, M; ℝ⟯) {B C a b t : ℝ}
    (hB : ∀ x, |ψ x| ≤ B) (hgrad : ∀ x, normGradSqFun g ψ x ≤ C)
    (hC : 0 < C) (hab : a ≤ b) (ht : 0 < t) (F G : L2)
    (hF : ∀ᵐ x ∂riemannianVolumeMeasure I M g, F x ≠ 0 → ψ x ≤ a)
    (hG : ∀ᵐ x ∂riemannianVolumeMeasure I M g, G x ≠ 0 → b ≤ ψ x) :
    |⟪regularExhaustionHeat I g t ht F, G⟫_ℝ| ≤
      Real.exp (-((b - a) ^ 2) / (4 * C * t)) * ‖F‖ * ‖G‖ := by
  have hℓ : 0 ≤ (b - a) / (2 * C * t) := div_nonneg (sub_nonneg.mpr hab) (by positivity)
  have hb := regularExhaustionHeat_davies_pairing I g ψ hB hgrad hℓ ht F G hF hG
  have he : ((b - a) / (2 * C * t)) ^ 2 * C * t +
      ((b - a) / (2 * C * t)) * (a - b) = -((b - a) ^ 2) / (4 * C * t) := by
    field_simp [hC.ne', ht.ne']
    ring
  simpa only [he] using hb

end DifferentialGeometry.Analysis.Parabolic.Dirichlet

end
