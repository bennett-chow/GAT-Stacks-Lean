/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.HarmonicLocalization
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.ForcingLimit

/-! # Strong convergence of localized values and cutoff-gradient terms -/

noncomputable section
open Bundle Filter Set Manifold MeasureTheory
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace BryantBlueprint

/-- Pointwise errors dominated by a vanishing multiple of an `L²` function
give a strong `L²` limit representing the stated pointwise limit. -/
theorem exists_l2_limit_of_dominated_error {X Y : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup Y] (S : ℕ → Lp Y 2 μ) {v : X → Y}
    (K : Lp ℝ 2 μ) (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 0))
    (hm : AEStronglyMeasurable v μ)
    (herr : ∀ n : ℕ, ∀ᵐ x ∂μ, ‖S n x - v x‖ ≤ b n * ‖K x‖) :
    ∃ V : Lp Y 2 μ, V =ᵐ[μ] v ∧ Tendsto S atTop (𝓝 V) := by
  have hK := (Lp.memLp (S 0)).norm.add ((Lp.memLp K).norm.const_smul (b 0))
  have hv : MemLp v 2 μ := by
    apply hK.mono' hm
    filter_upwards [herr 0] with x hx
    change ‖v x‖ ≤ ‖S 0 x‖ + b 0 * ‖K x‖
    have ht := norm_sub_norm_le (v x) (S 0 x)
    rw [norm_sub_rev] at ht
    linarith
  let V := hv.toLp v
  refine ⟨V, hv.coeFn_toLp, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  apply squeeze_zero (fun _ => norm_nonneg _) _ (by simpa using hb.mul_const ‖K‖)
  intro n
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (S n) V, hv.coeFn_toLp, herr n] with x hs hvx hnx
  simpa only [hs, Pi.sub_apply, V, hvx] using hnx

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
local notation "ι" => Fin (Module.finrank ℝ (Euc 4))
local notation "μ" => riemannianVolumeMeasure I₄ M g
local notation "V₄" => EuclideanSpace ℝ ι
local notation "D₄" => EuclideanSpace ℝ (ι × ι)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable (F : MeasurableTangentFrame g) (χ : C^∞⟮I₄, M; ℝ⟯) (hχ : HasCompactSupport χ)

/-- A quantitative local bound implies convergence both of cutoff values and of
the zeroth-order Leibniz term, with the appropriate pointwise representatives. -/
theorem exists_cutoff_l2_limits (S : ℕ → Lp V₄ 2 μ) {v : M → V₄} (hm : AEStronglyMeasurable v μ)
    {k : M → ℝ} (hk : Continuous k) (hk₀ : ∀ x, 0 ≤ k x)
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (herr : ∀ n, ∀ᵐ x ∂μ, ‖S n x - v x‖ ≤ k x * b n) :
    (∃ U : Lp V₄ 2 μ, U =ᵐ[μ] (fun x => χ x • v x) ∧
      Tendsto (fun n => cutoffL2 χ hχ (S n)) atTop (𝓝 U)) ∧
    (∃ D : Lp D₄ 2 μ, D =ᵐ[μ] (fun x => euclideanOuter (F.coords x (gradFun g χ x)) (v x)) ∧
      Tendsto (fun n => cutoffGradientL2 F χ hχ (S n)) atTop (𝓝 D)) := by
  let _ : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let m := fun x => Real.sqrt (g.inner x (gradFun g χ x) (gradFun g χ x))
  have hmc : Continuous m := (vectorPairing g (gradG g χ) (gradG g χ)).contMDiff.continuous.sqrt
  have hmk : HasCompactSupport m := by
    apply HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_grad_g g χ hχ)
    intro x hx
    by_contra hn
    have hz : gradG g χ x = 0 := image_eq_zero_of_notMem_tsupport hn
    apply hx
    change Real.sqrt (g.inner x (gradG g χ x) (gradG g χ x)) = 0
    rw [hz, (g.inner x (0 : TangentSpace I₄ x)).map_zero, Real.sqrt_zero]
  have hnorm (x : M) : ‖F.coords x (gradFun g χ x)‖ = m x := by
    change _ = Real.sqrt (g.inner x _ _)
    rw [← F.coords_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have K₁ : MemLp (fun x => |χ x| * k x) 2 μ :=
    (χ.contMDiff.continuous.abs.mul hk).memLp_of_hasCompactSupport (hχ.abs.mul_right)
  have K₂ : MemLp (fun x => m x * k x) 2 μ :=
    (hmc.mul hk).memLp_of_hasCompactSupport hmk.mul_right
  constructor
  · apply exists_l2_limit_of_dominated_error _ (K₁.toLp _) b hb
      (χ.contMDiff.continuous.aestronglyMeasurable.smul hm)
    intro n
    filter_upwards [cutoffL2_apply χ hχ (S n), herr n, K₁.coeFn_toLp] with x hx hnx hkx
    change ‖cutoffL2 χ hχ (S n) x - χ x • v x‖ ≤ _
    rw [hx, ← smul_sub, norm_smul, hkx, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (abs_nonneg _) (hk₀ x))]
    nlinarith only [mul_le_mul_of_nonneg_left hnx (abs_nonneg (χ x))]
  · let d := fun x => F.coords x (gradFun g χ x)
    have hd : AEStronglyMeasurable d μ := (F.measurable_coords (gradG g χ)).aestronglyMeasurable
    apply exists_l2_limit_of_dominated_error _ (K₂.toLp _) b hb
      (euclideanOuter.continuous₂.comp_aestronglyMeasurable (hd.prodMk hm))
    intro n
    filter_upwards [cutoffGradientL2_apply F χ hχ (S n), herr n, K₂.coeFn_toLp] with x hx hnx hkx
    change ‖cutoffGradientL2 F χ hχ (S n) x - euclideanOuter (d x) (v x)‖ ≤ _
    rw [hx, ← map_sub, hkx, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hk₀ x))]
    have hn : ‖euclideanOuter (d x) (S n x - v x)‖ = m x * ‖S n x - v x‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
      rw [euclideanOuter_norm_sq, hnorm, mul_pow]
    rw [hn]
    exact (mul_le_mul_of_nonneg_left hnx (show 0 ≤ m x from Real.sqrt_nonneg _)).trans_eq (by ring)

end BryantBlueprint
