/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.SourceScalar
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.MetricFields

/-! # Uniform leading roundness and inverse ellipticity of the Cartesian chart

Law, *On steady and expanding Ricci solitons with asymptotic symmetries*, v4,
equations (2.9)--(2.10) and Lemma 2.8, give the fixed normal-flow identification
and uniform convergence of its rescaled angular metric in every angular derivative
order. Here its order-zero statement alone bounds the inverse Cartesian metric.
-/

noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
namespace BryantBlueprint.NormalEndChart

local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "∞₄" => comap (norm : Euc 4 → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- The uniform zero-order angular metric convergence in the normal-flow identification. -/
def UniformRoundLimit : Prop :=
  ∀ ε > 0, ∀ᶠ s in atTop, ∀ θ : Euc 4, ‖θ‖ = 1 → ∀ v w : Euc 4,
    |C.angularForm s θ v w / (4 * s) - ⟪angularPart θ v, angularPart θ w⟫_ℝ| ≤
      ε * ‖angularPart θ v‖ * ‖angularPart θ w‖

/-- Convergence in angular operator norm implies convergence on each fixed pair of vectors. -/
theorem UniformRoundLimit.pointwise (hr : C.UniformRoundLimit) : C.RoundLimit := by
  intro θ hθ v w
  rw [Metric.tendsto_nhds]
  intro ε hε
  let a := ‖angularPart θ v‖ * ‖angularPart θ w‖
  have ha : 0 ≤ a := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  let d := ε / (a + 1)
  have hd : 0 < d := div_pos hε (by linarith)
  filter_upwards [hr d hd] with s hs
  rw [Real.dist_eq]
  apply (hs θ hθ v w).trans_lt
  rw [mul_assoc]
  change d * a < ε
  calc
    _ < d * (a + 1) := mul_lt_mul_of_pos_left (by linarith) hd
    _ = ε := div_mul_cancel₀ _ (by linarith)

/-- Orthogonal radial and angular decomposition, before any asymptotic approximation. -/
theorem gram_split_self {x : Euc 4} (hx : x ∈ C.chart.source) (v : Euc 4) :
    let θ := radialDirection x
    C.gram x v v = C.gram x (angularPart θ v) (angularPart θ v) +
      C.radialGram x * ⟪θ, v⟫_ℝ ^ 2 := by
  let θ := radialDirection x
  have hθ := norm_radialDirection (C.start_pos.trans ((C.source_iff x).mp hx))
  have hr (z : Euc 4) : C.gram x θ z = C.radialGram x * ⟪θ, z⟫_ℝ := by
    rw [C.radialGram_eq hx]
    exact C.radial_inner hx z
  have hp := inner_angularPart θ v hθ
  have h : C.gram x (angularPart θ v) (angularPart θ v) =
      C.gram x v v - C.radialGram x * ⟪θ, v⟫_ℝ ^ 2 := by
    change C.gram x (v - ⟪θ, v⟫_ℝ • θ) (angularPart θ v) = _
    rw [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul, hr, hp, mul_zero, mul_zero, sub_zero]
    change C.gram x v (v - ⟪θ, v⟫_ℝ • θ) = _
    rw [map_sub, map_smul, smul_eq_mul, show C.gram x v θ = C.gram x θ v from g.symm _ _ _, hr]
    ring
  change _ = C.gram x (angularPart θ v) (angularPart θ v) + _
  rw [h]
  ring

/-- With the Euclidean radius equal to the potential, the inverse Gram form is bounded by
the potential on a sufficiently remote exterior. -/
theorem UniformRoundLimit.inverse_ellipticity (hr : C.UniformRoundLimit)
    (hR : Tendsto (fun x => metricScalarAt g (C.chart x)) ∞₄ (𝓝 0)) :
    ∀ᶠ x in ∞₄, ∀ v : Euc 4, ‖v‖ ^ 2 ≤ ‖x‖ * C.gram x v v := by
  have hA := (tendsto_const_nhds (x := (1 : ℝ))).sub hR
  rw [sub_zero] at hA
  have hAi := hA.inv₀ one_ne_zero
  rw [inv_one] at hAi
  have hN : Tendsto (norm : Euc 4 → ℝ) ∞₄ atTop := tendsto_comap
  filter_upwards [hN.eventually (eventually_gt_atTop C.start),
    hN.eventually (eventually_ge_atTop (2 : ℝ)), hN.eventually (hr (1/2) (by norm_num)),
    hAi.eventually (lt_mem_nhds (show (1/2 : ℝ) < 1 by norm_num))] with x hx hx₂ hround hspeed
  have hxs := (C.source_iff x).mpr hx
  let θ := radialDirection x
  have hθ := norm_radialDirection (C.start_pos.trans hx)
  have hsp : 1/2 ≤ C.radialGram x := by rw [C.radialGram_eq hxs]; exact hspeed.le
  intro v
  let P := angularPart θ v
  let t := ⟪θ, v⟫_ℝ
  let s := ‖x‖
  have hs : 2 ≤ s := hx₂
  have hT : C.angularForm s θ v v = s ^ 2 * C.gram x P P := by
    change _ * chartForm g C.chart (‖x‖ • radialDirection x) P P = _
    rw [norm_smul_radialDirection (C.start_pos.trans hx)]
    rfl
  have hproj : ‖P‖ ^ 2 = ‖v‖ ^ 2 - t ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq, sq] using inner_angularParts hθ v v
  have hb := (abs_le.mp (hround θ hθ v v)).1
  rw [hT, real_inner_self_eq_norm_sq] at hb
  change -(1 / 2 * ‖P‖ * ‖P‖) ≤ s ^ 2 * C.gram x P P / (4 * s) - ‖P‖ ^ 2 at hb
  have hb' : ‖P‖ ^ 2 / 2 ≤ s ^ 2 * C.gram x P P / (4 * s) := by linarith [hb]
  have htan := (le_div_iff₀ (by linarith : 0 < 4 * s)).mp hb'
  have hrad : 1 ≤ s * C.radialGram x := by
    nlinarith only [mul_le_mul hs hsp (by norm_num : (0 : ℝ) ≤ 1/2) (by linarith : 0 ≤ s)]
  have hP : ‖P‖ ^ 2 ≤ s * C.gram x P P := by
    apply (mul_le_mul_iff_right₀ (show 0 < s by linarith)).mp
    nlinarith only [htan, mul_nonneg (sq_nonneg ‖P‖) (show 0 ≤ s by linarith)]
  rw [C.gram_split_self hxs v]
  change ‖v‖ ^ 2 ≤ s * (C.gram x P P + C.radialGram x * t ^ 2)
  nlinarith only [hP, hproj, mul_le_mul_of_nonneg_right hrad (sq_nonneg t)]

/-- The uniform leading scalar asymptotic implies uniform decay of the unscaled scalar. -/
theorem scalar_zero_of_leading
    (hlead : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x)) ∞₄ (𝓝 (3 / 2 : ℝ))) :
    Tendsto (fun x => metricScalarAt g (C.chart x)) ∞₄ (𝓝 0) := by
  have hN : Tendsto (norm : Euc 4 → ℝ) ∞₄ atTop := tendsto_comap
  have h := hlead.mul (tendsto_inv_atTop_zero.comp hN)
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [hN.eventually (eventually_gt_atTop 0)] with x hx
  change ‖x‖ * _ * ‖x‖⁻¹ = _
  field_simp [hx.ne']

end BryantBlueprint.NormalEndChart
