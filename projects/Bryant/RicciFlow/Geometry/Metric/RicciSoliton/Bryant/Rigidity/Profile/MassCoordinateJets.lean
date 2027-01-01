/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Profile.InverseFlatRadius

/-! # Derivative bounds in the Euclidean mass chart

In Euclidean radius t the quantities Y(T), T′, 1/t, T/t and 1/b_B(T) satisfy a smooth
autonomous system with a finite limiting state. Here T is the inverse model flat radius.
Taking derivatives along this system yields bounds of every fixed order for the actual
coordinate coefficients used in the matched end.
-/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace BryantBlueprint.RadialModel

private abbrev MassState := (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ × ℝ

private def massField (x : MassState) : MassState :=
  let y := x.1
  let k := x.2.1
  let u := x.2.2.1
  let w := x.2.2.2.1
  let j := x.2.2.2.2
  (k • scalarField y, eulerLogSlope y * k ^ 2 - k * u, -u ^ 2, (k - w) * u,
    -sphereLogSlope y * k * j)

private def massState (B a T : ℝ → ℝ) (t : ℝ) : MassState :=
  (scalarState B (T t), eulerCoefficient B a (T t) / t, t⁻¹, T t / t, (a (T t))⁻¹)

variable {A b f : ℝ → ℝ} (P : SmoothModelProfiles A f) (h : RadialModel b f)
  (hA : ContDiff ℝ ∞ A) (h0 : A 0 = 1) (hp : ∀ t, 0 < A t)
  (hb : ∀ r > 0, b r = r * A (r ^ 2))

include h P hA h0 hp hb

private theorem massState_derivative {t : ℝ} (ht : 0 < t) :
    let U := massState P.scalar (sphereRadius b f) (inverseFlatRadius A f)
    HasDerivAt U (massField (U t)) t := by
  let T := inverseFlatRadius A f
  let B := P.scalar
  let a := sphereRadius b f
  let K := eulerCoefficient B a
  let Y := scalarState B
  have hB : ∀ r > 0, B (f r) = radialScalar f r := fun r hr => P.scalar_value r hr.le
  obtain ⟨hs, _, hT⟩ := (h.inverseFlatRadius_data P hA h0 hp hb).2.1 t ht
  change 0 < T t at hs
  change HasDerivAt T (K (T t) / t) t at hT
  have hdY := ((h.referenceScalar hB).state_derivative hs).scomp t hT
  have hdK := ((h.eulerCoefficient_derivative hB hs).comp t hT).div (hasDerivAt_id t) ht.ne'
  have hdU := (hasDerivAt_id t).inv ht.ne'
  have hdW := hT.div (hasDerivAt_id t) ht.ne'
  have ha : 0 < a (T t) := by
    simp only [a, sphereRadius, ite_eq_left hs]
    exact h.warp_pos _ (h.potential_onto.mapsTo_invFunOn hs)
  have hdJ := ((h.sphereRadius_derivative hB hs).comp t hT).inv ha.ne'
  refine hdY.prodMk ((hdK.congr_deriv ?_).prodMk ((hdU.congr_deriv ?_).prodMk
    ((hdW.congr_deriv ?_).prodMk (hdJ.congr_deriv ?_))))
  · change (eulerLogSlope (Y (T t)) * K (T t) * (K (T t) / t) * t - _) / t ^ 2 = _
    dsimp [massField, massState, Function.comp_def]
    change (_ - K (T t) * 1) / _ = eulerLogSlope (Y (T t)) * (K (T t) / t) ^ 2 -
      K (T t) / t * t⁻¹
    field_simp
  · change -(1 : ℝ) / t ^ 2 = -(t⁻¹) ^ 2
    ring
  · change (K (T t) / t * t - T t * 1) / t ^ 2 = (K (T t) / t - T t / t) * t⁻¹
    field_simp
  · change -(sphereLogSlope (Y (T t)) * a (T t) * (K (T t) / t)) / a (T t) ^ 2 =
      -sphereLogSlope (Y (T t)) * (K (T t) / t) * (a (T t))⁻¹
    field_simp [ha.ne']

private theorem massState_limit :
    Tendsto (massState P.scalar (sphereRadius b f) (inverseFlatRadius A f)) atTop
      (𝓝 ((0, 0, 1), 0, 0, 0, 0)) := by
  let T := inverseFlatRadius A f
  let ρ := flatRadius A f
  let a := sphereRadius b f
  let B := P.scalar
  let K := eulerCoefficient B a
  have hT : Tendsto T atTop atTop := h.inverseFlatRadius_atTop P hA h0 hp hb
  have he : ∀ᶠ t in atTop, ρ (T t) = t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact ((h.inverseFlatRadius_data P hA h0 hp hb).2.1 t ht).2.1
  have hB : ∀ r > 0, B (f r) = radialScalar f r := fun r hr => P.scalar_value r hr.le
  have hY := (h.referenceScalar hB).state_limit.comp hT
  have hpot : Tendsto (fun s => s / ρ s) atTop (𝓝 0) := h.potential_div_flatRadius hA h0 hp hb
  have hw : Tendsto (fun t => T t / t) atTop (𝓝 0) := by
    exact (hpot.comp hT).congr' (he.mono (fun t ht => by simp [ht]))
  have hks := (h.eulerCoefficient_div_sqrt hB).mul
    ((tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).mul hpot)
  simp only [mul_zero] at hks
  have hk : Tendsto (fun s => K s / ρ s) atTop (𝓝 0) := by
    apply hks.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    change K s / √s * ((√s)⁻¹ * (s / ρ s)) = K s / ρ s
    have hr : ρ s ≠ 0 := (h.flatRadius_pos (A := A) hs).ne'
    field_simp [(Real.sqrt_pos.mpr hs).ne', hr]
    rw [Real.sq_sqrt hs.le]
  have hka : Tendsto (fun t => K (T t) / t) atTop (𝓝 0) := by
    exact (hk.comp hT).congr' (he.mono (fun t ht => by simp [ht]))
  have ha : Tendsto a atTop atTop := by
    apply (h.sphereRadius_div_sqrt.pos_mul_atTop (by norm_num) Real.tendsto_sqrt_atTop).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr hs).ne'
  exact hY.prodMk_nhds (hka.prodMk_nhds (tendsto_inv_atTop_zero.prodMk_nhds
    (hw.prodMk_nhds (tendsto_inv_atTop_zero.comp (ha.comp hT)))))

/-- Uniform tail bounds for every fixed-order inverse chart coefficient derivative, including
the additive matching shift of the source potential. -/
theorem massCoordinate_jet_bounds (c : ℝ) (n : ℕ) :
    (∃ C > 0, ∀ᶠ t in atTop,
      |iteratedDeriv n (fun r => (inverseFlatRadius A f r - c) / r) t| ≤ C) ∧
    (∃ C > 0, ∀ᶠ t in atTop,
      |iteratedDeriv n (fun r => 1 / sphereRadius b f (inverseFlatRadius A f r)) t| ≤ C) := by
  let U := massState P.scalar (sphereRadius b f) (inverseFlatRadius A f)
  have hG : ContDiff ℝ ∞ massField := by
    unfold massField scalarField eulerLogSlope sphereLogSlope
    fun_prop
  have hd (s : ℝ) (hs : 0 < s) : HasDerivAt U (massField (U s)) s :=
    h.massState_derivative P hA h0 hp hb hs
  have hl := h.massState_limit P hA h0 hp hb
  let d := fun x : MassState => x.2.2.2.1 - c * x.2.2.1
  let j := fun x : MassState => x.2.2.2.2
  have hd' := bounded_jet_on_orbit hG hd hl (C := d) (by unfold d; fun_prop) n
  have hj' := bounded_jet_on_orbit hG hd hl (C := j) (by unfold j; fun_prop) n
  have he : d ∘ U = fun t => (inverseFlatRadius A f t - c) / t := by
    funext t
    dsimp [d, U, massState, Function.comp_def]
    ring
  rw [he] at hd'
  exact ⟨hd', by simpa [j, U, massState, one_div, Function.comp_def] using hj'⟩

/-- Both coefficient jet families in the polynomial form used for the Cartesian pullback. -/
theorem massCoordinate_polynomial_jets (c : ℝ) (n : ℕ) :
    (∃ m : ℕ, ∀ᶠ t in atTop,
      ‖iteratedDeriv n (fun r => (inverseFlatRadius A f r - c) / r) t‖ ≤ t ^ m) ∧
    (∃ m : ℕ, ∀ᶠ t in atTop,
      ‖iteratedDeriv n (fun r => 1 / sphereRadius b f (inverseFlatRadius A f r)) t‖ ≤ t ^ m) := by
  obtain ⟨⟨C, _, hC⟩, ⟨D, _, hD⟩⟩ := h.massCoordinate_jet_bounds P hA h0 hp hb c n
  constructor
  · refine ⟨1, ?_⟩
    filter_upwards [hC, eventually_ge_atTop C] with t ht hCt
    simpa [Real.norm_eq_abs] using ht.trans hCt
  · refine ⟨1, ?_⟩
    filter_upwards [hD, eventually_ge_atTop D] with t ht hDt
    simpa [Real.norm_eq_abs] using ht.trans hDt

end BryantBlueprint.RadialModel
