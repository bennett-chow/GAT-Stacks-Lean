/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Mass.ChartVolume
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Mass.ScalarBound

/-! # Integrating a scalar with sixth-power decay on a four-dimensional exterior -/

open Set Filter Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
noncomputable section
namespace BryantBlueprint
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "L∞" => comap (norm : Euc 4 → ℝ) atTop
private local instance : MeasurableSpace (Euc 4) := borel (Euc 4)
private local instance : BorelSpace (Euc 4) := ⟨rfl⟩

/-- This statement applies to the regular exterior of either a manifold or an orbifold.
Only local finiteness on the core and a volume inequality on this same chart enter. -/
theorem integrable_of_exterior_power_bound {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    {F : X → ℝ} (hF : Continuous F) (χ : Euc 4 → X) {U : Set (Euc 4)} (hU : IsOpen U)
    (hχ : ContinuousOn χ U) (hK : IsCompact (χ '' U)ᶜ) (hU₁ : ∀ y ∈ U, 1 ≤ ‖y‖)
    {A D : ℝ} (hA : 0 ≤ A) (hdec : ∀ y ∈ U, |F (χ y)| ≤ A / ‖y‖ ^ 6)
    (hvol : μ.restrict (χ '' U) ≤ ENNReal.ofReal D •
      Measure.map χ ((modelHaar (E := Euc 4)).restrict U)) : Integrable F μ := by
  have hμ : Integrable (fun y : Euc 4 => (1 + ‖y‖) ^ (-(6 : ℝ))) modelHaar :=
    integrable_one_add_norm (by norm_num)
  have hχa := hχ.aemeasurable (μ := modelHaar (E := Euc 4)) hU.measurableSet
  have hI : Integrable (F ∘ χ) ((modelHaar (E := Euc 4)).restrict U) := by
    apply (hμ.integrableOn.const_mul (64 * A)).mono'
      (hF.comp_continuousOn hχ |>.aestronglyMeasurable hU.measurableSet)
    filter_upwards [ae_restrict_mem (μ := modelHaar (E := Euc 4)) hU.measurableSet] with y hy
    change |F (χ y)| ≤ _
    apply (hdec y hy).trans
    have hr : 0 < ‖y‖ := zero_lt_one.trans_le (hU₁ y hy)
    have hn : 1 + ‖y‖ ≤ 2 * ‖y‖ := by linarith [hU₁ y hy]
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖y‖) hn 6
    rw [mul_pow] at hpow
    rw [Real.rpow_neg (by positivity)]
    norm_num only [Real.rpow_ofNat]
    rw [div_le_iff₀ (pow_pos hr 6), ← div_eq_mul_inv, div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg hA (show 0 ≤ 2 ^ 6 * ‖y‖ ^ 6 - (1 + ‖y‖) ^ 6 by linarith)]
  have hmap : Integrable F (Measure.map χ ((modelHaar (E := Euc 4)).restrict U)) :=
    (integrable_map_measure hF.aestronglyMeasurable hχa).mpr hI
  have hext : IntegrableOn F (χ '' U) μ :=
    (hmap.smul_measure ENNReal.ofReal_ne_top).mono_measure hvol
  have hcore := hF.continuousOn.integrableOn_compact (μ := μ) hK
  simpa only [union_compl_self, integrableOn_univ] using hext.union hcore

namespace BryantModel
variable (m : BryantModel) {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] {f : C^∞⟮I₄, M; ℝ⟯} {s₀ c : ℝ}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem massPotential_strictMono : StrictMonoOn m.massPotential (Ioi 0) := by
  intro t ht u hu htu
  have h₁ := m.massInverse.2.1 t ht
  have h₂ := m.massInverse.2.1 u hu
  by_contra! he
  have hh := m.massRadius_monotone.monotoneOn h₂.1.le h₁.1.le he
  linarith [h₁.2.1, h₂.2.1]

omit [IsManifold I₄ ∞ M] in
/-- For every sufficiently large radius, the part cut off from the mass chart is a proper
potential sublevel. This also rules out escape to infinity through the inner boundary. -/
theorem massChart_compact_complement (hs : 0 < s₀) (hc : 0 < s₀ + c)
    (e : PartialDiffeomorph I₄ I₄ (Euc 4) M ∞) (he : e.source = {x | s₀ < ‖x‖})
    (het : e.target = {p | s₀ < f p}) (hf : ∀ x ∈ e.source, f (e x) = ‖x‖)
    (hprop : IsProperMap (f : M → ℝ)) (hnon : ∀ p, 0 ≤ f p)
    {S : ℝ} (hS : m.massRadius (s₀ + c) < S) :
    IsCompact (((m.massChart hs hc).trans e) '' {y | S < ‖y‖})ᶜ := by
  let χ := (m.massChart hs hc).trans e
  have hsS := m.shiftInverse_gt hc hS
  have hSp := (m.massRadius_pos hc).trans hS
  have hχ (y : Euc 4) (hy : m.massRadius (s₀ + c) < ‖y‖) :
      f (χ y) = m.massPotential ‖y‖ - c := by
    change f (e (m.massChart hs hc y)) = _
    rw [hf _ (m.massChart_maps hs hc e he hy), m.norm_massChart hs hc hy]
  have hset : (χ '' {y | S < ‖y‖})ᶜ = f ⁻¹' Icc 0 (m.massPotential S - c) := by
    ext p
    change (¬∃ y : Euc 4, S < ‖y‖ ∧ χ y = p) ↔ 0 ≤ f p ∧ f p ≤ _
    constructor
    · intro hp
      refine ⟨hnon p, ?_⟩
      by_contra! hlt
      have hm : p ∈ χ.target := by
        rw [m.massComposite_target hs hc e he, het]
        exact hsS.trans hlt
      let y := χ.symm p
      have hy := χ.map_target hm
      rw [m.massComposite_source hs hc e he] at hy
      have hy₀ := (m.massRadius_pos hc).trans hy
      have hyp : χ y = p := χ.right_inv hm
      have hpv := hχ y hy
      rw [hyp] at hpv
      apply hp ⟨y, ?_, hyp⟩
      by_contra! hle
      have hmono := m.massPotential_strictMono.monotoneOn hy₀ hSp hle
      change m.massPotential ‖y‖ ≤ m.massPotential S at hmono
      linarith
    · rintro ⟨_, hp⟩ ⟨y, hy, rfl⟩
      have hle := m.massPotential_strictMono hSp (hSp.trans hy) hy
      rw [hχ y (hS.trans hy)] at hp
      linarith
  rw [show (((m.massChart hs hc).trans e) '' {y | S < ‖y‖})ᶜ = _ from hset]
  exact hprop.isCompact_preimage isCompact_Icc

end BryantModel
end BryantBlueprint
