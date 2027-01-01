/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Mass.ModelRadius

/-! # Euclidean mass chart of a shifted Bryant end -/

open Set Filter Manifold
open scoped Topology ContDiff Manifold
noncomputable section
namespace BryantBlueprint.BryantModel
open RadialModel
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "L∞" => comap (norm : Euc 4 → ℝ) atTop
variable (m : BryantModel) {s₀ c : ℝ} (hs : 0 < s₀) (hc : 0 < s₀ + c)
include m hs hc

omit hs in
theorem shiftInverse_gt {t : ℝ} (ht : m.massRadius (s₀ + c) < t) :
    s₀ < m.massPotential t - c := by
  have hj := m.massInverse.2.1 t ((m.massRadius_pos hc).trans ht)
  have hl : s₀ + c < m.massPotential t := by
    by_contra! he
    have hf := m.massRadius_monotone.monotoneOn hj.1.le hc.le he
    linarith [hj.2.1]
  linarith

omit hs in
theorem shiftedRadius_gt {s : ℝ} (hz : s₀ < s) :
    m.massRadius (s₀ + c) < m.massRadius (s + c) := by
  have hlt : s₀ + c < s + c := by linarith
  exact m.massRadius_monotone hc.le (hc.trans hlt).le hlt

/-- The mass-coordinate change uses the inverse flattening radius of the reference model. -/
def massChart (m : BryantModel) {s₀ c : ℝ} (hs : 0 < s₀) (hc : 0 < s₀ + c) :
    PartialDiffeomorph I₄ I₄ (Euc 4) (Euc 4) ∞ :=
  exteriorRadialDiffeomorph (fun t => m.massPotential t - c) (fun s => m.massRadius (s + c))
    (m.massRadius_pos hc).le hs.le
    ((m.massInverse.1.mono (Ioi_subset_Ioi (m.massRadius_pos hc).le)).sub contDiffOn_const)
    (m.massRadius_smooth.comp (contDiffOn_id.add contDiffOn_const)
      (fun _ hx => hc.trans (add_lt_add_left hx c)))
    (fun _ ht => m.shiftInverse_gt hc ht) (fun _ hz => m.shiftedRadius_gt hc hz)
    (fun t ht => by
      simp only [sub_add_cancel]
      exact (m.massInverse.2.1 t ((m.massRadius_pos hc).trans ht)).2.1)
    (fun s hz => by
      change m.massPotential (m.massRadius (s + c)) - c = s
      rw [m.massInverse.2.2 _ (hc.trans (add_lt_add_left hz c)), add_sub_cancel_right])

theorem norm_massChart {y : Euc 4} (hy : y ∈ (m.massChart hs hc).source) :
    ‖m.massChart hs hc y‖ = m.massPotential ‖y‖ - c := by
  change m.massRadius (s₀ + c) < ‖y‖ at hy
  change ‖radialMap (fun t => m.massPotential t - c) y‖ = _
  exact norm_radialMap ((m.massRadius_pos hc).trans hy) (hs.trans (m.shiftInverse_gt hc hy)).le

theorem massChart_tail : (m.massChart hs hc).source ∈ L∞ :=
  (tendsto_comap : Tendsto (norm : Euc 4 → ℝ) L∞ atTop).eventually
    (eventually_gt_atTop (m.massRadius (s₀ + c)))

theorem massChart_tendsto : Tendsto (fun y => ‖m.massChart hs hc y‖) L∞ atTop := by
  have h := (tendsto_atTop_add_const_right _ (-c) m.massPotential_atTop).comp
    (tendsto_comap : Tendsto (norm : Euc 4 → ℝ) L∞ atTop)
  apply h.congr'
  filter_upwards [m.massChart_tail hs hc] with y hy
  rw [m.norm_massChart hs hc hy]
  rfl

omit m hs hc in
private theorem smooth_radial_factor {a : ℝ → ℝ} (ha : ContDiffOn ℝ ∞ a (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    ContDiffOn ℝ ∞ (fun y : Euc 4 => a ‖y‖) {y | t < ‖y‖} := by
  intro y hy
  have hy' : 0 < ‖y‖ := ht.trans hy
  exact ((ha.contDiffAt (isOpen_Ioi.mem_nhds hy')).comp y
    (contDiffAt_norm ℝ (norm_pos_iff.mp hy'))).contDiffWithinAt

theorem massChart_growth : PolynomialJetGrowth (m.massChart hs hc : Euc 4 → Euc 4) := by
  let a := fun t => (m.massPotential t - c) / t
  have ha : ContDiffOn ℝ ∞ a (Ioi 0) :=
    (m.massInverse.1.sub contDiffOn_const).div contDiffOn_id (fun t ht => (show 0 < t from ht).ne')
  have hp : PolynomialJetGrowth (fun y : Euc 4 => a ‖y‖) :=
    polynomialJetGrowth_radial ha (m.mass_factor_jets c).1
  change PolynomialJetGrowth (fun y : Euc 4 => a ‖y‖ • y)
  exact PolynomialJetGrowth.smul_on (isOpen_lt continuous_const continuous_norm)
    (m.massChart_tail hs hc) (smooth_radial_factor ha (m.massRadius_pos hc))
    (show ContDiffOn ℝ ∞ (fun y : Euc 4 => y) _ from contDiffOn_id) hp
    (polynomialJetGrowth_of_temperate Function.HasTemperateGrowth.id')

omit hs hc in
/-- Positive conformal factor in the Euclidean radius variable. -/
def massMultiplier (m : BryantModel) (y : Euc 4) := ‖y‖ * (1 / m.polar.radius (m.massPotential ‖y‖))

theorem massMultiplier_jets :
    ContDiffOn ℝ ∞ m.massMultiplier (m.massChart hs hc).source ∧
      PolynomialJetGrowth m.massMultiplier := by
  let a := fun t => 1 / m.polar.radius (m.massPotential t)
  have hr : ContDiffOn ℝ ∞ (m.polar.radius ∘ m.massPotential) (Ioi 0) :=
    m.levelRadius_smooth.comp m.massInverse.1 (fun t ht => (m.massInverse.2.1 t ht).1)
  have ha : ContDiffOn ℝ ∞ a (Ioi 0) := contDiffOn_const.div hr
    (fun t ht => (m.polar.radius_pos _ (m.massInverse.2.1 t ht).1).ne')
  let U := {y : Euc 4 | m.massRadius (s₀ + c) < ‖y‖}
  have hn : ContDiffOn ℝ ∞ (norm : Euc 4 → ℝ) U :=
    fun y hy => (contDiffAt_norm ℝ
      (norm_pos_iff.mp (show 0 < ‖y‖ from (m.massRadius_pos hc).trans hy))).contDiffWithinAt
  have hrad := smooth_radial_factor ha (m.massRadius_pos hc)
  have hp : PolynomialJetGrowth (fun y : Euc 4 => a ‖y‖) :=
    polynomialJetGrowth_radial ha (m.mass_factor_jets c).2
  change ContDiffOn ℝ ∞ (fun y : Euc 4 => ‖y‖ * a ‖y‖) U ∧
    PolynomialJetGrowth (fun y : Euc 4 => ‖y‖ • a ‖y‖)
  exact ⟨hn.mul hrad, PolynomialJetGrowth.smul_on (isOpen_lt continuous_const continuous_norm)
    (m.massChart_tail hs hc) hn hrad polynomialJetGrowth_norm hp⟩

theorem massMultiplier_eq {y : Euc 4} (hy : y ∈ (m.massChart hs hc).source) :
    m.massMultiplier y = Real.exp (m.profiles.logFactor (m.massPotential ‖y‖)) := by
  change m.massRadius (s₀ + c) < ‖y‖ at hy
  have hi := m.massInverse.2.1 ‖y‖ ((m.massRadius_pos hc).trans hy)
  have he := m.massRadius_mul _ hi.1
  rw [hi.2.1] at he
  unfold massMultiplier
  field_simp [(m.polar.radius_pos _ hi.1).ne']
  linarith

theorem massChart_flat {y : Euc 4} (hy : y ∈ (m.massChart hs hc).source) (v w : Euc 4) :
    m.massMultiplier y ^ 2 * shellForm m.polar.scalar m.polar.radius c (m.massChart hs hc y)
      (fderiv ℝ (m.massChart hs hc : Euc 4 → Euc 4) y v)
      (fderiv ℝ (m.massChart hs hc : Euc 4 → Euc 4) y w) = inner ℝ v w := by
  let σ := fun t => m.massPotential t - c
  have ht : 0 < ‖y‖ := (m.massRadius_pos hc).trans hy
  have hi := m.massInverse.2.1 ‖y‖ ht
  have hr := m.polar.radius_pos _ hi.1
  have hB := (m.reference.range_pos hi.1).2
  apply shellForm_flattened m.polar.scalar m.polar.radius σ c ht
    (hs.trans (m.shiftInverse_gt hc hy)) (hi.2.2.sub_const c)
  · simpa [σ] using hB
  · simp [σ, massMultiplier, hr.ne']
  · simp only [σ, sub_add_cancel, massMultiplier, eulerCoefficient]
    field_simp
    nlinarith [Real.sq_sqrt (sub_pos.mpr hB).le]

end BryantBlueprint.BryantModel
