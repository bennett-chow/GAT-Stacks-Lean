/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.CoordNormalGaussODE
import RicciFlow.Analysis.Manifold.CoordDistSqFamilyExp

/-! # The rescaled geodesic flow of a family of coordinate metrics

For a local flow `α` of the geodesic field `CoordFamilyExp.field G` near `z₀ = (s₀, x₀, 0)` on
`B(z₀, r) × (-ε, ε)` and `0 < τ`, `2 τ ≤ ε`, the rescaled flow
`pos (s, p, w) t = (α (s, p, w / τ) (τ t)).2.1`, with velocity `vel`, is the geodesic of
`G (s, ·)` with `pos (s, p, w) 0 = p`, `vel (s, p, w) 0 = w`, for `t ∈ (-2, 2)`. This file
records, with proofs extending those inside `coordFamilyExp`:
* the Euler–Lagrange equation and smoothness in `(s, p, w, t)`;
* the scaling `pos (s, p, c w) t = pos (s, p, w) (c t)` for `|c| ≤ 1`;
* uniqueness: every geodesic `γ` on `[0, 1]` in the slice with `γ 0 = p`, `γ' 0 = w` has
  `γ 1 = pos (s, p, w) 1`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace RicciFlow.Analysis.Manifold

namespace CoordNormalGauss

open CoordFamilyExp

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- `α` is a local flow of the geodesic field of `G` on `B(z₀, r) × (-ε, ε)`. -/
def IsGeodFlow (Ω : Set (P × E)) (G : P × E → E →L[ℝ] E →L[ℝ] ℝ) (z₀ : P × E × E) (r ε : ℝ)
    (α : P × E × E → ℝ → P × E × E) : Prop :=
  ∀ x ∈ Metric.ball z₀ r, α x 0 = x ∧ ∀ t ∈ Ioo (-ε) ε,
    α x t ∈ {z : P × E × E | (z.1, z.2.1) ∈ Ω} ∧ HasDerivAt (α x) (field G (α x t)) t

/-- The rescaling of initial velocities `(s, p, w) ↦ (s, p, w / τ)`. -/
def ιτ (τ : ℝ) (z : P × E × E) : P × E × E := (z.1, z.2.1, τ⁻¹ • z.2.2)

/-- The rescaled flow `(s, p, w, t) ↦ α (s, p, w / τ) (τ t)`. -/
def flowY (α : P × E × E → ℝ → P × E × E) (τ : ℝ) (z : P × E × E) (t : ℝ) : P × E × E :=
  α (ιτ τ z) (τ * t)

/-- The position of the rescaled geodesic. -/
def pos (α : P × E × E → ℝ → P × E × E) (τ : ℝ) (z : P × E × E) (t : ℝ) : E :=
  (flowY α τ z t).2.1

/-- The velocity of the rescaled geodesic. -/
def vel (α : P × E × E → ℝ → P × E × E) (τ : ℝ) (z : P × E × E) (t : ℝ) : E :=
  τ • (flowY α τ z t).2.2

theorem mem_Ioo_of_two {ε τ t : ℝ} (hτ : 0 < τ) (hτε : 2 * τ ≤ ε) (ht : t ∈ Ioo (-2 : ℝ) 2) :
    τ * t ∈ Ioo (-ε) ε := by
  constructor <;> nlinarith [ht.1, ht.2]

omit [NormedSpace ℝ P] in
theorem ιτ_smul_mem {s₀ : P} {x₀ : E} {r τ : ℝ} {z : P × E × E}
    (hz : ιτ τ z ∈ Metric.ball ((s₀, x₀, 0) : P × E × E) r) {c : ℝ} (hc : |c| ≤ 1) :
    ιτ τ (z.1, z.2.1, c • z.2.2) ∈ Metric.ball ((s₀, x₀, 0) : P × E × E) r := by
  rw [Metric.mem_ball] at hz ⊢
  simp only [ιτ, Prod.dist_eq, dist_zero_right] at hz ⊢
  refine lt_of_le_of_lt (max_le_max le_rfl (max_le_max le_rfl ?_)) hz
  rw [smul_comm, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) hc

/-- The `s`-component is constant along the flow. -/
theorem flow_fst {Ω : Set (P × E)} {G : P × E → E →L[ℝ] E →L[ℝ] ℝ} {z₀ : P × E × E}
    {r ε : ℝ} {α : P × E × E → ℝ → P × E × E} (hα : IsGeodFlow Ω G z₀ r ε α) (hε : 0 < ε)
    {u : P × E × E} (hu : u ∈ Metric.ball z₀ r) {t : ℝ} (ht : t ∈ Ioo (-ε) ε) :
    (α u t).1 = u.1 := by
  have hd : ∀ t' ∈ Ioo (-ε) ε, HasDerivAt (fun t => (α u t).1) 0 t' := by
    intro t' ht'
    have := (ContinuousLinearMap.fst ℝ P (E × E)).hasFDerivAt.comp_hasDerivAt t'
      ((hα u hu).2 t' ht').2
    simpa [field, Function.comp_def] using this
  have h := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t' ht' => (hd t' ht').differentiableAt.differentiableWithinAt)
    (fun t' ht' => (hd t' ht').deriv) ht ⟨by linarith, hε⟩
  rw [h, (hα u hu).1]

/-- `scaleV τ (flowY ...)` solves the geodesic field equation. -/
theorem hasDerivAt_scaleV_flowY {Ω : Set (P × E)} {G : P × E → E →L[ℝ] E →L[ℝ] ℝ}
    {z₀ : P × E × E} {r ε : ℝ} {α : P × E × E → ℝ → P × E × E} (hα : IsGeodFlow Ω G z₀ r ε α)
    {τ : ℝ} (hτ : 0 < τ) (hτε : 2 * τ ≤ ε) {z : P × E × E} (hz : ιτ τ z ∈ Metric.ball z₀ r)
    {t : ℝ} (ht : t ∈ Ioo (-2 : ℝ) 2) :
    HasDerivAt (fun t => scaleV τ (flowY α τ z t)) (field G (scaleV τ (flowY α τ z t))) t ∧
      scaleV τ (flowY α τ z t) ∈ {z : P × E × E | (z.1, z.2.1) ∈ Ω} := by
  have hT := mem_Ioo_of_two hτ hτε ht
  have hd : HasDerivAt (fun t => α (ιτ τ z) (τ * t)) (τ • field G (α (ιτ τ z) (τ * t))) t := by
    have := ((hα _ hz).2 _ hT).2.scomp t ((hasDerivAt_id t).const_mul τ)
    simpa [Function.comp_def] using this
  refine ⟨?_, ((hα _ hz).2 _ hT).1⟩
  have := (scaleV τ).hasFDerivAt.comp_hasDerivAt t hd
  rw [← scaleV_field]
  exact this

theorem scaleV_flowY_eq {Ω : Set (P × E)} {G : P × E → E →L[ℝ] E →L[ℝ] ℝ}
    {z₀ : P × E × E} {r ε : ℝ} {α : P × E × E → ℝ → P × E × E} (hα : IsGeodFlow Ω G z₀ r ε α)
    (hε : 0 < ε) {τ : ℝ} (hτ : 0 < τ) (hτε : 2 * τ ≤ ε) {z : P × E × E}
    (hz : ιτ τ z ∈ Metric.ball z₀ r) {t : ℝ} (ht : t ∈ Ioo (-2 : ℝ) 2) :
    scaleV τ (flowY α τ z t) = (z.1, pos α τ z t, vel α τ z t) := by
  have h1 := flow_fst hα hε hz (mem_Ioo_of_two hτ hτε ht)
  simp only [scaleV_apply, pos, vel, flowY]
  rw [h1]
  rfl

/-- The Euler–Lagrange equation and the derivatives of the rescaled flow. -/
theorem pos_vel_ode {Ω : Set (P × E)} (hΩ : IsOpen Ω) {G : P × E → E →L[ℝ] E →L[ℝ] ℝ}
    (hG : IsCoordMetricOn Ω G) [FiniteDimensional ℝ E]
    {z₀ : P × E × E} {r ε : ℝ} {α : P × E × E → ℝ → P × E × E} (hα : IsGeodFlow Ω G z₀ r ε α)
    (hε : 0 < ε) {τ : ℝ} (hτ : 0 < τ) (hτε : 2 * τ ≤ ε) {z : P × E × E}
    (hz : ιτ τ z ∈ Metric.ball z₀ r) {t : ℝ} (ht : t ∈ Ioo (-2 : ℝ) 2) :
    (z.1, pos α τ z t) ∈ Ω ∧ HasDerivAt (pos α τ z) (vel α τ z t) t ∧
      ∃ a : E, HasDerivAt (vel α τ z) a t ∧ ∀ y : E,
        fderiv ℝ (fun x => G (z.1, x)) (pos α τ z t) (vel α τ z t) (vel α τ z t) y +
          G (z.1, pos α τ z t) a y =
        (1 / 2 : ℝ) * fderiv ℝ (fun x => G (z.1, x)) (pos α τ z t) y (vel α τ z t)
          (vel α τ z t) := by
  obtain ⟨hd, hmem⟩ := hasDerivAt_scaleV_flowY hα hτ hτε hz ht
  have he := scaleV_flowY_eq hα hε hτ hτε hz ht
  rw [he] at hmem
  have hmem' : (z.1, pos α τ z t) ∈ Ω := hmem
  refine ⟨hmem', ?_, accel G (z.1, pos α τ z t, vel α τ z t), ?_, fun y => ?_⟩
  · have := ((ContinuousLinearMap.fst ℝ E E).comp
      (ContinuousLinearMap.snd ℝ P (E × E))).hasFDerivAt.comp_hasDerivAt t hd
    rw [he] at this
    simp only [field, Function.comp_def, scaleV_apply, ContinuousLinearMap.coe_comp,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at this
    exact this
  · have := ((ContinuousLinearMap.snd ℝ E E).comp
      (ContinuousLinearMap.snd ℝ P (E × E))).hasFDerivAt.comp_hasDerivAt t hd
    rw [he] at this
    simp only [field, Function.comp_def, scaleV_apply, ContinuousLinearMap.coe_comp,
      ContinuousLinearMap.coe_snd'] at this
    exact this
  · rw [fderiv_slice hΩ hG.1 hmem']
    exact accel_spec hG (z := (z.1, pos α τ z t, vel α τ z t)) hmem' y

theorem pos_vel_zero {Ω : Set (P × E)} {G : P × E → E →L[ℝ] E →L[ℝ] ℝ}
    {z₀ : P × E × E} {r ε : ℝ} {α : P × E × E → ℝ → P × E × E} (hα : IsGeodFlow Ω G z₀ r ε α)
    {τ : ℝ} (hτ : 0 < τ) {z : P × E × E} (hz : ιτ τ z ∈ Metric.ball z₀ r) :
    pos α τ z 0 = z.2.1 ∧ vel α τ z 0 = z.2.2 := by
  simp only [pos, vel, flowY, mul_zero, (hα _ hz).1]
  simp [ιτ, smul_smul, hτ.ne']

/-- **Scaling.** `pos (s, p, c w) t = pos (s, p, w) (c t)` for `|c| ≤ 1`. -/
theorem pos_scale {Ω : Set (P × E)} (hΩ : IsOpen Ω) {G : P × E → E →L[ℝ] E →L[ℝ] ℝ}
    (hG : IsCoordMetricOn Ω G) [FiniteDimensional ℝ E] {s₀ : P} {x₀ : E}
    {r ε : ℝ} {α : P × E × E → ℝ → P × E × E}
    (hα : IsGeodFlow Ω G ((s₀, x₀, 0) : P × E × E) r ε α)
    (hε : 0 < ε) {τ : ℝ} (hτ : 0 < τ) (hτε : 2 * τ ≤ ε) {z : P × E × E}
    (hz : ιτ τ z ∈ Metric.ball ((s₀, x₀, 0) : P × E × E) r) {c : ℝ} (hc : |c| ≤ 1) {t : ℝ}
    (ht : t ∈ Ioo (-2 : ℝ) 2) :
    pos α τ (z.1, z.2.1, c • z.2.2) t = pos α τ z (c * t) := by
  have hsu : scaleV c (ιτ τ z) = ιτ τ (z.1, z.2.1, c • z.2.2) := by
    simp only [scaleV_apply, ιτ, smul_comm c τ⁻¹ z.2.2]
  have h := flow_scale hΩ hG hα hε hz hc (by rw [hsu]; exact ιτ_smul_mem hz hc)
    (mem_Ioo_of_two hτ hτε ht)
  rw [hsu] at h
  simp only [pos, flowY, h, scaleV_apply]
  congr 3
  ring

/-- **Joint smoothness** of the rescaled flow in `(z, t)`. -/
theorem flowY_contDiffOn {z₀ : P × E × E} {r ε : ℝ} {α : P × E × E → ℝ → P × E × E}
    (hαs : ContDiffOn ℝ ∞ (fun z : (P × E × E) × ℝ => α z.1 z.2)
      (Metric.ball z₀ r ×ˢ Ioo (-ε) ε)) {τ : ℝ} (hτ : 0 < τ) (hτε : 2 * τ ≤ ε) :
    ContDiffOn ℝ ∞ (fun x : (P × E × E) × ℝ => flowY α τ x.1 x.2)
      ({z | ιτ τ z ∈ Metric.ball z₀ r} ×ˢ Ioo (-2) 2) := by
  have hι : ContDiff ℝ ∞ fun x : (P × E × E) × ℝ => (ιτ τ x.1, τ * x.2) := by
    simp only [ιτ]; fun_prop
  exact hαs.comp hι.contDiffOn fun x hx => ⟨hx.1, mem_Ioo_of_two hτ hτε hx.2⟩

/-- **Uniqueness.** Every geodesic `γ` of `G (s, ·)` on `[0, 1]` in the slice with `γ 0 = p`,
`γ' 0 = w` ends at `pos (s, p, w) 1`. -/
theorem geodesic_eq_pos {Ω : Set (P × E)} (hΩ : IsOpen Ω) {G : P × E → E →L[ℝ] E →L[ℝ] ℝ}
    (hG : IsCoordMetricOn Ω G) [FiniteDimensional ℝ E]
    {z₀ : P × E × E} {r ε : ℝ} {α : P × E × E → ℝ → P × E × E} (hα : IsGeodFlow Ω G z₀ r ε α)
    (hε : 0 < ε) {τ : ℝ} (hτ : 0 < τ) (hτε : 2 * τ ≤ ε) {z : P × E × E}
    (hz : ιτ τ z ∈ Metric.ball z₀ r) {γ γ' : ℝ → E}
    (hγ : IsCoordGeodesic {x | (z.1, x) ∈ Ω} (fun x => G (z.1, x)) γ γ')
    (h0 : γ 0 = z.2.1) (h0' : γ' 0 = z.2.2) : γ 1 = pos α τ z 1 := by
  set U := {y : P × E × E | (y.1, y.2.1) ∈ Ω} with hU_def
  have hU : IsOpen U := hΩ.preimage (by fun_prop)
  have hI : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Ioo (-2 : ℝ) 2 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hβ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => scaleV τ (flowY α τ z t))
      (field G (scaleV τ (flowY α τ z t))) (Icc 0 1) t ∧ scaleV τ (flowY α τ z t) ∈ U :=
    fun t ht => by
      obtain ⟨hd, hm⟩ := hasDerivAt_scaleV_flowY hα hτ hτε hz (hI t ht)
      exact ⟨hd.hasDerivWithinAt, hm⟩
  have hγ' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => ((z.1, γ t, γ' t) : P × E × E))
      (field G (z.1, γ t, γ' t)) (Icc 0 1) t ∧ ((z.1, γ t, γ' t) : P × E × E) ∈ U := by
    intro t ht
    obtain ⟨hmem, hd, a, ha, hEL⟩ := hγ t ht
    refine ⟨?_, hmem⟩
    have hacc : a = accel G (z.1, γ t, γ' t) := by
      have hspec := accel_spec hG (z := (z.1, γ t, γ' t)) hmem
      rw [fderiv_slice hΩ hG.1 hmem] at hEL
      have hz0 : ∀ y, G (z.1, γ t) (a - accel G (z.1, γ t, γ' t)) y = 0 := by
        intro y
        have h1 := hEL y
        have h2 := hspec y
        simp only [map_sub, sub_apply]
        linarith
      by_contra hne
      have := hG.2.2 _ hmem _ (sub_ne_zero.2 hne)
      rw [hz0] at this
      exact lt_irrefl _ this
    rw [hacc] at ha
    exact (hasDerivWithinAt_const t _ z.1).prodMk (hd.prodMk ha)
  have heq := eqOn_Icc_of_contDiffOn hU ((field_contDiffOn hΩ hG).of_le (by simp)) hγ' hβ (by
    rw [scaleV_flowY_eq hα hε hτ hτε hz (hI 0 ⟨le_rfl, zero_le_one⟩),
      (pos_vel_zero hα hτ hz).1, (pos_vel_zero hα hτ hz).2, h0, h0'])
    (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
  have := congrArg (fun y : P × E × E => y.2.1) heq
  simpa [scaleV_flowY_eq hα hε hτ hτε hz (hI 1 ⟨zero_le_one, le_rfl⟩)] using this

end CoordNormalGauss

end RicciFlow.Analysis.Manifold
