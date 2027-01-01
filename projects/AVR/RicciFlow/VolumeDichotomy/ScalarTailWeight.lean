/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.AnalyticWeightEstimates
import RicciFlow.VolumeDichotomy.CutoffScalarProfile
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

/-! # Construction and size of the scalar tail weight

Source: `VolumeDichotomy02.tex`, §3, proof of `lem:tail`.
The scalar floor, power multiplier and a fixed smooth transition construct
an actual smooth positive weight. The integrated tail estimate remains a
separate obligation.
-/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open scoped Topology ContDiff Manifold
namespace RicciFlow.VolumeDichotomy

/-- Scalar amplitude bounds from the actual power tail and positivity on a
compact scalar band. No amplitude bound is assumed. -/
theorem scalarAmplitude_bounds {h : ℝ → ℝ} (hh : Continuous h)
    (hhpos : ∀ s, 0 < h s) {p m C : ℝ} (hp : p ≤ 1) (hm : 0 < m) (hC : 0 < C)
    (htail : ∀ s ≥ 3, h s = C * s ^ (-p)) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ s ≥ m,
      c ≤ h s * s / 2 ∧ h s * s / 2 ≤ K * (1 + s ^ (1 - p)) := by
  let A := max 3 m
  let a := fun s => h s * s / 2
  have ha : Continuous a := (hh.mul continuous_id).div_const 2
  have hapos {s : ℝ} (hs : m ≤ s) : 0 < a s := by
    dsimp [a]
    exact div_pos (mul_pos (hhpos s) (hm.trans_le hs)) (by norm_num)
  have hne : (Icc m A).Nonempty := ⟨m, le_rfl, le_max_right _ _⟩
  obtain ⟨u, hu, huMin⟩ := isCompact_Icc.exists_isMinOn hne ha.continuousOn
  obtain ⟨v, hv, hvMax⟩ := isCompact_Icc.exists_isMaxOn hne ha.continuousOn
  let c := min (a u) (C / 2)
  let K := max (a v) (C / 2)
  have hc : 0 < c := lt_min (hapos hu.1) (by positivity)
  have hK : 0 < K := (hapos hv.1).trans_le (le_max_left _ _)
  refine ⟨c, K, hc, hK, ?_⟩
  intro s hs
  have hspos : 0 < s := hm.trans_le hs
  have hrpow : 0 ≤ s ^ (1 - p) := Real.rpow_nonneg hspos.le _
  by_cases hlow : s ≤ A
  · have hc' : c ≤ a s := (min_le_left _ _).trans (huMin ⟨hs, hlow⟩)
    have hK' : a s ≤ K := (hvMax ⟨hs, hlow⟩).trans (le_max_left _ _)
    refine ⟨hc', hK'.trans ?_⟩
    nlinarith [mul_nonneg hK.le hrpow]
  · have hA : A < s := lt_of_not_ge hlow
    have hs3 : 3 ≤ s := (le_max_left _ _).trans hA.le
    have has : a s = (C / 2) * s ^ (1 - p) := by
      dsimp [a]
      rw [htail s hs3]
      calc
        C * s ^ (-p) * s / 2 = C / 2 * (s ^ (-p) * s ^ (1 : ℝ)) := by
          rw [Real.rpow_one]; ring
        _ = _ := by rw [← Real.rpow_add hspos]; congr 2; ring
    have hs1 : 1 ≤ s := by linarith
    have hpow1 : 1 ≤ s ^ (1 - p) := Real.one_le_rpow hs1 (by linarith)
    constructor
    · change c ≤ a s
      rw [has]
      exact (min_le_right _ _).trans (le_mul_of_one_le_right (by positivity) hpow1)
    · change a s ≤ K * (1 + s ^ (1 - p))
      rw [has]
      have hCK : C / 2 ≤ K := le_max_right _ _
      have hmul := mul_le_mul_of_nonneg_right hCK hrpow
      nlinarith

/-- Fixed cutoff chosen from the existing smooth potential-cutoff API. -/
def scalarTailCutoff : ℝ → ℝ := Classical.choose exists_potential_cutoff_profile

private theorem scalarTailCutoff_spec :
    ∃ C : ℝ, ContDiff ℝ ∞ scalarTailCutoff ∧ 0 ≤ C ∧
      (∀ z, scalarTailCutoff z ∈ Icc 0 1) ∧
      (∀ z ≤ 1, scalarTailCutoff z = 1) ∧ (∀ z ≥ 2, scalarTailCutoff z = 0) ∧
      (∀ z, |deriv scalarTailCutoff z| ≤ C ∧ |deriv (deriv scalarTailCutoff) z| ≤ C) :=
  Classical.choose_spec exists_potential_cutoff_profile

theorem scalarTailCutoff_mem (z : ℝ) : scalarTailCutoff z ∈ Icc 0 1 := by
  obtain ⟨_, _, _, h, _, _, _⟩ := scalarTailCutoff_spec
  exact h z

theorem scalarTailCutoff_one {z : ℝ} (hz : z ≤ 1) : scalarTailCutoff z = 1 := by
  obtain ⟨_, _, _, _, h, _, _⟩ := scalarTailCutoff_spec
  exact h z hz

theorem scalarTailCutoff_zero {z : ℝ} (hz : 2 ≤ z) : scalarTailCutoff z = 0 := by
  obtain ⟨_, _, _, _, _, h, _⟩ := scalarTailCutoff_spec
  exact h z hz

theorem contDiff_scalarTailCutoff : ContDiff ℝ ∞ scalarTailCutoff := by
  obtain ⟨_, h, _⟩ := scalarTailCutoff_spec
  exact h

theorem scalarTailCutoff_derivatives_bounded : ∃ C : ℝ, 0 ≤ C ∧
    ∀ z, |deriv scalarTailCutoff z| ≤ C ∧ |deriv (deriv scalarTailCutoff) z| ≤ C := by
  obtain ⟨C, _, hC, _, _, _, h⟩ := scalarTailCutoff_spec
  exact ⟨C, hC, h⟩

/-- The manuscript's actual constant-tail gluing formula. -/
def scalarTailWeight (h : ℝ → ℝ) (S f : ℝ) : ℝ :=
  let ξ := scalarTailCutoff (S / Real.sqrt (1 + f))
  ξ * (h S * S / 2) + (1 - ξ)

theorem scalarTailWeight_eq_amplitude {h : ℝ → ℝ} {S f : ℝ}
    (hf : 0 ≤ f) (hS : S ≤ Real.sqrt (1 + f)) :
    scalarTailWeight h S f = h S * S / 2 := by
  have hsqrt : 0 < Real.sqrt (1 + f) := Real.sqrt_pos.2 (by linarith)
  have hξ := scalarTailCutoff_one ((div_le_one hsqrt).2 hS)
  simp [scalarTailWeight, hξ]

theorem scalarTailWeight_eq_one {h : ℝ → ℝ} {S f : ℝ}
    (hf : 0 ≤ f) (hS : 2 * Real.sqrt (1 + f) ≤ S) :
    scalarTailWeight h S f = 1 := by
  have hsqrt : 0 < Real.sqrt (1 + f) := Real.sqrt_pos.2 (by linarith)
  have hξ := scalarTailCutoff_zero ((le_div_iff₀ hsqrt).2 hS)
  simp [scalarTailWeight, hξ]

/-- Uniform scalar bounds survive gluing to one, with no estimate on the
potential needed for this pointwise statement. -/
theorem scalarTailWeight_bounds {h : ℝ → ℝ} {p m c K : ℝ}
    (ha : ∀ s ≥ m, c ≤ h s * s / 2 ∧ h s * s / 2 ≤ K * (1 + s ^ (1 - p)))
    {S f : ℝ} (hSpos : 0 ≤ S) (hS : m ≤ S) :
    min c 1 ≤ scalarTailWeight h S f ∧
      scalarTailWeight h S f ≤ max K 1 * (1 + S ^ (1 - p)) := by
  let ξ := scalarTailCutoff (S / Real.sqrt (1 + f))
  have hξ0 : 0 ≤ ξ := (scalarTailCutoff_mem _).1
  have hξ1 : ξ ≤ 1 := (scalarTailCutoff_mem _).2
  have ha' := ha S hS
  have hrpow : 0 ≤ S ^ (1 - p) := Real.rpow_nonneg hSpos _
  change min c 1 ≤ ξ * (h S * S / 2) + (1 - ξ) ∧
    ξ * (h S * S / 2) + (1 - ξ) ≤ max K 1 * (1 + S ^ (1 - p))
  constructor
  · have h₁ := mul_le_mul_of_nonneg_left
      ((min_le_left c 1).trans ha'.1) hξ0
    have h₂ := mul_le_mul_of_nonneg_left (min_le_right c 1) (sub_nonneg.mpr hξ1)
    nlinarith
  · have hmax : 1 ≤ max K 1 := le_max_right _ _
    have hB : 1 ≤ max K 1 * (1 + S ^ (1 - p)) := by
      nlinarith [mul_nonneg (le_trans (by norm_num) hmax) hrpow]
    have h₁ := mul_le_mul_of_nonneg_left (ha'.2.trans
      (mul_le_mul_of_nonneg_right (le_max_left K 1) (by positivity))) hξ0
    have h₂ := mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr hξ1)
    nlinarith

section SmoothConstruction
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The literal gluing formula is smooth wherever `1+f` is positive. -/
theorem scalarTailWeight_contMDiff {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    {S f : M → ℝ} (hS : ContMDiff I 𝓘(ℝ) ∞ S) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hfpos : ∀ x, 0 < 1 + f x) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x => scalarTailWeight h (S x) (f x)) := by
  have hsqrt : ContMDiff I 𝓘(ℝ) ∞ (fun x => Real.sqrt (1 + f x)) := by
    intro x
    exact (Real.contDiffAt_sqrt (hfpos x).ne').comp_contMDiffAt (f := fun y : M => 1 + f y)
      ((contMDiff_const.add hf) x)
  have hratio := hS.div₀ hsqrt (fun x => (Real.sqrt_pos.mpr (hfpos x)).ne')
  have hξ := contDiff_scalarTailCutoff.contMDiff.comp hratio
  exact (hξ.mul (((hh.contMDiff.comp hS).mul hS).div_const 2)).add
    (contMDiff_const.sub hξ)

/-- Construct a smooth positive tail weight, with both size bounds, exact
low-scalar agreement outside an explicit potential level, and constant
high-scalar tail. There is no geometric or analytic pairing premise. -/
theorem exists_smooth_scalar_tail_weight
    {S f : M → ℝ} (hS : ContMDiff I 𝓘(ℝ) ∞ S) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hf0 : ∀ x, 0 ≤ f x) {m p : ℝ} (hm : 0 < m) (hfloor : ∀ x, m ≤ S x)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ s, 0 < h s) ∧ (∀ s ≤ 2, h s = 1) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ s ≥ 3, h s = C * s ^ (-p)) ∧
      ∃ W : C^∞⟮I, M; ℝ⟯, ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
        (∀ x, W x = scalarTailWeight h (S x) (f x)) ∧
        (∀ x, c ≤ W x ∧ W x ≤ K * (1 + S x ^ (1 - p))) ∧
        (∀ x, 15 ≤ f x → S x ≤ 4 → W x = h (S x) * S x / 2) ∧
        (∀ x, 2 * Real.sqrt (1 + f x) ≤ S x → W x = 1) := by
  obtain ⟨h, hh, hhpos, hlow, htail, _, _⟩ := exists_power_scalar_multiplier hp
  obtain ⟨C, hC, htailC⟩ := htail
  obtain ⟨c, K, hc, hK, ha⟩ := scalarAmplitude_bounds hh.continuous hhpos hp1 hm hC htailC
  let W : C^∞⟮I, M; ℝ⟯ := ⟨fun x => scalarTailWeight h (S x) (f x),
    scalarTailWeight_contMDiff hh hS hf (fun x => by linarith [hf0 x])⟩
  refine ⟨h, hh, hhpos, hlow, ⟨C, hC, htailC⟩, W, min c 1, max K 1,
    lt_min hc zero_lt_one, hK.trans_le (le_max_left _ _), (fun _ => rfl), ?_, ?_, ?_⟩
  · intro x
    exact scalarTailWeight_bounds ha (hm.trans_le (hfloor x)).le (hfloor x)
  · intro x hx hs
    apply scalarTailWeight_eq_amplitude (hf0 x)
    have hroot : (4 : ℝ) ≤ Real.sqrt (1 + f x) := by
      exact Real.le_sqrt_of_sq_le (by nlinarith)
    exact hs.trans hroot
  · intro x hx
    exact scalarTailWeight_eq_one (hf0 x) hx

end SmoothConstruction
end RicciFlow.VolumeDichotomy
