/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Profile.ClassicalWitness

/-! # Hamilton normalization of the classical Bryant construction

In the convention of Chow et al., Part I, Chapter 1, equations (1.45)–(1.46),
the potential `F` satisfies `Ric + Hess F = 0`. If the original positive Hamilton
constant is `H`, use `a = 1 / sqrt H`. The new unit-distance profiles are
`b(a r) / a` and `F(0) - F(a r)`. The squared-norm constant becomes one.
-/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace BryantBlueprint

/-- The distance data with the sign of the published soliton equation and an arbitrary
positive curvature scale. Its potential may have any value at its tip. -/
structure ClassicalBryantProfiles (b F : ℝ → ℝ) (H : ℝ) : Prop where
  smooth_warp : ContDiff ℝ ∞ b
  smooth_potential : ContDiff ℝ ∞ F
  odd_warp : Function.Odd b
  even_potential : Function.Even F
  tip_regular : SmoothSquareGerms b F
  warp_slope_tip : deriv b 0 = 1
  warp_pos : ∀ r > 0, 0 < b r
  warp_slope_pos : ∀ r > 0, 0 < deriv b r
  warp_concave : ∀ r > 0, deriv (deriv b) r < 0
  radial : ∀ r > 0, deriv (deriv F) r = 3 * deriv (deriv b) r / b r
  tangential : ∀ r > 0, deriv F r * b r * deriv b r =
    b r * deriv (deriv b) r - 2 * (1 - deriv b r ^ 2)
  hamilton : ∀ r > 0, H - deriv F r ^ 2 =
    -(deriv (deriv F) r + 3 * deriv F r * deriv b r / b r)
  tail : RadialBounds b

private theorem ClassicalBryantProfiles.potential_slope_tip {b F : ℝ → ℝ} {H : ℝ}
    (h : ClassicalBryantProfiles b F H) : deriv F 0 = 0 := by
  have hd := (h.smooth_potential.differentiable (by simp) 0).hasDerivAt
  have hc := ((h.smooth_potential.differentiable (by simp) (-(0 : ℝ))).hasDerivAt.comp 0
    (hasDerivAt_id 0).neg)
  have he := hc.congr_of_eventuallyEq (Eventually.of_forall fun x => (h.even_potential x).symm)
  have hh := he.unique hd
  simp only [neg_zero, mul_neg, mul_one] at hh
  linarith

/-- The positive radial curvature of the classical solution forces positive Hamilton
energy, before choosing the unit-curvature representative. -/
theorem ClassicalBryantProfiles.hamilton_pos {b F : ℝ → ℝ} {H : ℝ}
    (h : ClassicalBryantProfiles b F H) : 0 < H := by
  have hn {r : ℝ} (hr : 0 < r) : deriv (deriv F) r < 0 := by
    rw [h.radial _ hr]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (h.warp_concave _ hr))
      (h.warp_pos _ hr)
  have hm := strictAntiOn_of_deriv_neg (convex_Ici 0)
    ((h.smooth_potential.deriv' (n := ∞)).continuous.continuousOn)
    (fun r hr => hn (by simpa using hr))
  have h₁ : deriv F 1 < 0 := by
    simpa only [h.potential_slope_tip] using
      hm (show (0 : ℝ) ∈ Ici 0 by simp) (show (1 : ℝ) ∈ Ici 0 by norm_num) zero_lt_one
  have h₂ := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 3) h₁) (h.warp_slope_pos 1 one_pos))
    (h.warp_pos 1 one_pos)
  linarith only [h.hamilton 1 one_pos, hn one_pos, sq_nonneg (deriv F 1), h₂]

private theorem rescaled_radius_bounds {a : ℝ} {b B : ℝ → ℝ} (ha : 0 < a)
    (hb : RadialBounds b) (he : ∀ r, B r = b (a * r) / a)
    (hd : ∀ r, deriv B r = deriv b (a * r))
    (hdd : ∀ r, deriv (deriv B) r = a * deriv (deriv b) (a * r)) : RadialBounds B := by
  obtain ⟨c, hc, C, hC, hu⟩ := hb
  have hroot := Real.sqrt_pos.mpr ha
  have hs := Real.sq_sqrt ha.le
  have hl := tendsto_const_nhds (x := a) |>.pos_mul_atTop ha (tendsto_id (α := ℝ))
  refine ⟨c / √a, div_pos hc hroot, C / √a, div_pos hC hroot, ?_⟩
  filter_upwards [hl.eventually hu, eventually_gt_atTop (0 : ℝ)] with r hx hr
  have hr' := Real.sqrt_pos.mpr hr
  simp only [id_eq] at hx
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hx
  rw [Real.sqrt_mul ha.le] at h₁ h₂ h₃ h₄
  rw [he, hd, hdd, abs_mul, abs_of_pos ha]
  constructor
  · rw [le_div_iff₀ ha]
    apply le_trans _ h₁
    field_simp
    rw [hs]
  constructor
  · rw [div_le_iff₀ ha]
    apply h₂.trans
    field_simp
    rw [hs]
  constructor
  · exact h₃.trans_eq (by field_simp)
  · apply (mul_le_mul_of_nonneg_left h₄ ha.le).trans_eq
    field_simp

private theorem rescaled_tip_germ {b F : ℝ → ℝ} (hg : SmoothSquareGerms b F)
    {a : ℝ} (ha : 0 < a) : SmoothSquareGerms
      (fun r => b (a * r) / a) (fun r => F 0 - F (a * r)) := by
  obtain ⟨P, U, d, hd, hp, hu, he⟩ := hg
  let d' := d / a ^ 2
  have hd' : 0 < d' := div_pos hd (sq_pos_of_pos ha)
  let J := fun s : ℝ => a ^ 2 * s
  have hm : MapsTo J (Ioo (-d') d') (Ioo (-d) d) := by
    intro s hs
    have ha' := sq_pos_of_pos ha
    have h₁ := mul_lt_mul_of_pos_left hs.1 ha'
    have h₂ := mul_lt_mul_of_pos_left hs.2 ha'
    dsimp [J, d'] at *
    constructor <;> linarith [show a ^ 2 * (d / a ^ 2) = d by field_simp]
  have hJ : ContDiff ℝ ∞ J := contDiff_const.mul contDiff_id
  refine ⟨P ∘ J, fun s => F 0 - U (J s), d', hd', hp.comp hJ.contDiffOn hm,
    contDiffOn_const.sub (hu.comp hJ.contDiffOn hm), ?_⟩
  have ht : Tendsto (fun r : ℝ => a * r) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ => a * r) := continuous_const.mul continuous_id
    simpa only [mul_zero] using hc.tendsto (0 : ℝ)
  filter_upwards [ht.eventually he] with r hr
  rw [hr.1, hr.2]
  simp only [Function.comp_apply, J, mul_pow]
  field_simp
  trivial

/-- The original signed equation, its arbitrary Hamilton energy, and a radial model at
that scale construct the normalized reference of the rigidity theorem. -/
theorem ClassicalBryantProfiles.normalized_model {b F : ℝ → ℝ} {H : ℝ}
    (h : ClassicalBryantProfiles b F H) :
    let a := (√H)⁻¹
    ∃ m : BryantModel, (∀ r, m.warp r = b (a * r) / a) ∧
      ∀ r, m.radialPotential r = F 0 - F (a * r) := by
  have hH := h.hamilton_pos
  let a := (√H)⁻¹
  have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr hH)
  have hunit : a ^ 2 * H = 1 := by
    dsimp [a]
    rw [inv_pow, Real.sq_sqrt hH.le, inv_mul_cancel₀ hH.ne']
  let B (r : ℝ) := b (a * r) / a
  let P (r : ℝ) := F 0 - F (a * r)
  have harg (r : ℝ) : HasDerivAt (fun t : ℝ => a * t) a r := by
    simpa using (hasDerivAt_id r).const_mul a
  have hdB (r : ℝ) : deriv B r = deriv b (a * r) := by
    have hh := (((h.smooth_warp.differentiable (by simp) _).hasDerivAt.comp r (harg r)).div_const a)
    exact hh.deriv.trans (by field_simp)
  have hddB (r : ℝ) : deriv (deriv B) r = a * deriv (deriv b) (a * r) := by
    have hh := ((h.smooth_warp.deriv' (n := ∞)).differentiable (by simp) _).hasDerivAt.comp r
      (harg r)
    exact (hh.congr_of_eventuallyEq (Eventually.of_forall hdB)).deriv.trans (mul_comm ..)
  have hdP (r : ℝ) : deriv P r = -(a * deriv F (a * r)) := by
    have hh := ((h.smooth_potential.differentiable (by simp) _).hasDerivAt.comp r (harg r))
    exact ((hasDerivAt_const r (F 0)).sub hh).deriv.trans (by ring)
  have hddP (r : ℝ) : deriv (deriv P) r = -(a ^ 2 * deriv (deriv F) (a * r)) := by
    have hh := ((h.smooth_potential.deriv' (n := ∞)).differentiable (by simp) _).hasDerivAt.comp r
      (harg r)
    exact ((hh.const_mul a).neg.congr_of_eventuallyEq (Eventually.of_forall hdP)).deriv.trans
      (by ring)
  have hbo : Function.Odd B := fun r => by simp only [B, mul_neg, h.odd_warp (a * r), neg_div]
  have hpe : Function.Even P := fun r => by simp only [P, mul_neg, h.even_potential (a * r)]
  have hb0 : b 0 = 0 := by have hc := h.odd_warp 0; simp only [neg_zero] at hc; linarith
  have hsm : ContDiff ℝ ∞ (fun r : ℝ => a * r) := contDiff_const.mul contDiff_id
  have hr : RadialModel B P := by
    refine ⟨(h.smooth_warp.comp hsm).div_const _, contDiff_const.sub (h.smooth_potential.comp hsm),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      rescaled_radius_bounds ha h.tail (fun _ => rfl) hdB hddB⟩
    · simp [B, hb0]
    · simpa only [hdB, mul_zero] using h.warp_slope_tip
    · simp [P]
    · simp [hdP, h.potential_slope_tip]
    · exact fun r hr => div_pos (h.warp_pos _ (mul_pos ha hr)) ha
    · exact fun r hr => (hdB r).symm ▸ h.warp_slope_pos _ (mul_pos ha hr)
    · exact fun r hr => (hddB r).symm ▸ mul_neg_of_pos_of_neg ha (h.warp_concave _ (mul_pos ha hr))
    · intro r hr
      rw [hddP, hddB, h.radial _ (mul_pos ha hr)]
      dsimp [B]
      field_simp
    · intro r hr
      rw [hdP, hdB, hddB]
      have he := h.tangential _ (mul_pos ha hr)
      dsimp [B]
      field_simp
      linear_combination -he
    · intro r hr
      rw [hdP, hddP, hdB]
      have he := h.hamilton _ (mul_pos ha hr)
      dsimp [B]
      field_simp [((h.warp_pos _ (mul_pos ha hr))).ne'] at he ⊢
      linear_combination (a ^ 2 * he) - b (a * r) * hunit
  obtain ⟨m, hm, hf⟩ := BryantModel.exists_of_distance_profiles hr hbo hpe
    (rescaled_tip_germ h.tip_regular ha)
  exact ⟨m, congrFun hm, congrFun hf⟩

end BryantBlueprint
