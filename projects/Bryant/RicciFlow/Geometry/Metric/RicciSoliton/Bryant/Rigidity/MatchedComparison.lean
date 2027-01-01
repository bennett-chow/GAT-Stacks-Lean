/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Profile.Translations
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Sliding
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Comparison.Contact
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Comparison.Critical
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # Scalar comparison on the matched exterior

The translated scalar profile separates from any distinct translation at order s⁻².
The bound from the Cartesian end chart is uniform over each entire potential level.
-/

open Set Filter Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian

noncomputable section
namespace BryantBlueprint

/-- A positive translate gap eventually dominates any prescribed exponential envelope. -/
theorem ReferenceScalar.eventually_gap_gt_exp {B : ℝ → ℝ} (h : ReferenceScalar B)
    {c d C b : ℝ} (hcd : c < d) (hC : 0 < C) (hb : 0 < b) :
    ∀ᶠ s : ℝ in atTop, C * Real.exp (-b * s) < B (s + c) - B (s + d) := by
  have he : ExpSmall (fun s => C * Real.exp (-b * s)) :=
    ⟨C, hC, b, hb, .of_forall fun s => (abs_of_pos (mul_pos hC (Real.exp_pos _))).le⟩
  have hlim := (h.shift_difference c d).sub ((he.pow_mul 2).tendsto_zero)
  rw [sub_zero] at hlim
  have hp : 0 < (d - c) * (3 / 2 : ℝ) := mul_pos (sub_pos.mpr hcd) (by norm_num)
  filter_upwards [hlim.eventually (lt_mem_nhds hp)] with s hs
  change 0 < s ^ 2 * (B (s + c) - B (s + d)) - s ^ 2 * (C * Real.exp (-b * s)) at hs
  rw [← mul_sub] at hs
  exact sub_pos.mp (pos_of_mul_pos_right hs (sq_nonneg s))

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
  {B b : ℝ → ℝ} {c : ℝ}

/-- Extract the uniform scalar estimate at actual points of the end. -/
theorem HasMatchedEnd.scalar_tail (hm : HasMatchedEnd g f B b c) :
    ∃ C > 0, ∃ k > 0, ∃ S, ∀ p, S < f p →
      |metricScalarAt g p - B (f p + c)| ≤ C * Real.exp (-k * f p) := by
  obtain ⟨s₀, φ, _, _, _, htarget, hpot, _, hscalar, _⟩ := hm
  obtain ⟨C, hC, k, hk, S, hS⟩ := hscalar 0
  refine ⟨C, hC, k, hk, max s₀ S, fun p hp => ?_⟩
  have ht : p ∈ φ.target := htarget ▸ (lt_of_le_of_lt (le_max_left ..) hp)
  let x := φ.symm p
  have hx : x ∈ φ.source := φ.map_target ht
  have he : φ x = p := φ.right_inv ht
  have hf : ‖x‖ = f p := (hpot x hx).symm.trans (congrArg f he)
  have hbnd := hS x (hf ▸ lt_of_le_of_lt (le_max_right ..) hp) 0 le_rfl
  simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, he, hf] using hbnd

/-- On the end every larger shift gives a strict lower barrier. -/
theorem HasMatchedEnd.eventually_gt_shift (hm : HasMatchedEnd g f B b c)
    (href : ReferenceScalar B) {d : ℝ} (hcd : c < d) :
    ∃ S, ∀ p, S < f p → B (f p + d) < metricScalarAt g p := by
  obtain ⟨C, hC, k, hk, S, hS⟩ := hm.scalar_tail
  obtain ⟨T, hT⟩ := eventually_atTop.1 (href.eventually_gap_gt_exp hcd hC hk)
  refine ⟨max S T, fun p hp => ?_⟩
  have h₁ := (abs_le.mp (hS p (lt_of_le_of_lt (le_max_left ..) hp))).1
  have h₂ := hT (f p) ((le_max_right ..).trans hp.le)
  linarith

/-- On the end every smaller shift gives a strict upper barrier. -/
theorem HasMatchedEnd.eventually_lt_shift (hm : HasMatchedEnd g f B b c)
    (href : ReferenceScalar B) {d : ℝ} (hdc : d < c) :
    ∃ S, ∀ p, S < f p → metricScalarAt g p < B (f p + d) := by
  obtain ⟨C, hC, k, hk, S, hS⟩ := hm.scalar_tail
  obtain ⟨T, hT⟩ := eventually_atTop.1 (href.eventually_gap_gt_exp hdc hC hk)
  refine ⟨max S T, fun p hp => ?_⟩
  have h₁ := (abs_le.mp (hS p (lt_of_le_of_lt (le_max_left ..) hp))).2
  have h₂ := hT (f p) ((le_max_right ..).trans hp.le)
  linarith

/-- The exterior chart contains points of arbitrarily large potential. -/
theorem HasMatchedEnd.exists_lt_potential (hm : HasMatchedEnd g f B b c) (S : ℝ) :
    ∃ p, S < f p := by
  obtain ⟨s₀, φ, _, _, hsource, _, hpot, _⟩ := hm
  obtain ⟨x, hx⟩ := NormedSpace.exists_lt_norm ℝ (Euc 4) (max S s₀)
  have hx' : x ∈ φ.source := hsource ▸ (lt_of_le_of_lt (le_max_right ..) hx)
  exact ⟨φ x, (lt_of_le_of_lt (le_max_left ..) hx).trans_eq (hpot x hx').symm⟩

/-- The matched phase is the only one admitting global scalar equality. -/
theorem HasMatchedEnd.phase_eq_of_scalar_eq (hm : HasMatchedEnd g f B b c)
    (href : ReferenceScalar B) {d : ℝ} (he : ∀ p, metricScalarAt g p = B (f p + d)) : c = d := by
  obtain hcd | hcd | hdc := lt_trichotomy c d
  · obtain ⟨S, hS⟩ := hm.eventually_gt_shift href hcd
    obtain ⟨p, hp⟩ := hm.exists_lt_potential S
    exact ((hS p hp).ne (he p).symm).elim
  · exact hcd
  · obtain ⟨S, hS⟩ := hm.eventually_lt_shift href hdc
    obtain ⟨p, hp⟩ := hm.exists_lt_potential S
    exact ((hS p hp).ne (he p)).elim

variable [T3Space M] [SigmaCompactSpace M]

/-- The elliptic step only needs to propagate contact at regular points. All other ingredients
of sliding, including strict exterior comparison and exclusion of critical contact, follow
here from the normalized soliton and the matched end. -/
theorem HasMatchedEnd.slide_of_regular_contact (hm : HasMatchedEnd g f B b c)
    (hs : NormalizedSmoothSoliton g f) (href : ReferenceScalar B)
    (hB : Continuous B) (hB0 : B 0 = 1)
    (hcontact : ∀ d > max 0 c, (∀ p, B (f p + d) ≤ metricScalarAt g p) →
      ∀ p, B (f p + d) = metricScalarAt g p → gradFun g f p ≠ 0 →
      ∀ᶠ y in 𝓝 p, B (f y + d) = metricScalarAt g y) :
    ∀ p, B (f p + max 0 c) ≤ metricScalarAt g p := by
  have : ConnectedSpace M := hs.1
  have hmono : AntitoneOn B (Ici 0) := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hxy
    · rfl
    rcases eq_or_lt_of_le (show 0 ≤ x from hx) with rfl | hx
    · rw [hB0]
      exact (href.range_pos hxy).2.le
    · exact (href.strictAnti hx (hx.trans hxy) hxy).le
  obtain ⟨p, hp⟩ := hs.2.2.2.2.2.2.1
  have hpmin : IsLocalMin (f : M → ℝ) p := Eventually.of_forall fun y =>
    show f p ≤ f y from hp ▸ hs.2.2.2.2.2.1 y
  have hcrit : gradFun g f p = 0 :=
    gradFun_eq_zero_of_mfderiv_eq_zero g f (mfderiv_eq_zero_at_spatial_min hpmin
      (f.contMDiff.mdifferentiable (by simp) p))
  have hRp := BryantComparison.scalar_eq_one_of_critical hs p hcrit
  apply slide_profiles_of_open_contact (le_max_left ..) hs.2.2.2.2.1 hs.2.2.2.2.2.1
    (metricScalar_smooth g).continuous (fun y => (hs.2.2.2.2.2.2.2 y).1) hB hmono
    (tendsto_zero_of_mul_argument href.leading)
    (fun d hd => hm.eventually_gt_shift href ((le_max_right ..).trans_lt hd))
    ⟨p, hp, fun d hd => ((href.range_pos ((le_max_left ..).trans_lt hd)).2).trans_eq hRp.symm⟩
  intro d hd hw
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  apply hcontact d hd hw y hy
  intro hcrit'
  have hlt := (href.range_pos (add_pos_of_nonneg_of_pos (hs.2.2.2.2.2.1 y)
    ((le_max_left ..).trans_lt hd))).2
  exact hlt.ne (hy.trans (BryantComparison.scalar_eq_one_of_critical hs y hcrit'))

/-- Global comparison with the Bryant reference at the limiting admissible phase. -/
theorem HasMatchedEnd.slide (hm : HasMatchedEnd g f B b c) (hs : NormalizedSmoothSoliton g f)
    (href : ReferenceScalar B) (hB : ContDiff ℝ ∞ B) (hB0 : B 0 = 1) :
    ∀ p, B (f p + max 0 c) ≤ metricScalarAt g p := by
  apply hm.slide_of_regular_contact hs href hB.continuous hB0
  intro d hd hw p heq hreg
  let φ := fun z => B (z + d)
  have hφ : ContDiff ℝ ∞ φ := hB.comp (contDiff_id.add contDiff_const)
  have h₁ : deriv φ = fun z => deriv B (z + d) := funext (deriv_comp_add_const B d)
  have hODE (y : M) : BryantComparison.ProfileEquationAt φ (f y) := by
    unfold BryantComparison.ProfileEquationAt
    rw [h₁, deriv_comp_add_const]
    exact href.equation _ (add_pos_of_nonneg_of_pos (hs.2.2.2.2.2.1 y)
      ((le_max_left ..).trans_lt hd))
  exact (BryantComparison.regular_contact hs hφ p hreg heq.symm hw (.of_forall hODE)).mono
    fun y hy => hy.symm

end BryantBlueprint
