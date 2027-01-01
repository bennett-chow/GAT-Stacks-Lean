/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import PhysicalHeight

/-! # Physical mass of the regularized divisor weights -/

noncomputable section

open Set Filter MeasureTheory ComplexManifold DifferentialGeometry
open ComplexManifold.PotentialCurrent
open DifferentialGeometry.DifferentialForm (exteriorDerivative wedge)
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.MixedTrace
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    [T2Space G] [CompactSpace G]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "I" => 𝓘(ℝ, E)
local notation "vol" => riemannianVolumeMeasure I G


open private height_exhausts from HeightComparison
open private form_pos from PhysicalHeight

/-- A logarithmic height at each actual scale compares the varying
physical trace integrals with a fixed finite reference volume. -/
theorem physical_weight (h : SmoothRiemannianMetric I G) (t : C^∞⟮I, G; ℝ⟯) (δ : ℕ → ℝ) :
    PhysicalWeight h t δ := by
  intro dim kh ht null hd small H g u B K M hb hk hm kg hu ha hs
  obtain ⟨d, eq⟩ := Nat.exists_eq_succ_of_ne_zero dim.ne'
  have fin (q : SmoothRiemannianMetric I G) : IsFiniteMeasure (vol q) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  let := fin h
  let L (j : ℕ) := -Real.log (δ j)
  have pos (j : ℕ) : 0 < L j := neg_pos.mpr (Real.log_neg (hd j).1 (hd j).2)
  have high : Tendsto L atTop atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨small, Eventually.of_forall fun j => (hd j).1⟩))
  have reg (a : ℝ) (ha : 0 < a) : ContMDiff I 𝓘(ℝ) ∞ (fun x => Real.log (a + t x)) := by
    have ca : ContMDiff I 𝓘(ℝ) ∞ (fun x => a + t x) := contMDiff_const.add t.contMDiff
    exact fun x => (Real.contDiffAt_log.mpr
      (add_pos_of_pos_of_nonneg ha (ht x)).ne').contMDiffAt.comp x (ca x)
  let ψ (j : ℕ) : C^∞⟮I, G; ℝ⟯ :=
    ⟨fun x => 1 + sectionHeight (δ j) (t x),
      contMDiff_const.add ((reg 1 one_pos).sub (reg _ (hd j).1))⟩
  let w (j : ℕ) (x : G) := δ j / (δ j + t x)
  have den (j : ℕ) (x : G) : 0 < δ j + t x := add_pos_of_pos_of_nonneg (hd j).1 (ht x)
  have pw (j : ℕ) (x : G) : 0 ≤ w j x := div_nonneg (hd j).1.le (den j x).le
  have maj (j : ℕ) (x : G) : w j x * L j ≤ sectionHeight (δ j) (t x) :=
    (le_div_iff₀ (pos j)).mp (height_comparison _ (hd j) _ (ht x)).1
  have one (j : ℕ) (x : G) : 1 ≤ ψ j x :=
    le_add_of_nonneg_right ((mul_nonneg (pw j x) (pos j).le).trans (maj j x))
  have tr (j : ℕ) : Continuous (realTrace (g j) H) := by
    have he : realTrace (g j) H = fun x => 2 * complexTrace (g j) H x :=
      funext (realTrace_eq_two_mul (g j) H)
    rw [he]
    exact continuous_const.mul (contMDiff_complexTrace _ _).continuous
  obtain ⟨hh, -⟩ := form_pos h kh
  have nonneg (j : ℕ) (x : G) : 0 ≤ realTrace (g j) H x := by
    rw [realTrace_eq_two_mul]
    apply mul_nonneg (by norm_num)
    apply complexTrace_nonneg eq (g j) H (kg j).1 hh.2
    intro v
    rw [show H = canonicalFundamentalForm h from rfl, canonicalFundamentalForm_apply h kh.1,
      kh.1]
    by_cases hv : v = 0
    · simp [hv]
    exact (h.pos x v hv).le
  have int (j : ℕ) : Integrable (fun x => w j x * realTrace (g j) H x) (vol (g j)) := by
    let := fin (g j)
    have cw : Continuous (w j) :=
      continuous_const.div (continuous_const.add t.contMDiff.continuous) fun x => (den j x).ne'
    exact (cw.mul (tr j)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨int, ?_⟩
  have limit : Tendsto (fun j => (∫ x, ψ j x ∂vol h) / L j) atTop (𝓝 0) := by
    have mt := t.contMDiff.continuous.measurable
    have aux := (height_exhausts mt ht hd small).tendsto
      (measurableSet_eq_fun mt measurable_const) (vol h)
    rw [measureReal_def, null, ENNReal.toReal_zero] at aux
    have hl := ((tendsto_const_nhds (x := (∫ _ : G, (1 : ℝ) ∂vol h))).div_atTop high).add aux
    rw [zero_add] at hl
    apply hl.congr'
    filter_upwards with j
    have ci : Continuous (fun x => sectionHeight (δ j) (t x)) :=
      ((reg 1 one_pos).sub (reg _ (hd j).1)).continuous
    have ii := ci.integrable_of_hasCompactSupport (μ := vol h) (HasCompactSupport.of_compactSpace _)
    change _ + _ = (∫ x, 1 + sectionHeight (δ j) (t x) ∂vol h) / L j
    rw [integral_add (integrable_const _) ii, add_div, integral_div]
  let C := (B + 2 * M * K) ^ d * (2 * ((d : ℝ) + 1))
  have up := limit.const_mul C
  rw [mul_zero] at up
  refine squeeze_zero (fun j => integral_nonneg fun x => mul_nonneg (pw j x) (nonneg j x)) ?_ up
  intro j
  let := fin (g j)
  have amp := physical_height eq h (g j) kh (kg j) (u j) (ψ j) B K M hb hk hm
    (hu j) (one j) (ha j) (hs j _ fun _ => rfl)
  rw [← mul_div_assoc, le_div_iff₀ (pos j), ← integral_mul_const]
  have ii := ((ψ j).contMDiff.continuous.mul (tr j)).integrable_of_hasCompactSupport
    (μ := vol (g j)) (HasCompactSupport.of_compactSpace _)
  refine (integral_mono ((int j).mul_const (L j)) ii (fun x => ?_)).trans ?_
  · change w j x * realTrace (g j) H x * L j ≤ ψ j x * realTrace (g j) H x
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right ((maj j x).trans (le_add_of_nonneg_left zero_le_one))
      (nonneg j x)
  · exact amp.trans_eq (mul_assoc _ _ _).symm

end MMPCheck.Projective
end
