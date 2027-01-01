/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeGaussianLift
import OriginalSmoothRampSources

/-! # Endpoint and interior prices for the weighted profiles -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

/-- The coefficient of the interior sum is fixed before the width.
The endpoint coefficient is fixed before the integer length. -/
def nativeWeightedProfilesContract : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ R : ℝ, 8 ≤ R → ∃ C : ℝ, 1 ≤ C ∧ ∀ L : ℕ,
    ∃ (f h : ℝ → ℝ) (w z : ℝ → ℝ → ℝ),
      ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ h ∧ HasCompactSupport f ∧ HasCompactSupport h ∧
      (∀ x, 0 ≤ f x) ∧ (∀ y, 0 ≤ h y) ∧
      ∀ x y,
        let D := nativePlaneDerivative
        (f x * h y ≠ 0 → x ∈ Icc (-5) ((L : ℝ) + 5)) ∧
        D f x * h y = w x y - z x y ∧
        w x y ∈ Icc 0 C ∧ z x y ∈ Icc 0 (C * nativeCappedShift L L x) ∧
        (5 < |x| → w x y = 0) ∧ (5 < |x - L| → z x y = 0) ∧
        (|x| ≤ 4 → |y| ≤ 4 → 1 / 2 ≤ w x y) ∧
        -(D (D f) x * h y + f x * D (D h) y) ≤
          C * (1 + nativeCappedShift L L x) +
          c / R * ∑ j ∈ Finset.range (L + 1), nativeCappedShift L j x

private lemma cap_nonneg (L j x : ℝ) : 0 ≤ nativeCappedShift L j x :=
  le_min (Real.exp_pos _).le (Real.exp_pos _).le

private lemma price_band {L j x y R B a d b : ℝ}
    (hj : j ∈ Icc 0 L) (hB : 1 ≤ B) (ha : a ∈ Icc 0 1) (hd : |d| ≤ B)
    (hb : b ∈ Icc 0 1) (h₁ : 5 < |x - j| → a = 0 ∧ d = 0)
    (h₂ : R + 3 < |y| → b = 0) :
    let G := Real.exp (x ^ 2 / 4) * Real.exp (y ^ 2 / 4)
    let C := B * Real.exp ((25 + (R + 3) ^ 2) / 4)
    G * a * b ∈ Icc 0 (C * nativeCappedShift L j x) ∧
    |G * d * b| ≤ C * nativeCappedShift L j x := by
  intro G C
  have hg : 0 ≤ G := by unfold G; positivity
  have hB0 := zero_le_one.trans hB
  have hc : 0 ≤ C * nativeCappedShift L j x :=
    mul_nonneg (mul_nonneg hB0 (Real.exp_pos _).le) (cap_nonneg _ _ _)
  by_cases hx : 5 < |x - j|
  · obtain ⟨ha0, hd0⟩ := h₁ hx
    simp only [ha0, hd0, mul_zero, zero_mul, abs_zero, mem_Icc, le_refl, hc, and_self]
  by_cases hy : R + 3 < |y|
  · simp only [h₂ hy, mul_zero, abs_zero, mem_Icc, le_refl, hc, and_self]
  have hu : G * B ≤ C * nativeCappedShift L j x := by
    have ht := native_gaussian_lift.2 L j x y (R + 3) hj (le_of_not_gt hx) (le_of_not_gt hy)
    unfold C
    rw [mul_comm G, mul_assoc]
    exact mul_le_mul_of_nonneg_left ht hB0
  have hw := mul_nonneg hg ha.1
  refine ⟨⟨mul_nonneg hw hb.1, (mul_le_of_le_one_right hw hb.2).trans
    ((mul_le_mul_of_nonneg_left (ha.2.trans hB) hg).trans hu)⟩, ?_⟩
  rw [abs_mul, abs_mul, abs_of_nonneg hg, abs_of_nonneg hb.1]
  exact (mul_le_of_le_one_right (mul_nonneg hg (abs_nonneg _)) hb.2).trans
    ((mul_le_mul_of_nonneg_left hd hg).trans hu)

private lemma integer_band (L : ℕ) (x : ℝ) (hx : x ∈ Icc (-5) ((L : ℝ) + 5)) :
    ∃ j : ℕ, j ≤ L ∧ |x - j| ≤ 5 := by
  induction L with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    rw [Nat.cast_zero, sub_zero, abs_le]
    simpa only [Nat.cast_zero, zero_add, mem_Icc] using hx
  | succ n ih =>
    by_cases h : x ≤ (n : ℝ) + 5
    · obtain ⟨j, hj, hj'⟩ := ih ⟨hx.1, h⟩
      exact ⟨j, hj.trans (Nat.le_succ n), hj'⟩
    refine ⟨n + 1, le_rfl, abs_le.mpr ?_⟩
    have ht := hx.2
    rw [Nat.cast_succ] at ht ⊢
    constructor <;> linarith

private lemma price_middle (L : ℕ) {x y R B a d : ℝ} (hr : 8 ≤ R) (hB : 1 ≤ B)
    (ha : a ∈ Icc 0 9) (hd : -(2 * B / R) ≤ d)
    (hs : x ∉ Icc (-5) ((L : ℝ) + 5) → a = 0) (ht : 1 < |y| → 0 ≤ d) :
    let G := Real.exp (x ^ 2 / 4) * Real.exp (y ^ 2 / 4)
    let c := 18 * B * Real.exp ((25 + (1 : ℝ) ^ 2) / 4)
    (-(G * a * d) ≤ c / R * ∑ j ∈ Finset.range (L + 1), nativeCappedShift L j x) := by
  intro G c
  let T := ∑ j ∈ Finset.range (L + 1), nativeCappedShift L j x
  have hg : 0 ≤ G := by unfold G; positivity
  have hB0 := zero_le_one.trans hB
  have hr0 : 0 < R := by linarith
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => cap_nonneg _ _ _
  have hc : 0 ≤ c / R * T := by unfold c; positivity
  by_cases hx : x ∈ Icc (-5) ((L : ℝ) + 5)
  · by_cases hy : 1 < |y|
    · exact le_trans (neg_nonpos.mpr (mul_nonneg (mul_nonneg hg ha.1) (ht hy))) hc
    obtain ⟨j, hj, hdist⟩ := integer_band L x hx
    have hmem : (j : ℝ) ∈ Icc 0 (L : ℝ) := ⟨by positivity, by exact_mod_cast hj⟩
    have h₁ := native_gaussian_lift.2 L j x y 1 hmem hdist (le_of_not_gt hy)
    have h₂ : nativeCappedShift L j x ≤ T :=
      Finset.single_le_sum (f := fun i : ℕ => nativeCappedShift L i x)
        (fun _ _ => cap_nonneg _ _ _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    have h₃ := h₁.trans (mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le)
    calc
      _ = G * a * (-d) := by ring
      _ ≤ G * a * (2 * B / R) :=
        mul_le_mul_of_nonneg_left (neg_le.mp hd) (mul_nonneg hg ha.1)
      _ ≤ Real.exp ((25 + (1 : ℝ) ^ 2) / 4) * T * 9 * (2 * B / R) :=
        mul_le_mul_of_nonneg_right (mul_le_mul h₃ ha.2 ha.1
          (mul_nonneg (Real.exp_pos _).le hT)) (by positivity)
      _ = c / R * T := by unfold c; ring
  rw [hs hx, mul_zero, zero_mul, neg_zero]
  exact hc

/-- Sum the interior cost over all integer centers. The two endpoint
terms are estimated separately, also when the endpoint bands overlap. -/
theorem native_weighted_profiles : nativeWeightedProfilesContract := by
  obtain ⟨B, hB, hprof⟩ := native_real_profiles
  have hb0 := zero_le_one.trans hB
  refine ⟨18 * B * Real.exp ((25 + (1 : ℝ) ^ 2) / 4), by positivity, ?_⟩
  intro R hR
  let C := B * Real.exp ((25 + (R + 3) ^ 2) / 4)
  have hc : 1 ≤ C := one_le_mul_of_one_le_of_one_le hB (Real.one_le_exp (by positivity))
  refine ⟨C, hc, ?_⟩
  intro L
  have hl : (0 : ℝ) ≤ L := by positivity
  obtain ⟨A, a, b, hA, _, hb, hAc, hbc, hA', ha', hb'⟩ := hprof L R hl hR
  let f := fun x => Real.exp (x ^ 2 / 4) * A x
  let h := fun y => Real.exp (y ^ 2 / 4) * b y
  let G := fun x y : ℝ => Real.exp (x ^ 2 / 4) * Real.exp (y ^ 2 / 4)
  obtain ⟨hf, hfc, hf0, hdf⟩ := native_gaussian_lift.1 A hA hAc (fun x => (hA' x).1.1)
  obtain ⟨hh, hhc, hh0, hdh⟩ := native_gaussian_lift.1 b hb hbc (fun y => (hb' y).1.1)
  refine ⟨f, h, fun x y => G x y * a x * b y, fun x y => G x y * a (x - L) * b y,
    hf, hh, hfc, hhc, hf0, hh0, ?_⟩
  intro x y D
  obtain ⟨hAx, hAs, hAd, hAdd⟩ := hA' x
  obtain ⟨hax, had, hax0, has⟩ := ha' x
  obtain ⟨haz, hzd, _, hzs⟩ := ha' (x - L)
  obtain ⟨hby, hbs, hb1, hbd, hbp⟩ := hb' y
  have hp := price_band (x := x) (y := y) (show (0 : ℝ) ∈ Icc 0 (L : ℝ) from ⟨le_rfl, hl⟩)
    hB hax had hby (by simpa only [sub_zero] using has) hbs
  have he : nativeCappedShift L 0 x = 1 := by
    simp only [nativeCappedShift, zero_mul, zero_div, zero_pow (by decide : 2 ≠ 0), sub_zero,
      Real.exp_zero]
    exact min_eq_left (Real.one_le_exp (by positivity))
  simp only [he, mul_one] at hp
  have hq := price_band (x := x) (y := y) (show (L : ℝ) ∈ Icc 0 (L : ℝ) from ⟨hl, le_rfl⟩)
    hB haz hzd hby hzs hbs
  refine ⟨?_, ?_, hp.1, hq.1, ?_, ?_, ?_, ?_⟩
  · intro ht
    by_contra hx
    exact ht (by simp only [f, hAs hx, mul_zero, zero_mul])
  · unfold D
    rw [(hdf x).1, hAd]
    unfold G h
    ring
  · intro hx
    simp only [(has hx).1, mul_zero, zero_mul]
  · intro hx
    simp only [(hzs hx).1, mul_zero, zero_mul]
  · intro hx hy
    have hg : 1 ≤ G x y := one_le_mul_of_one_le_of_one_le
      (Real.one_le_exp (by positivity)) (Real.one_le_exp (by positivity))
    simp only [hax0 hx, mul_one]
    exact (hb1 hy).trans (le_mul_of_one_le_left hby.1 hg)
  · have hm := price_middle L hR hB hAx hbd hAs hbp
    have h₁ := (abs_le.mp hp.2).1
    have h₂ := (abs_le.mp hq.2).2
    unfold D
    rw [(hdf x).2, (hdh y).2, hAdd]
    unfold f h C
    linarith only [h₁, h₂, hm]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_weighted_profiles))

end DifferentialGeometry.PDE.RicciFlow
end
