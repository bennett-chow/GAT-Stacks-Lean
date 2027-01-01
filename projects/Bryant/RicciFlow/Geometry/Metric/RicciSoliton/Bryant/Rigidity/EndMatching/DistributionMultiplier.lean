/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.DistributionAlgebra

/-! # Multiplying fixed-order exterior distributions by metric coefficients -/

noncomputable section
open Set Filter Function Metric MeasureTheory Topology
open scoped ContDiff BigOperators
namespace BryantBlueprint

local notation "E" => Euc 4
local notation "∞₄" => comap (norm : Euc 4 → ℝ) atTop

/-- Multiplying a unit test by a coefficient smooth only near its support still gives a
globally smooth test. Boundary points are treated on the closed support of the input. -/
private theorem smooth_test_multiplier {a ψ : E → ℝ} {B : Set E} (hB : IsClosed B)
    (hψ : ContDiff ℝ ∞ ψ) (hs : support ψ ⊆ B)
    (ha : ∀ y ∈ B, ContDiffAt ℝ ∞ a y) : ContDiff ℝ ∞ (fun y => ψ y * a y) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : y ∈ B
  · exact hψ.contDiffAt.mul (ha y hy)
  · have he : ψ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp
      (fun h => hy ((closure_minimal hs hB) h))
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (he.mono (fun z h => by simp [h]))

/-- Each derivative can fall on either factor. All derivative orders through the finite
cutoff share one test seminorm; the coefficient bound may depend on the center. -/
private theorem jet_test_multiplier {a ψ : E → ℝ} {U B : Set E} (hU : IsOpen U)
    (hB : IsClosed B) (hBU : B ⊆ U) (hψ : ContDiff ℝ ∞ ψ) (ha : ContDiffOn ℝ ∞ a U)
    (hs : support ψ ⊆ B) {K D : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ D) {k : ℕ}
    (hψj : ∀ j ≤ k, ∀ y, ‖iteratedFDeriv ℝ j ψ y‖ ≤ K)
    (haj : ∀ y ∈ B, ∀ j ≤ k, ‖iteratedFDeriv ℝ j a y‖ ≤ D) :
    ∀ j ≤ k, ∀ y, ‖iteratedFDeriv ℝ j (fun z => ψ z * a z) y‖ ≤ (2 : ℝ) ^ k * K * D := by
  intro j hj y
  by_cases hy : y ∈ B
  · have hyU := hBU hy
    rw [← iteratedFDerivWithin_of_isOpen j hU hyU]
    apply (norm_iteratedFDerivWithin_mul_le hψ.contDiffOn ha hU.uniqueDiffOn hyU (by simp)).trans
    calc
      _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * K * D := by
        apply Finset.sum_le_sum
        intro i hi
        rw [iteratedFDerivWithin_of_isOpen _ hU hyU, iteratedFDerivWithin_of_isOpen _ hU hyU]
        gcongr
        · exact hψj _ ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hj) _
        · exact haj y hy _ ((Nat.sub_le ..).trans hj)
      _ = (2 : ℝ) ^ j * K * D := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        congr 2
        exact_mod_cast Nat.sum_range_choose j
      _ ≤ _ := by gcongr; norm_num
  · have he : (fun z => ψ z * a z) =ᶠ[𝓝 y] 0 := by
      have h := notMem_tsupport_iff_eventuallyEq.mp
        (show y ∉ tsupport ψ from fun h => hy ((closure_minimal hs hB) h))
      exact h.mono (fun z hz => by simp [hz])
    rw [(he.iteratedFDeriv ℝ j).self_of_nhds]
    simpa only [iteratedFDeriv_zero, Pi.zero_apply, norm_zero] using
      (show 0 ≤ (2 : ℝ) ^ k * K * D by positivity)

/-- Polynomially controlled smooth scalar coefficients preserve the order of exponential
distributional control. The radius-dependent loss in the test norm is absorbed by a
decrease of exponential rate. -/
theorem ExteriorDistribution.mul_coeff {μ : Measure E} {u a : E → ℝ} {k : ℕ}
    (hu : ExteriorDistribution μ u k) (ha : ExteriorPolynomial a) :
    ExteriorDistribution μ (fun x => a x * u x) k := by
  obtain ⟨C, hC, b, hb, S, hS⟩ := hu.decay
  obtain ⟨m, hm⟩ := ha.jets k
  obtain ⟨R, hR⟩ := eventually_on_exterior (ha.smooth.and hm)
  let U := {y : E | R < ‖y‖}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hsm : ContDiffOn ℝ ∞ a U := fun y hy => (hR y hy).1.contDiffWithinAt
  have he : ExpSmall (fun s : ℝ => C * Real.exp (-b * s)) :=
    ⟨C, hC, b, hb, .of_forall (fun _ => (abs_of_pos (mul_pos hC (Real.exp_pos _))).le)⟩
  obtain ⟨L, hL, β, hβ, hpow⟩ := he.pow_mul m
  obtain ⟨T, hT⟩ := eventually_atTop.mp hpow
  let Z := (2 : ℝ) ^ k * 2 ^ m
  have hZ : 0 < Z := by dsimp [Z]; positivity
  refine ⟨(ha.smooth.and hu.smooth).mono (fun _ h => h.1.mul h.2),
    Z * L, mul_pos hZ hL, β, hβ, max (max S (R + 1)) (max T 1), ?_⟩
  intro x hx ψ hψ hs K hj
  let s := ‖x‖
  have h₁ : max S (R + 1) < s := (le_max_left ..).trans_lt hx
  have h₂ : max T 1 < s := (le_max_right ..).trans_lt hx
  have hs₁ : 1 ≤ s := (le_max_right ..).trans h₂.le
  have hK := (norm_nonneg _).trans (hj 0 (Nat.zero_le _) x)
  let B := closedBall x 1
  have hBU : B ⊆ U := fun y hy => by
    change R < ‖y‖
    linarith only [(le_max_right S (R + 1)).trans_lt h₁, (radius_in_unit_test_ball hy).1]
  have hA : ∀ y ∈ B, ∀ j ≤ k, ‖iteratedFDeriv ℝ j a y‖ ≤ (2 * s) ^ m := by
    intro y hy j hj'
    apply ((hR y (hBU hy)).2 j hj').trans
    exact pow_le_pow_left₀ (norm_nonneg _) (by
      linarith only [(radius_in_unit_test_ball hy).2, hs₁] : ‖y‖ ≤ 2 * s) m
  have hprod := jet_test_multiplier hU isClosed_closedBall hBU hψ hsm hs hK
    (pow_nonneg (by positivity : 0 ≤ 2 * s) m) hj hA
  have hψa := smooth_test_multiplier isClosed_closedBall hψ hs (fun y hy => (hR y (hBU hy)).1)
  have htest := hS x ((le_max_left ..).trans_lt h₁) (fun y => ψ y * a y) hψa
    ((support_mul_subset_left _ _).trans hs) _ hprod
  simp only [mul_assoc] at htest
  apply htest.trans
  have hp : s ^ m * (C * Real.exp (-b * s)) ≤ L * Real.exp (-β * s) :=
    (le_abs_self _).trans (hT s ((le_max_left ..).trans h₂.le))
  calc
    _ = K * Z * (s ^ m * (C * Real.exp (-b * s))) := by
      simp only [s, Z, mul_pow]
      ring
    _ ≤ K * Z * (L * Real.exp (-β * s)) := mul_le_mul_of_nonneg_left hp (mul_nonneg hK hZ.le)
    _ = _ := by dsimp [s]; ring

end BryantBlueprint
