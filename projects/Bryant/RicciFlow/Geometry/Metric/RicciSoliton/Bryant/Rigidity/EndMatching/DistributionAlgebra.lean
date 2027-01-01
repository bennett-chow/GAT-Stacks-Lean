/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.ShellDistributions
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.ExteriorPolynomial

/-! # Local operations on distribution estimates about remote Cartesian unit balls -/

noncomputable section
open Set Filter Topology Function Metric MeasureTheory
open scoped ContDiff BigOperators
namespace BryantBlueprint

local notation "E" => Euc 4
local notation "∞₄" => comap (norm : Euc 4 → ℝ) atTop

/-- All points in a unit test ball lie in the same exterior, allowing a one-unit loss. -/
theorem radius_in_unit_test_ball {x y : E} (hy : y ∈ closedBall x 1) :
    ‖x‖ - 1 ≤ ‖y‖ ∧ ‖y‖ ≤ ‖x‖ + 1 := by
  have ht := lipschitzWith_one_norm.dist_le_mul y x
  rw [Real.dist_eq, NNReal.coe_one, one_mul] at ht
  obtain ⟨hl, hu⟩ := abs_le.mp (ht.trans (mem_closedBall.mp hy))
  exact ⟨by linarith, by linarith⟩

/-- Equality beyond a ball gives equality of germs at all sufficiently remote points. -/
theorem eventually_nhds_eq_of_exterior {F : Type*} {u v : E → F} (h : u =ᶠ[∞₄] v) :
    ∀ᶠ x in ∞₄, u =ᶠ[𝓝 x] v := by
  obtain ⟨S, hS⟩ := eventually_on_exterior h
  filter_upwards [tendsto_comap.eventually (eventually_gt_atTop S)] with x hx
  exact Filter.Eventually.mono ((isOpen_lt continuous_const continuous_norm).mem_nhds hx)
    (fun y hy => hS y hy)

/-- The part of a function inside a compact set contributes zero to remote unit tests. -/
theorem ShellDistributionDecay.congr_exterior {μ : Measure E} {u v : E → ℝ} {k : ℕ}
    (h : ShellDistributionDecay μ norm u k) (he : u =ᶠ[∞₄] v) :
    ShellDistributionDecay μ norm v k := by
  obtain ⟨K, hK, a, ha, S, hS⟩ := h
  obtain ⟨R, hR⟩ := eventually_on_exterior he
  refine ⟨K, hK, a, ha, max S (R + 1), ?_⟩
  intro x hx ψ hψ hs B hj
  have heq : (fun y => ψ y * v y) = (fun y => ψ y * u y) := by
    funext y
    by_cases hy : y ∈ support ψ
    · rw [hR y (by linarith only [(radius_in_unit_test_ball (hs hy)).1,
        (le_max_right S (R + 1)).trans_lt hx])]
    · simp [notMem_support.mp hy]
  rw [heq]
  exact hS x ((le_max_left ..).trans_lt hx) ψ hψ hs B hj

/-- Weighted absolute integrability on a remote exterior directly controls order-zero tests. -/
theorem WeightedShell.distribution {μ : Measure E} {u : E → ℝ} (h : WeightedShell μ u) :
    ShellDistributionDecay μ norm u 0 := by
  obtain ⟨b, hb, u', he, hi⟩ := h.exists_global_representative
  exact (shellDistributionDecay_of_weight lipschitzWith_one_norm hb hi).congr_exterior he

/-- Smoothness on the exterior is included for classical distribution derivatives and
integral additivity; no condition concerns the extension over the excluded compact core. -/
structure ExteriorDistribution (μ : Measure E) (u : E → ℝ) (k : ℕ) : Prop where
  smooth : ∀ᶠ x in ∞₄, ContDiffAt ℝ ∞ u x
  decay : ShellDistributionDecay μ norm u k

namespace ExteriorDistribution

variable {μ : Measure E} {u v : E → ℝ} {k : ℕ}

theorem congr (hu : ExteriorDistribution μ u k) (he : u =ᶠ[∞₄] v) :
    ExteriorDistribution μ v k :=
  ⟨(hu.smooth.and (eventually_nhds_eq_of_exterior he)).mono
    (fun _ h => h.1.congr_of_eventuallyEq h.2.symm), hu.decay.congr_exterior he⟩

theorem of_weighted (h : WeightedShell μ u) (hs : ∀ᶠ x in ∞₄, ContDiffAt ℝ ∞ u x) :
    ExteriorDistribution μ u 0 := ⟨hs, h.distribution⟩

theorem weaken (hu : ExteriorDistribution μ u k) {l : ℕ} (hkl : k ≤ l) :
    ExteriorDistribution μ u l := by
  obtain ⟨K, hK, a, ha, S, hS⟩ := hu.decay
  refine ⟨hu.smooth, K, hK, a, ha, S, ?_⟩
  intro x hx ψ hψ hs B hj
  exact hS x hx ψ hψ hs B (fun j hj' => hj j (hj'.trans hkl))

theorem zero (μ : Measure E) (k : ℕ) : ExteriorDistribution μ (fun _ => 0) k := by
  refine ⟨.of_forall fun _ => contDiffAt_const, 1, one_pos, 1, one_pos, 0, ?_⟩
  intro x _ ψ _ _ K h
  have hK := (norm_nonneg _).trans (h 0 (Nat.zero_le _) x)
  simp only [mul_zero, integral_zero, abs_zero, mul_one]
  exact mul_nonneg hK (Real.exp_pos _).le

theorem add [IsFiniteMeasureOnCompacts μ]
    (hu : ExteriorDistribution μ u k) (hv : ExteriorDistribution μ v k) :
    ExteriorDistribution μ (fun x => u x + v x) k := by
  obtain ⟨C, hC, a, ha, S, hS⟩ := hu.decay
  obtain ⟨D, hD, b, hb, T, hT⟩ := hv.decay
  obtain ⟨R, hR⟩ := eventually_on_exterior (hu.smooth.and hv.smooth)
  refine ⟨(hu.smooth.and hv.smooth).mono (fun _ h => h.1.add h.2),
    C + D, add_pos hC hD, min a b, lt_min ha hb, max (max S T) (R + 1), ?_⟩
  intro x hx ψ hψ hs K hjet
  have hST := (le_max_left (max S T) (R + 1)).trans_lt hx
  have h₁ := hS x ((le_max_left ..).trans_lt hST) ψ hψ hs K hjet
  have h₂ := hT x ((le_max_right ..).trans_lt hST) ψ hψ hs K hjet
  have hsm {y} (hy : y ∈ closedBall x 1) : ContDiffAt ℝ ∞ u y ∧ ContDiffAt ℝ ∞ v y :=
    hR y (by linarith only [(radius_in_unit_test_ball hy).1,
      (le_max_right (max S T) (R + 1)).trans_lt hx])
  have hIu := integrable_mul_of_continuousOn_ball (μ := μ) hψ.continuous.continuousOn
    (fun y hy => (hsm hy).1.continuousAt.continuousWithinAt) hs
  have hIv := integrable_mul_of_continuousOn_ball (μ := μ) hψ.continuous.continuousOn
    (fun y hy => (hsm hy).2.continuousAt.continuousWithinAt) hs
  simp_rw [mul_add]
  rw [integral_add hIu hIv]
  apply (abs_add_le _ _).trans
  have hK := (norm_nonneg _).trans (hjet 0 (Nat.zero_le _) x)
  calc
    _ ≤ K * C * Real.exp (-a * ‖x‖) + K * D * Real.exp (-b * ‖x‖) := add_le_add h₁ h₂
    _ ≤ K * C * Real.exp (-(min a b) * ‖x‖) + K * D * Real.exp (-(min a b) * ‖x‖) := by
      gcongr
      · exact min_le_left ..
      · exact min_le_right ..
    _ = _ := by ring

theorem neg (hu : ExteriorDistribution μ u k) : ExteriorDistribution μ (fun x => -u x) k := by
  obtain ⟨C, hC, a, ha, S, hS⟩ := hu.decay
  refine ⟨hu.smooth.mono (fun _ h => h.neg), C, hC, a, ha, S, ?_⟩
  intro x hx ψ hψ hs K hjet
  simpa only [mul_neg, integral_neg, abs_neg] using hS x hx ψ hψ hs K hjet

theorem sub [IsFiniteMeasureOnCompacts μ] (hu : ExteriorDistribution μ u k)
    (hv : ExteriorDistribution μ v k) : ExteriorDistribution μ (fun x => u x - v x) k := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

theorem sum [IsFiniteMeasureOnCompacts μ] {ι : Type*} (I : Finset ι) (F : ι → E → ℝ)
    (hF : ∀ i ∈ I, ExteriorDistribution μ (F i) k) :
    ExteriorDistribution μ (fun x => ∑ i ∈ I, F i x) k := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using zero μ k
  | @insert i I hi ih =>
    simpa [Finset.sum_insert hi] using (hF i (Finset.mem_insert_self ..)).add
      (ih (fun j hj => hF j (Finset.mem_insert_of_mem hj)))

theorem directional [μ.IsAddHaarMeasure] (hu : ExteriorDistribution μ u k) (w : E) :
    ExteriorDistribution μ (fun x => fderiv ℝ u x w) (k + 1) := by
  obtain ⟨S, hS⟩ := eventually_on_exterior hu.smooth
  exact ⟨hu.smooth.mono (fun _ h => (h.fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const),
    hu.decay.directional lipschitzWith_one_norm hS w⟩

/-- Regular coefficient jets turn a fixed finite-order weak bound into decay of all
Cartesian jets, by the translated unit tests and exterior interpolation. -/
theorem shellJets [μ.IsAddHaarMeasure] (hu : ExteriorDistribution μ u k)
    (hp : PolynomialJetGrowth u) : ShellJetDecay u := by
  obtain ⟨S, hS⟩ := eventually_on_exterior hu.smooth
  obtain ⟨m, hm⟩ := hp 1
  obtain ⟨T, hT⟩ := eventually_on_exterior hm
  have hP x (hx : T < ‖x‖) : ‖fderiv ℝ u x‖ ≤ ‖x‖ ^ m := by
    simpa only [norm_iteratedFDeriv_one] using hT x hx 1 le_rfl
  have ht := tailExp_of_weakTestDecay μ (unitTest μ) norm u (unitTest_smooth μ).continuous
    (unitTest_nonneg μ) (integral_unitTest μ) lipschitzWith_one_norm
    (fun x hx => (hS x hx).differentiableAt (by simp)) hP hu.decay.weakTestDecay
  exact shellJetDecay_of_interpolation (S := S) ht (fun x hx => (hS x hx).contDiffWithinAt) hp

end ExteriorDistribution
end BryantBlueprint
