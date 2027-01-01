/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.VitaliLayer
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Dyadic aggregation of local harmonic-chart estimates

On each layer the balls of radius R/48 are disjoint and their sixfold
enlargements admit the local estimate. The gap between the sublevel
exponent 2p and curvature moment exponent 2q makes the sum converge.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology Manifold ContDiff
namespace DifferentialGeometry.RegularityScale

private def dyadic (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ j

private theorem dyadic_pos (j : ℕ) : 0 < dyadic j := by dsimp [dyadic]; positivity

private theorem dyadic_le_one (j : ℕ) : dyadic j ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

private theorem scaled_layer_factor {q p : ℝ} (j : ℕ) :
    ENNReal.ofReal ((dyadic j / 8) ^ (-(2*q))) * ENNReal.ofReal ((dyadic j) ^ (2*p)) =
      ENNReal.ofReal ((8 : ℝ) ^ (2*q)) * (ENNReal.ofReal ((1/2 : ℝ) ^ (2*(p-q)))) ^ j := by
  have hR := (dyadic_pos j).le
  have he : (dyadic j) ^ (2*(p-q)) = ((1/2 : ℝ) ^ (2*(p-q))) ^ j := by
    rw [dyadic, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 1/2),
      ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2)]
    ring_nf
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
    ← ENNReal.ofReal_pow (Real.rpow_nonneg (by norm_num) _) j,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
  congr 1
  rw [Real.div_rpow hR (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 8), div_inv_eq_mul,
    mul_right_comm, ← Real.rpow_add (dyadic_pos j), ← he]
  rw [show -(2 * q) + 2 * p = 2 * (p-q) by ring, mul_comm]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Equations (7.17)–(7.19) in measure form. The local estimate is used
only on balls where the harmonic radius is more than twice their radius. -/
theorem measure_le_of_tube_and_local_energy (g : SmoothRiemannianMetric I M) (μ ν : Measure M)
    (U : Set M) {ρ : M → ℝ≥0∞} {p q : ℝ} (hq : 0 < q) (hqp : q < p)
    (C D A : ℝ≥0∞) (hA : A ≠ ⊤) (hν : ν ≪ μ)
    (hdbl : ∀ x ∈ U, ∀ a : ℝ, 0 < a → a ≤ 1 / 48 →
      μ (riemannianBallOf g x (6 * a)) ≤ D * μ (riemannianBallOf g x a))
    (hlocal : ∀ x ∈ U, ∀ t : ℝ, 0 < t → t ≤ 1 / 8 → ENNReal.ofReal (2 * t) < ρ x →
      ν (riemannianBallOf g x t) ≤ C * ENNReal.ofReal (t ^ (-(2*q))) * μ (riemannianBallOf g x t))
    (hT : ∀ r : ℝ, 0 < r → r ≤ 1 → μ (riemannianTube g r (U ∩ {x | ρ x ≤ ENNReal.ofReal r})) ≤
      A * ENNReal.ofReal (r ^ (2*p))) :
    ν U ≤ C * D * ENNReal.ofReal ((8 : ℝ) ^ (2*q)) *
      (μ (riemannianTube g 1 U) + A * (1 - ENNReal.ofReal ((1/2 : ℝ) ^ (2*(p-q))))⁻¹) := by
  let Z := U ∩ {x | ρ x = 0}
  let B := U ∩ {x | 1 < ρ x}
  let S (j : ℕ) := U ∩ {x | ENNReal.ofReal (dyadic j / 2) < ρ x ∧ ρ x ≤ ENNReal.ofReal (dyadic j)}
  let θ := ENNReal.ofReal ((1/2 : ℝ) ^ (2*(p-q)))
  let K := C * D * ENNReal.ofReal ((8 : ℝ) ^ (2*q))
  have hZ : ν Z = 0 := by
    apply hν
    apply nonpos_iff_eq_zero.mp
    have hbound (j : ℕ) : μ Z ≤ A * ENNReal.ofReal ((dyadic j) ^ (2*p)) := by
      apply (measure_mono ?_).trans (hT _ (dyadic_pos j) (dyadic_le_one j))
      intro x hx
      have hx0 : ρ x = 0 := hx.2
      refine ⟨x, ⟨hx.1, show ρ x ≤ _ from hx0.trans_le zero_le⟩, ?_⟩
      change riemannianEDistOf g x x < ENNReal.ofReal _
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.mpr (dyadic_pos j)
    have hR : Tendsto dyadic atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hp : 0 < 2*p := by linarith
    have ht := (Real.continuous_rpow_const hp.le).continuousAt.tendsto.comp hR
    have hf := (ENNReal.continuous_const_mul hA).continuousAt.tendsto.comp
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht)
    simp only [Real.zero_rpow hp.ne', ENNReal.ofReal_zero, mul_zero] at hf
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds hf hbound
  have hB : ν B ≤ K * μ (riemannianTube g 1 U) := by
    have hb (x : M) (hx : x ∈ B) : ENNReal.ofReal (1 / 2) < ρ x := by
      exact (by norm_num : ENNReal.ofReal (1 / 2) ≤ 1).trans_lt hx.2
    have h := measure_le_of_radius_local_energy g μ ν U B (riemannianTube g 1 U)
      inter_subset_left (R := 1)
      zero_lt_one le_rfl C D hb (fun x hx y hy => ⟨x, hx.1,
        riemannianBallOf_mono g x (by norm_num : (1:ℝ)/48 ≤ 1) hy⟩) hdbl hlocal
    have he : ((1:ℝ)/8) ^ (-(2*q)) = (8:ℝ) ^ (2*q) := by
      rw [one_div, Real.rpow_neg_eq_inv_rpow, inv_inv]
    simpa only [K, he] using h
  have hS (j : ℕ) : ν (S j) ≤ (K * A) * θ ^ j := by
    let T := riemannianTube g (dyadic j) (U ∩ {x | ρ x ≤ ENNReal.ofReal (dyadic j)})
    have hv := hT (dyadic j) (dyadic_pos j) (dyadic_le_one j)
    have hl := measure_le_of_radius_local_energy g μ ν U (S j) T inter_subset_left (dyadic_pos j)
      (dyadic_le_one j) C D (fun _ hx => hx.2.1) (fun x hx y hy => ⟨x, ⟨hx.1, hx.2.2⟩,
        riemannianBallOf_mono g x (by linarith [dyadic_pos j] : dyadic j / 48 ≤ dyadic j) hy⟩)
      hdbl hlocal
    apply hl.trans ((mul_le_mul' le_rfl hv).trans_eq ?_)
    calc
      _ = (C * D * A) * (ENNReal.ofReal ((dyadic j / 8) ^ (-(2*q))) *
          ENNReal.ofReal ((dyadic j) ^ (2*p))) := by ring
      _ = _ := by rw [scaled_layer_factor]; dsimp [K, θ]; ring
  have hcov : U ⊆ Z ∪ B ∪ ⋃ j, S j := by
    intro x hx
    by_cases h0 : ρ x = 0
    · exact Or.inl (Or.inl ⟨hx, h0⟩)
    by_cases ht : 1 < ρ x
    · exact Or.inl (Or.inr ⟨hx, ht⟩)
    have h1 := le_of_not_gt ht
    have hf : ρ x ≠ ⊤ := h1.trans_lt (by norm_num) |>.ne
    have hp : 0 < (ρ x).toReal := ENNReal.toReal_pos h0 hf
    have hu : (ρ x).toReal ≤ 1 := by simpa using ENNReal.toReal_mono (by simp) h1
    obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near_of_lt_one hp hu (by norm_num : (0:ℝ)<1/2)
      (by norm_num)
    refine Or.inr (mem_iUnion.mpr ⟨j, show x ∈ S j from ⟨hx, ?_, ?_⟩⟩)
    · rw [← ENNReal.ofReal_toReal hf]
      apply (ENNReal.ofReal_lt_ofReal_iff hp).mpr
      simpa only [dyadic, pow_succ, div_eq_mul_inv, one_div, one_mul] using hj
    · rw [← ENNReal.ofReal_toReal hf]
      exact ENNReal.ofReal_le_ofReal hj'
  calc
    ν U ≤ ν (Z ∪ B) + ν (⋃ j, S j) := (measure_mono hcov).trans (measure_union_le _ _)
    _ ≤ (ν Z + ν B) + ∑' j, ν (S j) := add_le_add (measure_union_le _ _) (measure_iUnion_le _)
    _ ≤ (0 + K * μ (riemannianTube g 1 U)) + ∑' j, (K * A) * θ ^ j :=
      add_le_add (add_le_add hZ.le hB) (ENNReal.tsum_le_tsum hS)
    _ = _ := by rw [zero_add, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]; dsimp [K, θ]; ring

end DifferentialGeometry.RegularityScale
