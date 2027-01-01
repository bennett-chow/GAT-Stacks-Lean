/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.FiniteEnergyConvergence
import RicciFlow.Analysis.Sobolev.RelaxedSlopeCutoffConvergence
import RicciFlow.Analysis.Sobolev.RelaxedSlopeAmplitudeApproximation

/-!
# Simultaneous compact bounded finite-energy approximation

Actual amplitude truncations followed by expanding compact Lipschitz cutoffs
approximate every finite-energy L2 class in L2 and difference energy. The output
representatives have actual compact support and pointwise bounds, and their
canonical slopes converge strongly. No finite total measure or quadraticity is
assumed; these approximants are not claimed to be Lipschitz.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [ProperSpace X]
  [MeasurableSpace X] [BorelSpace X]

theorem exists_compact_bounded_finiteEnergy_approximation (o : X) {μ : Measure X}
    (u : Lp ℝ 2 μ) (hu : cheegerEnergy μ u ≠ ∞) :
    ∃ (f : ℕ → X → ℝ) (_ : ∀ n, HasCompactSupport (f n))
      (hf : ∀ n, MemLp (f n) 2 μ)
      (hfin : ∀ n, cheegerEnergy μ ((hf n).toLp (f n)) ≠ ∞),
      (∀ n x, |f n x| ≤ (n : ℝ) + 1) ∧
      Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 u) ∧
      Tendsto (fun n => cheegerEnergy μ ((hf n).toLp (f n) - u)) atTop (𝓝 0) ∧
      Tendsto (fun n => minimalRelaxedSlope ((hf n).toLp (f n)) (hfin n)) atTop
        (𝓝 (minimalRelaxedSlope u hu)) := by
  let : Nonempty X := ⟨o⟩
  obtain ⟨w, hw, hwb, hwlim, hwenergy, _⟩ := exists_bounded_finiteEnergy_approximation u hu
  obtain ⟨χ, hχLip, hχc, hχ01, hχone⟩ := Metric.exists_compact_lipschitz_cutoff_sequence o
  have hχnorm (n : ℕ) : ‖χ n‖ ≤ (1 : ℝ≥0) := by
    apply (BoundedContinuousFunction.norm_le (by norm_num)).mpr
    intro x
    change |χ n x| ≤ 1
    rw [abs_of_nonneg (hχ01 n x).1]
    exact (hχ01 n x).2
  have hχLip1 (n : ℕ) : LipschitzWith 1 (χ n) :=
    (hχLip n).weaken (inv_le_one_of_one_le₀ (by exact le_add_of_nonneg_left (by positivity)))
  have hχlim : ∀ᵐ x ∂μ, Tendsto (fun n => χ n x) atTop (𝓝 1) := by
    apply Eventually.of_forall
    intro x
    apply tendsto_const_nhds.congr'
    obtain ⟨N, hN⟩ := exists_nat_ge (dist x o)
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (hχone n x (hN.trans (by exact_mod_cast hn))).symm
  let ψ : ℕ → X →ᵇ ℝ := fun n => χ n - 1
  have hψLip (n : ℕ) : LipschitzWith ((n + 1 : ℝ≥0)⁻¹) (ψ n) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      simpa only [ψ, BoundedContinuousFunction.sub_apply,
        BoundedContinuousFunction.coe_one, Pi.one_apply, dist_sub_right]
        using (hχLip n).dist_le_mul x y
  have hψnorm (n : ℕ) : ‖ψ n‖ ≤ (1 : ℝ≥0) := by
    apply (BoundedContinuousFunction.norm_le (by norm_num)).mpr
    intro x
    change |χ n x - 1| ≤ 1
    exact abs_le.mpr ⟨by linarith [(hχ01 n x).1], by linarith [(hχ01 n x).2]⟩
  have hKlim : Tendsto (fun n : ℕ => (((n + 1 : ℝ≥0)⁻¹) : ℝ)) atTop (𝓝 0) := by
    simpa only [NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, one_div]
      using (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  have hψlim : ∀ᵐ x ∂μ, Tendsto (fun n => ψ n x) atTop (𝓝 0) := by
    filter_upwards [hχlim] with x hx
    simpa only [ψ, BoundedContinuousFunction.sub_apply,
      BoundedContinuousFunction.coe_one, Pi.one_apply, sub_self] using hx.sub_const 1
  have htail := cheegerEnergy_mulL2_tendsto_zero u hu ψ
    (fun n => (n + 1 : ℝ≥0)⁻¹) hψLip hψnorm hKlim hψlim
  have hdiff (n : ℕ) : (ψ n).mulL2 μ u = (χ n).mulL2 μ u - u := by
    apply Lp.ext
    filter_upwards [BoundedContinuousFunction.coeFn_mulL2 (ψ n) μ u,
      BoundedContinuousFunction.coeFn_mulL2 (χ n) μ u,
      Lp.coeFn_sub ((χ n).mulL2 μ u) u] with x hx hy hz
    rw [hx, hz, Pi.sub_apply, hy]
    change (χ n x - 1) * u x = χ n x * u x - u x
    ring
  have hdiffLim : Tendsto (fun n => w n - u) atTop (𝓝 0) := by
    simpa only [sub_self] using hwlim.sub_const u
  have hprodE := tendsto_cheegerEnergy_lipschitz_mul_zero (fun n => w n - u)
    (fun n => cheegerEnergy_sub_ne_top (hw n) hu) hdiffLim hwenergy χ hχnorm hχLip1
  have hprodFin (n : ℕ) : cheegerEnergy μ ((χ n).mulL2 μ (w n - u)) ≠ ∞ :=
    cheegerEnergy_lipschitz_mul_ne_top _ _ (cheegerEnergy_sub_ne_top (hw n) hu)
      (χ n) (hχLip n) (BoundedContinuousFunction.coeFn_mulL2 (χ n) μ (w n - u))
  have htailFin (n : ℕ) : cheegerEnergy μ ((ψ n).mulL2 μ u) ≠ ∞ :=
    cheegerEnergy_lipschitz_mul_ne_top _ _ hu (ψ n) (hψLip n)
      (BoundedContinuousFunction.coeFn_mulL2 (ψ n) μ u)
  have hsumE := tendsto_cheegerEnergy_add_zero _ _ hprodFin htailFin hprodE htail
  have hsum (n : ℕ) : (χ n).mulL2 μ (w n - u) + (ψ n).mulL2 μ u =
      (χ n).mulL2 μ (w n) - u := by rw [map_sub, hdiff]; abel
  have hE : Tendsto (fun n => cheegerEnergy μ ((χ n).mulL2 μ (w n) - u))
      atTop (𝓝 0) := by simpa only [hsum] using hsumE
  have hprodLim : Tendsto (fun n => (χ n).mulL2 μ (w n)) atTop (𝓝 u) := by
    have hfixed := BoundedContinuousFunction.tendsto_mulL2_of_pointwise_one χ hχ01 hχlim u
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun n => norm_nonneg _)
      (fun n => (norm_sub_le_norm_sub_add_norm_sub _ ((χ n).mulL2 μ u) _).trans ?_)
      ((tendsto_iff_norm_sub_tendsto_zero.mp hwlim).add
        (tendsto_iff_norm_sub_tendsto_zero.mp hfixed) |>.trans (by simp))
    rw [← map_sub]
    exact add_le_add
      (((χ n).mulL2 μ).le_opNorm _ |>.trans
        (mul_le_mul_of_nonneg_right ((BoundedContinuousFunction.norm_mulL2_le _ _).trans
          (hχnorm n)) (norm_nonneg _)) |>.trans_eq (one_mul _)) le_rfl
  let c (n : ℕ) (t : ℝ) := max (-((n : ℝ) + 1)) (min ((n : ℝ) + 1) t)
  have hcEq (n : ℕ) : (fun x => c n (w n x)) =ᵐ[μ] w n := by
    filter_upwards [hwb n] with x hx
    simp only [c, min_eq_right (abs_le.mp hx).2, max_eq_right (abs_le.mp hx).1]
  let f (n : ℕ) (x : X) := χ n x * c n (w n x)
  have hfe (n : ℕ) : f n =ᵐ[μ] (χ n).mulL2 μ (w n) := by
    filter_upwards [hcEq n, BoundedContinuousFunction.coeFn_mulL2 (χ n) μ (w n)] with x hx hy
    change χ n x * c n (w n x) = _
    rw [hx, hy]
  have hf (n : ℕ) : MemLp (f n) 2 μ := (memLp_congr_ae (hfe n)).mpr (Lp.memLp ((χ n).mulL2 μ (w n)))
  have he (n : ℕ) : (hf n).toLp (f n) = (χ n).mulL2 μ (w n) := by
    apply Lp.ext
    exact (hf n).coeFn_toLp.trans (hfe n)
  have hfin (n : ℕ) : cheegerEnergy μ ((hf n).toLp (f n)) ≠ ∞ := by
    rw [he]
    exact cheegerEnergy_lipschitz_mul_ne_top _ _ (hw n) (χ n) (hχLip n)
      (BoundedContinuousFunction.coeFn_mulL2 (χ n) μ (w n))
  have henergy : Tendsto (fun n => cheegerEnergy μ ((hf n).toLp (f n) - u))
      atTop (𝓝 0) := by simpa only [he] using hE
  refine ⟨f, fun n => (hχc n).mul_right, hf, hfin, ?_, ?_, henergy,
    tendsto_minimalRelaxedSlope_of_energy_sub_tendsto_zero _ u hfin hu henergy⟩
  · intro n x
    have hc : |c n (w n x)| ≤ (n : ℝ) + 1 :=
      abs_le.mpr ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
        (min_le_left _ _)⟩
    change |χ n x * c n (w n x)| ≤ _
    rw [abs_mul, abs_of_nonneg (hχ01 n x).1]
    exact (mul_le_mul_of_nonneg_right (hχ01 n x).2 (abs_nonneg _)).trans
      (by simpa only [one_mul] using hc)
  · simpa only [he] using hprodLim

end MeasureTheory
