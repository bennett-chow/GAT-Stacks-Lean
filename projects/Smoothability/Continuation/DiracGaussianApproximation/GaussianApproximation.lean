import Continuation.DiracGaussianNormalization.Gaussian
import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Genuine four-dimensional heat-Gaussian approximation in the original Euclidean measure. -/
noncomputable section
open Filter MeasureTheory Bornology
open scoped Topology
namespace GaussianFourier
local notation "V" => EuclideanSpace ℝ (Fin 4)
private local instance modelBorel : MeasurableSpace V := borel V
private local instance modelBorelSpace : BorelSpace V := ⟨rfl⟩

private theorem heatGaussian4_decay :
    Tendsto (fun v : V => ‖v‖ ^ Module.finrank ℝ V *
      ((4 * Real.pi) ^ (-2 : ℝ) * Real.exp (-‖v‖ ^ 2 / 4)))
      (cobounded V) (𝓝 0) := by
  have hnorm : Tendsto (fun v : V => ‖v‖ ^ 2) (cobounded V) atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp tendsto_norm_cobounded_atTop
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (1 / 4)
    (by norm_num)).comp hnorm).const_mul ((4 * Real.pi) ^ (-2 : ℝ))
  convert h using 1
  · ext v
    simp only [finrank_euclideanSpace, Fintype.card_fin, Function.comp_apply, Real.rpow_two]
    have he : -‖v‖ ^ 2 / 4 = -(1 / 4 : ℝ) * ‖v‖ ^ 2 := by ring
    rw [he]
    ring
  · simp

private theorem heatGaussian4_mass :
    ∫ v : V, (4 * Real.pi) ^ (-2 : ℝ) * Real.exp (-‖v‖ ^ 2 / 4) = 1 := by
  have h := integral_heat_gaussian (E := V) (t := 1) (by norm_num)
  norm_num only [finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat,
    neg_div, mul_one, show (4 : ℝ) / 2 = 2 by norm_num] at h
  simpa only [neg_div] using h

private theorem heatGaussian4_scale {t : ℝ} (ht : 0 < t) (v : V) :
    (Real.sqrt t)⁻¹ ^ 4 * ((4 * Real.pi) ^ (-2 : ℝ) *
      Real.exp (-‖(Real.sqrt t)⁻¹ • v‖ ^ 2 / 4)) =
      (4 * Real.pi * t) ^ (-2 : ℝ) * Real.exp (-‖v‖ ^ 2 / (4 * t)) := by
  have hc : (Real.sqrt t)⁻¹ ^ 4 * (4 * Real.pi) ^ (-2 : ℝ) =
      (4 * Real.pi * t) ^ (-2 : ℝ) := by
    rw [Real.rpow_neg (by positivity : 0 ≤ 4 * Real.pi), Real.rpow_two,
      Real.rpow_neg (by positivity : 0 ≤ 4 * Real.pi * t), Real.rpow_two]
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, inv_pow, Real.sq_sqrt ht.le]
    simp only [mul_pow, mul_inv_rev, inv_pow]
  have he : -‖(Real.sqrt t)⁻¹ • v‖ ^ 2 / 4 = -‖v‖ ^ 2 / (4 * t) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg t)),
      mul_pow, inv_pow, Real.sq_sqrt ht.le]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [he, ← mul_assoc, hc]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Exact mass-one Gaussian dilations recover the original value at the origin. -/
theorem tendsto_integral_heatGaussian4_dilation {g : V → E}
    (hg : Integrable g) (hc : ContinuousAt g 0) :
    Tendsto (fun c : ℝ => ∫ v : V,
      (c ^ 4 * ((4 * Real.pi) ^ (-2 : ℝ) *
        Real.exp (-‖c • v‖ ^ 2 / 4))) • g v) atTop (𝓝 (g 0)) := by
  simpa using tendsto_integral_comp_smul_smul_of_integrable
    (φ := fun v : V => (4 * Real.pi) ^ (-2 : ℝ) * Real.exp (-‖v‖ ^ 2 / 4))
    (fun v => by positivity) heatGaussian4_mass heatGaussian4_decay hg hc

/-- The standard four-dimensional heat Gaussian tends to the point evaluation at zero. -/
theorem tendsto_integral_heatGaussian4 {g : V → E}
    (hg : Integrable g) (hc : ContinuousAt g 0) :
    Tendsto (fun t : ℝ => ∫ v : V,
      ((4 * Real.pi * t) ^ (-2 : ℝ) * Real.exp (-‖v‖ ^ 2 / (4 * t))) • g v)
      (𝓝[>] 0) (𝓝 (g 0)) := by
  have hs : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    · exact eventually_nhdsWithin_of_forall (fun t ht => Real.sqrt_pos.mpr ht)
  have hi := (tendsto_integral_heatGaussian4_dilation hg hc).comp
    (tendsto_inv_nhdsGT_zero.comp hs)
  apply hi.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  apply integral_congr_ae
  filter_upwards with v
  dsimp only [Function.comp_apply]
  rw [heatGaussian4_scale ht v]

end GaussianFourier
