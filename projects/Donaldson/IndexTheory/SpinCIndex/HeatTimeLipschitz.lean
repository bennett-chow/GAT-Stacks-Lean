import IndexTheory.SpinCIndex.HeatTimeDerivative
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Uniform positive-time bounds for differences of the same heat series

One summable polynomial moment controls the time difference for every coefficient
family with the stated bound. In particular, the constant can be independent of
both points of an original-fiber kernel. No time-zero point evaluation is used.
-/

noncomputable section

namespace IndexTheory.SpinCIndex

variable {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A single original heat term has a uniform derivative bound on a half-line.
The bound uses the actual coefficient and one additional rate power. -/
theorem norm_sub_heatTerm_le
    (rate : ι → ℝ) (hrate : ∀ i, 0 ≤ rate i) (v : ι → F)
    (C : ℝ) (hC : 0 ≤ C) (m : ℕ)
    (hv : ∀ i, ‖v i‖ ≤ C * (rate i + 1) ^ m)
    {δ s t : ℝ} (hs : δ ≤ s) (ht : δ ≤ t) (i : ι) :
    ‖Real.exp (-s * rate i) • v i - Real.exp (-t * rate i) • v i‖ ≤
      (C * ((rate i + 1) ^ (m + 1) * Real.exp (-δ * rate i))) * ‖s - t‖ := by
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => Real.exp (-y * rate i) • v i)
      (Real.exp (-x * rate i) • ((-rate i) • v i)) x := by
    simpa only [Pi.neg_apply, id_eq, neg_one_mul, smul_smul] using
      (((hasDerivAt_id x).neg.mul_const (rate i)).exp.smul_const (v i))
  apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hd x).hasDerivWithinAt) _ (convex_Ici δ) ht hs
  intro x hx
  exact heat_smul_norm_le_majorant rate hrate
    (fun j (_ : ℝ) => (-rate j) • v j) id (Set.Ici δ) C hC (m + 1)
    (fun j _ _ => norm_rate_smul_le_polynomial rate hrate v C hC m hv j)
    (fun _ h => h) i x hx

variable [CompleteSpace F]

/-- A summable moment gives one time-Lipschitz constant for the original Banach
heat sum throughout every half-line bounded away from time zero. -/
theorem norm_sub_heatSeries_le
    (rate : ι → ℝ) (hrate : ∀ i, 0 ≤ rate i) (v : ι → F)
    (C : ℝ) (hC : 0 ≤ C) (m : ℕ)
    (hv : ∀ i, ‖v i‖ ≤ C * (rate i + 1) ^ m)
    {δ s t : ℝ} (hδ : 0 < δ) (hs : δ ≤ s) (ht : δ ≤ t)
    (hsum : Summable (fun i => Real.exp (-(δ / 2) * rate i))) :
    ‖(∑' i, Real.exp (-s * rate i) • v i) -
        (∑' i, Real.exp (-t * rate i) • v i)‖ ≤
      (∑' i, C * ((rate i + 1) ^ (m + 1) * Real.exp (-δ * rate i))) * ‖s - t‖ := by
  have hss := summable_norm_heat_smul_of_polynomial_bound rate hrate v C m hv
    (hδ.trans_le hs) (Real.summable_exp_neg_mul_of_le_time rate hrate
      (by linarith : δ / 2 ≤ s / 2) hsum)
  have hst := summable_norm_heat_smul_of_polynomial_bound rate hrate v C m hv
    (hδ.trans_le ht) (Real.summable_exp_neg_mul_of_le_time rate hrate
      (by linarith : δ / 2 ≤ t / 2) hsum)
  let a : ι → ℝ := fun i => C * ((rate i + 1) ^ (m + 1) * Real.exp (-δ * rate i))
  have ha : Summable a :=
    (Real.summable_one_add_pow_heat_of_halfTime rate hrate hδ hsum (m + 1)).mul_left C
  have hb (i : ι) :
      ‖Real.exp (-s * rate i) • v i - Real.exp (-t * rate i) • v i‖ ≤ a i * ‖s - t‖ :=
    norm_sub_heatTerm_le rate hrate v C hC m hv hs ht i
  have hn : Summable (fun i =>
      ‖Real.exp (-s * rate i) • v i - Real.exp (-t * rate i) • v i‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb (ha.mul_right _)
  rw [← hss.of_norm.tsum_sub hst.of_norm]
  calc
    _ ≤ ∑' i, ‖Real.exp (-s * rate i) • v i - Real.exp (-t * rate i) • v i‖ :=
      norm_tsum_le_tsum_norm hn
    _ ≤ ∑' i, a i * ‖s - t‖ :=
      Summable.tsum_le_tsum hb hn (ha.mul_right _)
    _ = _ := tsum_mul_right

end IndexTheory.SpinCIndex
