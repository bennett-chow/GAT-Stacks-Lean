/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.MeasureTheory.Integral.ScalarAbsoluteConvergence
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.MeasureTheory.WeakMovingBalls

/-! Localization of strong scalar L2 convergence to actual source distance
sublevels. The approximation maps control the discrepancy of radii; weak
convergence of the measures weighted by scalar squares supplies the second
moments. Applying this to a constant shift also recovers first moments.
Only the limiting sphere must be null, and source spheres may carry mass. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal BoundedContinuousFunction
namespace RicciFlow.Analysis.Estimates

private theorem tendsto_mass_on_distance_sublevel
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (ρ : ∀ n, FiniteMeasure (X n)) (F : ∀ n, X n → Y)
    (hF : ∀ n, Measurable (F n)) (η : FiniteMeasure Y)
    (hη : Tendsto (fun n => (ρ n).map (F n)) atTop (𝓝 η))
    (z : Y) (d : ∀ n, X n → ℝ) (δ : ℕ → ℝ)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hd : ∀ n x, |d n x - dist (F n x) z| ≤ δ n)
    (r : ℝ) (hs : (η : Measure Y) (sphere z r) = 0) :
    Tendsto (fun n => ρ n {x | d n x < r}) atTop (𝓝 (η (ball z r))) := by
  have hlo := FiniteMeasure.tendsto_ball_of_sphere_null hη
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => z) atTop (𝓝 z))
    (show Tendsto (fun n => r - δ n) atTop (𝓝 r) by simpa using tendsto_const_nhds.sub hδ) hs
  have hhi := FiniteMeasure.tendsto_ball_of_sphere_null hη
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => z) atTop (𝓝 z))
    (show Tendsto (fun n => r + δ n) atTop (𝓝 r) by simpa using tendsto_const_nhds.add hδ) hs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi
  · intro n
    dsimp only
    rw [FiniteMeasure.map_apply _ (hF n) isOpen_ball.measurableSet]
    apply (ρ n).apply_mono
    intro x hx
    have hx' : dist (F n x) z < r - δ n := hx
    have hh := (abs_le.mp (hd n x)).2
    change d n x < r
    linarith
  · intro n
    dsimp only
    rw [FiniteMeasure.map_apply _ (hF n) isOpen_ball.measurableSet]
    apply (ρ n).apply_mono
    intro x hx
    have hh := (abs_le.mp (hd n x)).1
    change dist (F n x) z < r + δ n
    have hx' : d n x < r := hx
    linarith

/-- Strong scalar L2 convergence localizes to actual distance sublevels whose
radii agree asymptotically with distance through the approximation maps.
The limiting sphere is required to be null; source spheres may carry mass. -/
theorem tendsto_scalar_sq_integral_on_distance_sublevel
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (σ : ∀ n, FiniteMeasure (X n)) (F : ∀ n, X n → Y)
    (hF : ∀ n, Measurable (F n)) (ν : FiniteMeasure Y) [(ν : Measure Y).WeaklyRegular]
    (hweak : Tendsto (fun n => (σ n).map (F n)) atTop (𝓝 ν))
    (v : ∀ n, X n → ℝ) (u : Y → ℝ)
    (hvm : ∀ n, Measurable (v n)) (hum : Measurable u)
    (hv : ∀ n, MemLp (v n) 2 (σ n : Measure (X n))) (hu : MemLp u 2 (ν : Measure Y))
    (hpair : ∀ ψ : Y →ᵇ ℝ,
      Tendsto (fun n => ∫ x, v n x * ψ (F n x) ∂(σ n : Measure (X n))) atTop
        (𝓝 (∫ y, u y * ψ y ∂(ν : Measure Y))))
    (hnorm : Tendsto (fun n => ∫ x, v n x ^ 2 ∂(σ n : Measure (X n))) atTop
      (𝓝 (∫ y, u y ^ 2 ∂(ν : Measure Y))))
    (z : Y) (d : ∀ n, X n → ℝ) (hdm : ∀ n, Measurable (d n))
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hd : ∀ n x, |d n x - dist (F n x) z| ≤ δ n)
    (r : ℝ) (hs : (ν : Measure Y) (sphere z r) = 0) :
    Tendsto (fun n => ∫ x in {x | d n x < r}, v n x ^ 2 ∂(σ n : Measure (X n)))
      atTop (𝓝 (∫ y in ball z r, u y ^ 2 ∂(ν : Measure Y))) := by
  let ρ (n : ℕ) : FiniteMeasure (X n) :=
    ⟨(σ n : Measure (X n)).withDensity (fun x => ENNReal.ofReal (v n x ^ 2)),
      isFiniteMeasure_withDensity ((lintegral_ofReal_ne_top_iff_integrable
        (hv n).integrable_sq.aestronglyMeasurable (Eventually.of_forall fun x => sq_nonneg _)).mpr
          (hv n).integrable_sq)⟩
  let η : FiniteMeasure Y :=
    ⟨(ν : Measure Y).withDensity (fun y => ENNReal.ofReal (u y ^ 2)),
      isFiniteMeasure_withDensity ((lintegral_ofReal_ne_top_iff_integrable
        hu.integrable_sq.aestronglyMeasurable (Eventually.of_forall fun y => sq_nonneg _)).mpr
          hu.integrable_sq)⟩
  have hη : Tendsto (fun n => (ρ n).map (F n)) atTop (𝓝 η) := by
    apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro ψ
    have hi := (FiniteMeasure.tendsto_integral_mul_mul_test_of_weak_and_norm σ F hF hweak
      v v u u hv hv hu hu hpair hpair hnorm hnorm ψ).2
    have hsrc (n : ℕ) : (∫ y, ψ y ∂((ρ n).map (F n) : Measure Y)) =
        ∫ x, v n x ^ 2 * ψ (F n x) ∂(σ n : Measure (X n)) := by
      rw [show (((ρ n).map (F n) : FiniteMeasure Y) : Measure Y) =
        (ρ n : Measure (X n)).map (F n) from rfl,
        integral_map (hF n).aemeasurable ψ.continuous.aestronglyMeasurable]
      change (∫ x, ψ (F n x) ∂(σ n : Measure (X n)).withDensity
        (fun x => ENNReal.ofReal (v n x ^ 2))) = _
      rw [integral_withDensity_eq_integral_toReal_smul
        ((hvm n).pow_const 2).ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
    have htgt : (∫ y, ψ y ∂(η : Measure Y)) =
        ∫ y, u y ^ 2 * ψ y ∂(ν : Measure Y) := by
      change (∫ y, ψ y ∂(ν : Measure Y).withDensity
        (fun y => ENNReal.ofReal (u y ^ 2))) = _
      rw [integral_withDensity_eq_integral_toReal_smul
        (hum.pow_const 2).ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
    simpa only [hsrc, htgt, pow_two] using hi
  have hsη : (η : Measure Y) (sphere z r) = 0 := withDensity_absolutelyContinuous _ _ hs
  have hmass := tendsto_mass_on_distance_sublevel ρ F hF η hη z d δ hδ hd r hsη
  have hmassR : Tendsto (fun n => (ρ n {x | d n x < r} : ℝ)) atTop
      (𝓝 (η (ball z r) : ℝ)) := (NNReal.continuous_coe.tendsto _).comp hmass
  have hsrc (n : ℕ) : (ρ n {x | d n x < r} : ℝ) =
      ∫ x in {x | d n x < r}, v n x ^ 2 ∂(σ n : Measure (X n)) := by
    rw [← ENNReal.coe_toReal, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    change (((σ n : Measure (X n)).withDensity
      (fun x => ENNReal.ofReal (v n x ^ 2))) {x | d n x < r}).toReal = _
    rw [withDensity_apply _ (measurableSet_lt (hdm n) measurable_const)]
    exact (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg _)
      (hv n).integrable_sq.restrict.aestronglyMeasurable).symm
  have htgt : (η (ball z r) : ℝ) = ∫ y in ball z r, u y ^ 2 ∂(ν : Measure Y) := by
    rw [← ENNReal.coe_toReal, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    change (((ν : Measure Y).withDensity
      (fun y => ENNReal.ofReal (u y ^ 2))) (ball z r)).toReal = _
    rw [withDensity_apply _ isOpen_ball.measurableSet]
    exact (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y => sq_nonneg _)
      hu.integrable_sq.restrict.aestronglyMeasurable).symm
  simpa only [hsrc, htgt] using hmassR


private theorem integral_sq_add_one_eq
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, (f x + 1) ^ 2 ∂μ) = (∫ x, f x ^ 2 ∂μ) + 2 * (∫ x, f x ∂μ) + ∫ _, (1 : ℝ) ∂μ := by
  have hi := hf.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have he : (fun x => (f x + 1) ^ 2) = (fun x => f x ^ 2 + 2 * f x + 1) := by
    funext x; ring
  have h1 : (∫ x, f x ^ 2 + 2 * f x + 1 ∂μ) =
      (∫ x, f x ^ 2 + 2 * f x ∂μ) + ∫ _, (1 : ℝ) ∂μ :=
    integral_add (hf.integrable_sq.add (hi.const_mul 2)) (integrable_const 1)
  have h2 : (∫ x, f x ^ 2 + 2 * f x ∂μ) =
      (∫ x, f x ^ 2 ∂μ) + ∫ x, 2 * f x ∂μ :=
    integral_add hf.integrable_sq (hi.const_mul 2)
  rw [he, h1, h2, integral_const_mul]

private theorem tendsto_integral_pullback_of_map
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (σ : ∀ n, FiniteMeasure (X n)) (F : ∀ n, X n → Y)
    (hF : ∀ n, Measurable (F n)) (ν : FiniteMeasure Y)
    (hweak : Tendsto (fun n => (σ n).map (F n)) atTop (𝓝 ν)) (ψ : Y →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, ψ (F n x) ∂(σ n : Measure (X n))) atTop
      (𝓝 (∫ y, ψ y ∂(ν : Measure Y))) := by
  have ht := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hweak ψ
  have hm (n : ℕ) : (∫ y, ψ y ∂((σ n).map (F n) : Measure Y)) =
      ∫ x, ψ (F n x) ∂(σ n : Measure (X n)) :=
    integral_map (hF n).aemeasurable ψ.continuous.aestronglyMeasurable
  simpa only [hm] using ht

private theorem integral_one_finiteMeasure
    {A : Type*} [MeasurableSpace A] (ξ : FiniteMeasure A) (S : Set A) :
      (∫ _ in S, (1 : ℝ) ∂(ξ : Measure A)) = (ξ S : ℝ) := by
  simp only [integral_const, Measure.restrict_apply_univ, smul_eq_mul, mul_one,
    Measure.real, ← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_toReal]

private theorem integral_sq_add_one_recover
    {A : Type*} [MeasurableSpace A] (ξ : FiniteMeasure A) (S : Set A)
      (f : A → ℝ) (hf : MemLp f 2 (ξ : Measure A)) :
      ((∫ x in S, (f x + 1) ^ 2 ∂(ξ : Measure A)) -
        (∫ x in S, f x ^ 2 ∂(ξ : Measure A)) - ∫ _ in S, (1 : ℝ) ∂(ξ : Measure A)) / 2 =
        ∫ x in S, f x ∂(ξ : Measure A) := by
  rw [integral_sq_add_one_eq (hf.restrict S)]
  ring

/-- Scalar first and second moments converge on the actual inner distance
sublevels of a strongly converging L2 family. -/
theorem tendsto_scalar_moments_on_distance_sublevel
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (σ : ∀ n, FiniteMeasure (X n)) (F : ∀ n, X n → Y)
    (hF : ∀ n, Measurable (F n)) (ν : FiniteMeasure Y) [(ν : Measure Y).WeaklyRegular]
    (hweak : Tendsto (fun n => (σ n).map (F n)) atTop (𝓝 ν))
    (v : ∀ n, X n → ℝ) (u : Y → ℝ)
    (hvm : ∀ n, Measurable (v n)) (hum : Measurable u)
    (hv : ∀ n, MemLp (v n) 2 (σ n : Measure (X n))) (hu : MemLp u 2 (ν : Measure Y))
    (hpair : ∀ ψ : Y →ᵇ ℝ,
      Tendsto (fun n => ∫ x, v n x * ψ (F n x) ∂(σ n : Measure (X n))) atTop
        (𝓝 (∫ y, u y * ψ y ∂(ν : Measure Y))))
    (hnorm : Tendsto (fun n => ∫ x, v n x ^ 2 ∂(σ n : Measure (X n))) atTop
      (𝓝 (∫ y, u y ^ 2 ∂(ν : Measure Y))))
    (z : Y) (d : ∀ n, X n → ℝ) (hdm : ∀ n, Measurable (d n))
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hd : ∀ n x, |d n x - dist (F n x) z| ≤ δ n)
    (r : ℝ) (hs : (ν : Measure Y) (sphere z r) = 0) :
    Tendsto (fun n => ∫ x in {x | d n x < r}, v n x ∂(σ n : Measure (X n)))
      atTop (𝓝 (∫ y in ball z r, u y ∂(ν : Measure Y))) ∧
    Tendsto (fun n => ∫ x in {x | d n x < r}, v n x ^ 2 ∂(σ n : Measure (X n)))
      atTop (𝓝 (∫ y in ball z r, u y ^ 2 ∂(ν : Measure Y))) := by
  have hsq := tendsto_scalar_sq_integral_on_distance_sublevel σ F hF ν hweak v u hvm hum
    hv hu hpair hnorm z d hdm δ hδ hd r hs
  have hmean : Tendsto (fun n => ∫ x, v n x ∂(σ n : Measure (X n))) atTop
      (𝓝 (∫ y, u y ∂(ν : Measure Y))) := by
    simpa only [BoundedContinuousFunction.coe_one, Pi.one_apply, mul_one] using hpair 1
  have hone : Tendsto (fun n => ∫ _ : X n, (1 : ℝ) ∂(σ n : Measure (X n))) atTop
      (𝓝 (∫ _ : Y, (1 : ℝ) ∂(ν : Measure Y))) := by
    simpa only [BoundedContinuousFunction.coe_one, Pi.one_apply] using
      tendsto_integral_pullback_of_map σ F hF ν hweak 1
  have hpMem (n : ℕ) : MemLp (fun x => v n x + 1) 2 (σ n : Measure (X n)) :=
    (hv n).add (memLp_const 1)
  have huMem : MemLp (fun y => u y + 1) 2 (ν : Measure Y) := hu.add (memLp_const 1)
  have hpnorm : Tendsto (fun n => ∫ x, (v n x + 1) ^ 2 ∂(σ n : Measure (X n))) atTop
      (𝓝 (∫ y, (u y + 1) ^ 2 ∂(ν : Measure Y))) := by
    simp_rw [integral_sq_add_one_eq (hv _), integral_sq_add_one_eq hu]
    exact (hnorm.add (hmean.const_mul 2)).add hone
  have hppair (ψ : Y →ᵇ ℝ) :
      Tendsto (fun n => ∫ x, (v n x + 1) * ψ (F n x) ∂(σ n : Measure (X n))) atTop
        (𝓝 (∫ y, (u y + 1) * ψ y ∂(ν : Measure Y))) := by
    have hpm (n : ℕ) : MemLp (fun x => ψ (F n x)) 2 (σ n : Measure (X n)) :=
      MemLp.of_bound (ψ.continuous.measurable.comp (hF n)).aestronglyMeasurable ‖ψ‖
        (Eventually.of_forall fun x => ψ.norm_coe_le_norm _)
    have hψm : MemLp ψ 2 (ν : Measure Y) :=
      MemLp.of_bound ψ.continuous.aestronglyMeasurable ‖ψ‖
        (Eventually.of_forall fun y => ψ.norm_coe_le_norm _)
    have hsrc (n : ℕ) :
        (∫ x, (v n x + 1) * ψ (F n x) ∂(σ n : Measure (X n))) =
          (∫ x, v n x * ψ (F n x) ∂(σ n : Measure (X n))) +
            ∫ x, ψ (F n x) ∂(σ n : Measure (X n)) := by
      simp_rw [add_mul, one_mul]
      exact integral_add (memLp_one_iff_integrable.mp ((hv n).mul (hpm n)))
        ((hpm n).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
    have htgt : (∫ y, (u y + 1) * ψ y ∂(ν : Measure Y)) =
        (∫ y, u y * ψ y ∂(ν : Measure Y)) + ∫ y, ψ y ∂(ν : Measure Y) := by
      simp_rw [add_mul, one_mul]
      exact integral_add (memLp_one_iff_integrable.mp (hu.mul hψm)) (ψ.integrable _)
    simpa only [hsrc, htgt] using
      (hpair ψ).add (tendsto_integral_pullback_of_map σ F hF ν hweak ψ)
  have hpsq := tendsto_scalar_sq_integral_on_distance_sublevel σ F hF ν hweak
    (fun n x => v n x + 1) (fun y => u y + 1) (fun n => (hvm n).add_const 1)
    (hum.add_const 1) hpMem huMem hppair hpnorm z d hdm δ hδ hd r hs
  have hmassR : Tendsto (fun n => (σ n {x | d n x < r} : ℝ)) atTop
      (𝓝 (ν (ball z r) : ℝ)) := (NNReal.continuous_coe.tendsto _).comp
        (tendsto_mass_on_distance_sublevel σ F hF ν hweak z d δ hδ hd r hs)
  have hmass : Tendsto (fun n => ∫ _ in {x | d n x < r}, (1 : ℝ) ∂(σ n : Measure (X n)))
      atTop (𝓝 (∫ _ in ball z r, (1 : ℝ) ∂(ν : Measure Y))) := by
    simpa only [integral_one_finiteMeasure] using hmassR
  have hlim := ((hpsq.sub hsq).sub hmass).div_const 2
  exact ⟨by simpa only [integral_sq_add_one_recover (σ _) _ _ (hv _),
    integral_sq_add_one_recover ν _ _ hu] using hlim, hsq⟩

end RicciFlow.Analysis.Estimates
