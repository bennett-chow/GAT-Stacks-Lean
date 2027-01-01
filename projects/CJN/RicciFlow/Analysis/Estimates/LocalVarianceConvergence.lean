/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.LocalScalarConvergence

/-! Conditional variance convergence on actual inner distance sublevels.
Local scalar first and second moments combine with convergence of the masses;
positive limit mass permits the genuine conditional means. Early source
observations of zero mass cause no difficulty. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal BoundedContinuousFunction
namespace RicciFlow.Analysis.Estimates

private theorem integral_sq_sub_const_finiteMeasure
    {X : Type*} [MeasurableSpace X] (σ : FiniteMeasure X) (f : X → ℝ)
    (hf : MemLp f 2 (σ : Measure X)) (a : ℝ) :
    (∫ x, (f x - a) ^ 2 ∂(σ : Measure X)) =
      (∫ x, f x ^ 2 ∂(σ : Measure X)) - 2 * ((∫ x, f x ∂(σ : Measure X)) * a) +
        (σ.mass : ℝ) * a ^ 2 := by
  have hh := integral_sq_sub_eq_of_memLp_two hf
    (memLp_const a (p := 2) (μ := (σ : Measure X)))
  simpa only [integral_mul_const, integral_const, Measure.real, ← FiniteMeasure.ennreal_mass,
    ENNReal.coe_toReal, smul_eq_mul] using hh

/-- Converging finite masses and first two scalar moments give convergence
of the corresponding unnormalized variances whenever the limit mass is positive. -/
private theorem tendsto_variance_integral_of_moments
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {Y : Type*} [MeasurableSpace Y]
    (σ : ∀ n, FiniteMeasure (X n)) (ν : FiniteMeasure Y) (hν : ν ≠ 0)
    (v : ∀ n, X n → ℝ) (u : Y → ℝ)
    (hv : ∀ n, MemLp (v n) 2 (σ n : Measure (X n))) (hu : MemLp u 2 (ν : Measure Y))
    (hmass : Tendsto (fun n => (σ n).mass) atTop (𝓝 ν.mass))
    (hmean : Tendsto (fun n => ∫ x, v n x ∂(σ n : Measure (X n))) atTop
      (𝓝 (∫ y, u y ∂(ν : Measure Y))))
    (hsq : Tendsto (fun n => ∫ x, v n x ^ 2 ∂(σ n : Measure (X n))) atTop
      (𝓝 (∫ y, u y ^ 2 ∂(ν : Measure Y)))) :
    Tendsto (fun n => ∫ x, (v n x - (∫ y, v n y ∂(σ n : Measure (X n))) /
      ((σ n).mass : ℝ)) ^ 2 ∂(σ n : Measure (X n))) atTop
      (𝓝 (∫ x, (u x - (∫ y, u y ∂(ν : Measure Y)) / (ν.mass : ℝ)) ^ 2
        ∂(ν : Measure Y))) := by
  have hm : Tendsto (fun n => ((σ n).mass : ℝ)) atTop (𝓝 (ν.mass : ℝ)) :=
    (NNReal.continuous_coe.tendsto _).comp hmass
  have hne : (ν.mass : ℝ) ≠ 0 := by
    exact_mod_cast (ν.mass_nonzero_iff.mpr hν)
  have ha := hmean.div hm hne
  have ht := (hsq.sub ((hmean.mul ha).const_mul 2)).add (hm.mul (ha.pow 2))
  simpa only [Pi.div_apply, integral_sq_sub_const_finiteMeasure (σ _) _ (hv _),
    integral_sq_sub_const_finiteMeasure ν _ hu] using ht


/-- The actual inner conditional means and variances are stable under strong
scalar L2 convergence and vanishing distance errors, on a positive-mass ball
with null limiting sphere. -/
theorem tendsto_variance_on_distance_sublevel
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
    (r : ℝ) (hs : (ν : Measure Y) (Metric.sphere z r) = 0)
    (hpos : ν (Metric.ball z r) ≠ 0) :
    Tendsto (fun n => ∫ x in {x | d n x < r},
      (v n x - (∫ y in {x | d n x < r}, v n y ∂(σ n : Measure (X n))) /
        (σ n {x | d n x < r} : ℝ)) ^ 2 ∂(σ n : Measure (X n))) atTop
      (𝓝 (∫ x in Metric.ball z r,
        (u x - (∫ y in Metric.ball z r, u y ∂(ν : Measure Y)) /
          (ν (Metric.ball z r) : ℝ)) ^ 2 ∂(ν : Measure Y))) := by
  have hmeanSq := tendsto_scalar_moments_on_distance_sublevel σ F hF ν hweak v u hvm hum
    hv hu hpair hnorm z d hdm δ hδ hd r hs
  have hmassAll : Tendsto (fun n => ((σ n).mass : ℝ)) atTop (𝓝 (ν.mass : ℝ)) := by
    have hm := hweak.mass
    have hm' : Tendsto (fun n => (σ n).mass) atTop (𝓝 ν.mass) := by
      simpa only [FiniteMeasure.mass, FiniteMeasure.map_apply _ (hF _) MeasurableSet.univ,
        preimage_univ] using hm
    exact (NNReal.continuous_coe.tendsto _).comp hm'
  have hpair1 (ψ : Y →ᵇ ℝ) :
      Tendsto (fun n => ∫ x, (1 : ℝ) * ψ (F n x) ∂(σ n : Measure (X n))) atTop
        (𝓝 (∫ y, (1 : ℝ) * ψ y ∂(ν : Measure Y))) := by
    have ht := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hweak ψ
    have hm (n : ℕ) : (∫ y, ψ y ∂((σ n).map (F n) : Measure Y)) =
        ∫ x, ψ (F n x) ∂(σ n : Measure (X n)) :=
      integral_map (hF n).aemeasurable ψ.continuous.aestronglyMeasurable
    simpa only [hm, one_mul] using ht
  have hnorm1 : Tendsto (fun n => ∫ _ : X n, (1 : ℝ) ^ 2 ∂(σ n : Measure (X n))) atTop
      (𝓝 (∫ _ : Y, (1 : ℝ) ^ 2 ∂(ν : Measure Y))) := by
    simpa only [one_pow, integral_const, Measure.real, ← FiniteMeasure.ennreal_mass,
      ENNReal.coe_toReal, smul_eq_mul, mul_one] using hmassAll
  have hmassSq := tendsto_scalar_sq_integral_on_distance_sublevel σ F hF ν hweak
    (fun _ _ => (1 : ℝ)) (fun _ => (1 : ℝ)) (fun _ => measurable_const) measurable_const
    (fun _ => memLp_const 1) (memLp_const 1) hpair1 hnorm1 z d hdm δ hδ hd r hs
  let σr (n : ℕ) := (σ n).restrict {x | d n x < r}
  let νr := ν.restrict (Metric.ball z r)
  have hmass : Tendsto (fun n => (σr n).mass) atTop (𝓝 νr.mass) := by
    apply NNReal.tendsto_coe.mp
    simpa only [one_pow, integral_const, Measure.real, Measure.restrict_apply_univ,
      ← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_toReal,
      smul_eq_mul, mul_one, σr, νr, FiniteMeasure.restrict_mass] using hmassSq
  simpa only [σr, νr, FiniteMeasure.restrict_mass, FiniteMeasure.restrict_measure_eq] using
    tendsto_variance_integral_of_moments σr νr
      ((ν.restrict_nonzero_iff _).mpr hpos) v u
      (fun n => (hv n).restrict _) (hu.restrict _) hmass hmeanSq.1 hmeanSq.2

end RicciFlow.Analysis.Estimates
