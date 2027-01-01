/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.MetricVariance.Center
import RicciFlow.MeasureTheory.MetricVariance.MassBallRadius
import RicciFlow.MeasureTheory.Measure.FiniteMassPacking
import RicciFlow.MeasureTheory.Function.FiniteQuantizer
import RicciFlow.MeasureTheory.WassersteinOne.ApproximationCost

/-!
# Uniform finite approximation from variance and ball masses

The hypotheses control self-variance and the mass of points with small balls.
The construction produces an actual probability on a finite subset of any
prescribed set of full measure, with explicit cardinality, diameter, and
transport bounds. It does not assume a finite approximation as input.
-/

open Set Metric
open scoped ENNReal

namespace MeasureTheory.ProbabilityMeasure
/-- Variance and a lower-ball-mass condition produce finite measured
approximations with uniform cardinality, diameter, and transport control. -/
theorem exists_finite_approximation_of_variance_mass_bound
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : ProbabilityMeasure X)
    {A : Set X} (hA : (μ : Measure X) Aᶜ = 0)
    {r b R : ℝ} (hr : 0 ≤ r) (hb : 0 < b) (hR : 0 < R)
    {V ε : ℝ≥0∞} (hV : metricVariance (μ : Measure X) (μ : Measure X) ≤ V)
    (hsmall : V < ENNReal.ofReal b * ENNReal.ofReal R ^ 2)
    (hbad : (μ : Measure X) {x | (μ : Measure X) (closedBall x r) < ENNReal.ofReal b} ≤ ε) :
    ∃ S : Finset X, (S : Set X) ⊆ A ∧ (S.card : ℝ) ≤ 1 / b + 1 ∧
      (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2 * (R + r)) ∧
      ∃ ν : ProbabilityMeasure S,
        wassersteinOnePrimal μ (ν.map (fun x : S => (x : X))) ≤
          ENNReal.ofReal (2*r) + V ^ (1/(2 : ℝ)) * ε ^ (1/(2 : ℝ)) := by
  classical
  obtain ⟨x₀, hxA, hxV⟩ := exists_mem_metricVariance_dirac_le (μ : Measure X) hA
  obtain ⟨s, hsA, hcard, hmass, hcover⟩ :=
    exists_finite_mass_ball_cover_on_of_bad_mass_le (μ : Measure X) hA hr hb hbad
  let S := insert x₀ s
  have hcenter {y : X} (hy : y ∈ S) : dist x₀ y ≤ R + r := by
    rcases Finset.mem_insert.mp hy with rfl | hy
    · simpa only [dist_self] using (by linarith : 0 ≤ R + r)
    · exact dist_le_add_of_metricVariance_and_mass (μ : Measure X) hR
        (hxV.trans hV) hsmall (hmass y hy)
  have hS : (S : Set X) ⊆ A := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hxA
    · exact hsA hy
  have hScard : (S.card : ℝ) ≤ 1 / b + 1 := by
    have hc : (s.card : ℝ) ≤ 1 / b := (le_div_iff₀ hb).mpr hcard
    have hi : (S.card : ℝ) ≤ (s.card : ℝ) + 1 := by
      exact_mod_cast Finset.card_insert_le x₀ s
    linarith
  have hdiam (x : X) (hx : x ∈ S) (y : X) (hy : y ∈ S) :
      dist x y ≤ 2*(R+r) := by
    have htri := dist_triangle x x₀ y
    have hx' := hcenter hx
    have hy' := hcenter hy
    rw [dist_comm x x₀] at htri
    linarith
  obtain ⟨f, hnear, hfar, hrange⟩ := exists_simpleFunc_finite_quantizer
    x₀ s id (fun y => closedBall y (2*r))
    (fun _ _ => isClosed_closedBall.measurableSet)
    (fun _ _ _ hx => hx)
  have hfrange (x : X) : f x ∈ S := by
    have h := hrange (mem_range_self x)
    simpa only [S, image_id, mem_insert_iff, Finset.mem_insert, Finset.mem_coe] using h
  let g : X → S := fun x => ⟨f x, hfrange x⟩
  have hg : Measurable g := f.measurable.subtype_mk
  let ν := μ.map g
  have hmap : ν.map (fun x : S => (x : X)) = μ.map f := by
    apply Subtype.ext
    change ((μ : Measure X).map g).map (fun x : S => (x : X)) = (μ : Measure X).map f
    rw [Measure.map_map measurable_subtype_coe hg]
    rfl
  refine ⟨S, hS, hScard, hdiam, ν, ?_⟩
  rw [hmap]
  have hcost := wassersteinOnePrimal_map_self_le_of_approx μ f.measurable
    (s.measurableSet_biUnion (fun _ _ => isClosed_closedBall.measurableSet)) x₀
    (ENNReal.ofReal (2*r))
    (fun x hx => by simpa only [edist_dist] using ENNReal.ofReal_le_ofReal (hnear x hx))
    hfar
  apply hcost.trans
  gcongr
  exact hxV.trans hV
end MeasureTheory.ProbabilityMeasure
