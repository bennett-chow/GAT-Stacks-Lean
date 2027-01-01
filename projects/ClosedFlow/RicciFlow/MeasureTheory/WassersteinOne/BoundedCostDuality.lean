/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.FiniteTransportDuality
import RicciFlow.MeasureTheory.Measure.FiniteTruncatedApproximation
import RicciFlow.MeasureTheory.Measure.CouplingOptimal
import RicciFlow.MeasureTheory.WassersteinOne.TruncatedCost

/-! # Bounded-cost transport duality without moment assumptions -/

open scoped ENNReal NNReal
namespace MeasureTheory.ProbabilityMeasure

/-- Finite-range probability pushforwards have a truncated coupling under the test bound. -/
theorem exists_isCoupling_truncated_cost_le_of_simpleFunc_tests
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ ν : ProbabilityMeasure X)
    (f g : SimpleFunc X X) (R : ℝ≥0) (C : ℝ)
    (htest : ∀ φ : BoundedContinuousFunction X ℝ, LipschitzWith 1 φ →
      (∀ x y, φ x ≤ φ y + R) →
      (∫ x, φ x ∂(μ.map f : Measure X)) -
      (∫ x, φ x ∂(ν.map g : Measure X)) ≤ C) :
    ∃ Q : Measure (X × X), Q.IsCoupling (μ.map f : Measure X) (ν.map g : Measure X) ∧
      (∫⁻ p, min (edist p.1 p.2) (R : ℝ≥0∞) ∂Q) ≤ ENNReal.ofReal C := by
  let f' : X → f.range := fun x => ⟨f x,f.mem_range_self x⟩
  let g' : X → g.range := fun x => ⟨g x,g.mem_range_self x⟩
  have hf' : Measurable f' := f.measurable.subtype_mk
  have hg' : Measurable g' := g.measurable.subtype_mk
  let μ' : ProbabilityMeasure f.range := μ.map f'
  let ν' : ProbabilityMeasure g.range := ν.map g'
  have hμ : (μ' : Measure f.range).map Subtype.val = (μ.map f : Measure X) := by
    change (((μ : Measure X).map f').map Subtype.val) = _
    rw [Measure.map_map measurable_subtype_coe hf']
    rfl
  have hν : (ν' : Measure g.range).map Subtype.val = (ν.map g : Measure X) := by
    change (((ν : Measure X).map g').map Subtype.val) = _
    rw [Measure.map_map measurable_subtype_coe hg']
    rfl
  obtain ⟨Q,hQ,hcost⟩ := Measure.exists_isCoupling_truncated_cost_le_of_finite_tests
    (μ' : Measure f.range) (ν' : Measure g.range)
    (fun x => (x : X)) (fun x => (x : X)) R C (by
      intro φ hφ ho
      have h := htest φ hφ ho
      rw [← hμ, ← hν,
        integral_map measurable_subtype_coe.aemeasurable φ.continuous.aestronglyMeasurable,
        integral_map measurable_subtype_coe.aemeasurable φ.continuous.aestronglyMeasurable] at h
      exact h)
  refine ⟨Q.map (Prod.map Subtype.val Subtype.val),?_,?_⟩
  · have h := hQ.map measurable_subtype_coe measurable_subtype_coe
    rw [hμ,hν] at h
    exact h
  · rw [lintegral_map (by fun_prop) (by fun_prop)]
    exact hcost

/-- Every probability has an actual finite-range graph approximation of arbitrarily small
truncated cost, without a moment assumption. -/
theorem exists_simpleFunc_truncated_cost_le_epsilon
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : ProbabilityMeasure X) (x₀ : X)
    (ε : ℝ) (hε : 0 < ε) (R : ℝ≥0) :
    ∃ (f : SimpleFunc X X) (q : Measure (X × X)),
      q.IsCoupling (μ : Measure X) (μ.map f : Measure X) ∧
      (∫⁻ p, min (edist p.1 p.2) (R : ℝ≥0∞) ∂q) ≤ ENNReal.ofReal ε := by
  let δ : ℝ := ε / (2 * ((R : ℝ) + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨f,q,hq,hcost⟩ := exists_simpleFunc_truncated_cost_coupling μ x₀
    (ε/2) (by positivity) (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ) R
  refine ⟨f,q,hq,hcost.trans ?_⟩
  have hbound : (R : ℝ)*δ ≤ ε/2 := by
    dsimp [δ]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  calc
    ENNReal.ofReal (ε/2) + (R : ℝ≥0∞)*ENNReal.ofReal δ =
        ENNReal.ofReal (ε/2 + (R : ℝ)*δ) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul R.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by linarith)
/-- A bound on all truncated Lipschitz tests produces a coupling with arbitrarily small
positive excess cost. -/
theorem exists_isCoupling_truncated_cost_le_add_error
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompleteSpace X] (μ ν : ProbabilityMeasure X)
    (R : ℝ≥0) (C : ℝ) (hC : 0 ≤ C)
    (htest : ∀ φ : BoundedContinuousFunction X ℝ, LipschitzWith 1 φ →
      (∀ x y, φ x ≤ φ y + R) →
      (∫ x, φ x ∂(μ : Measure X)) - (∫ x, φ x ∂(ν : Measure X)) ≤ C)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : Measure (X × X), Q.IsCoupling (μ : Measure X) (ν : Measure X) ∧
      (∫⁻ p, min (edist p.1 p.2) (R : ℝ≥0∞) ∂Q) ≤ ENNReal.ofReal (C + 4*ε) := by
  classical
  let x₀ : X := Classical.choice (nonempty_of_isProbabilityMeasure (μ : Measure X))
  obtain ⟨f,qμ,hqμ,hμcost⟩ := exists_simpleFunc_truncated_cost_le_epsilon μ x₀ ε hε R
  obtain ⟨g,qν,hqν,hνcost⟩ := exists_simpleFunc_truncated_cost_le_epsilon ν x₀ ε hε R
  obtain ⟨Q,hQ,hQcost⟩ := exists_isCoupling_truncated_cost_le_of_simpleFunc_tests
    μ ν f g R (C+2*ε) (by
    intro φ hφ ho
    have hm := (ProbabilityMeasure.edist_integral_le_truncated_cost_of_isCoupling
      μ (μ.map f) hqμ φ hφ R ho).trans hμcost
    have hn := (ProbabilityMeasure.edist_integral_le_truncated_cost_of_isCoupling
      ν (ν.map g) hqν φ hφ R ho).trans hνcost
    rw [edist_dist, Real.dist_eq, ENNReal.ofReal_le_ofReal_iff hε.le] at hm hn
    have hm' := (abs_sub_le_iff.mp hm).2
    have hn' := (abs_sub_le_iff.mp hn).1
    have hh := htest φ hφ ho
    linarith)
  obtain ⟨Q₁,hQ₁,hcost₁⟩ := ProbabilityMeasure.exists_isCoupling_truncated_cost_le_add
    μ (μ.map f) (ν.map g) R hqμ hQ
  obtain ⟨Q₂,hQ₂,hcost₂⟩ := ProbabilityMeasure.exists_isCoupling_truncated_cost_le_add
    μ (ν.map g) ν R hQ₁ hqν.swap
  have hswap : (∫⁻ p, min (edist p.1 p.2) (R : ℝ≥0∞) ∂qν.map Prod.swap) ≤
      ENNReal.ofReal ε := by
    rw [lintegral_map (by fun_prop) measurable_swap]
    simpa only [Prod.swap, edist_comm] using hνcost
  refine ⟨Q₂,hQ₂,hcost₂.trans ?_⟩
  calc
    _ ≤ (ENNReal.ofReal ε + ENNReal.ofReal (C+2*ε)) + ENNReal.ofReal ε :=
      add_le_add (hcost₁.trans (add_le_add hμcost hQcost)) hswap
    _ = ENNReal.ofReal (C+4*ε) := by
      rw [← ENNReal.ofReal_add hε.le (by positivity),
        ← ENNReal.ofReal_add (by positivity) hε.le]
      congr 1
      ring

/-- On a complete separable metric space, the truncated Lipschitz test bound gives an actual
coupling attaining that cost bound, with no moment assumption. -/
theorem exists_isCoupling_truncated_cost_le_of_tests
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompleteSpace X] (μ ν : ProbabilityMeasure X)
    (R : ℝ≥0) (C : ℝ) (hC : 0 ≤ C)
    (htest : ∀ φ : BoundedContinuousFunction X ℝ, LipschitzWith 1 φ →
      (∀ x y, φ x ≤ φ y + R) →
      (∫ x, φ x ∂(μ : Measure X)) - (∫ x, φ x ∂(ν : Measure X)) ≤ C) :
    ∃ Q : Measure (X × X), Q.IsCoupling (μ : Measure X) (ν : Measure X) ∧
      (∫⁻ p, min (edist p.1 p.2) (R : ℝ≥0∞) ∂Q) ≤ ENNReal.ofReal C := by
  obtain ⟨Q,hQ,hmin⟩ := ProbabilityMeasure.exists_isCoupling_min_lintegral μ ν
    (c := fun p => min (dist p.1 p.2) (R : ℝ)) (by fun_prop)
    (fun _ => le_min dist_nonneg R.coe_nonneg)
  refine ⟨Q,hQ,?_⟩
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have he : 0 < (ε : ℝ)/4 := by exact div_pos (by exact_mod_cast hε) (by norm_num)
  obtain ⟨Q',hQ',hc⟩ := ProbabilityMeasure.exists_isCoupling_truncated_cost_le_add_error
    μ ν R C hC htest ((ε : ℝ)/4) he
  have hm := hmin Q' hQ'
  simp only [ENNReal.ofReal_min, ← edist_dist, ENNReal.ofReal_coe_nnreal] at hm
  refine (hm.trans hc).trans_eq ?_
  rw [show C+4*((ε : ℝ)/4) = C+ε by ring,
    ENNReal.ofReal_add hC ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]

end MeasureTheory.ProbabilityMeasure
