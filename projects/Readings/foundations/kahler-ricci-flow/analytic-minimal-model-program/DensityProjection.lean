/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ResolutionRatio
import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Prod

/-! # Projection of a weighted density

A ratio upstairs need not be constant on the fibers. The density downstairs,
pulled back, is its conditional expectation for the reference measure.
-/

open Filter

namespace MeasureTheory

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {V : Measure X} {q : X → Y}

/-- Push forward both measures by the same measurable map. Even when
the map identifies sets of positive measure the Lᵖ norm cannot increase. -/
theorem project_density [IsFiniteMeasure V] {r : X → ℝ} {p : ℝ}
    (mq : Measurable q) (mr : Measurable r) (pos : ∀ᵐ x ∂V, 0 ≤ r x)
    (hp : 1 ≤ p) (int : Integrable (fun x => r x ^ p) V) :
    ∃ s : Y → ℝ, Measurable s ∧ (∀ y, 0 ≤ s y) ∧
      (V.withDensity (fun x => ENNReal.ofReal (r x))).map q =
        (V.map q).withDensity (fun y => ENNReal.ofReal (s y)) ∧
      Integrable (fun y => s y ^ p) (V.map q) ∧
      eLpNorm s (ENNReal.ofReal p) (V.map q) ≤ eLpNorm r (ENNReal.ofReal p) V := by
  have hp₁ := ENNReal.one_le_ofReal.mpr hp
  have hp₀ := zero_lt_one.trans_le hp
  have nz := (ENNReal.ofReal_pos.mpr hp₀).ne'
  have lp : MemLp r (ENNReal.ofReal p) V := by
    rw [← integrable_norm_rpow_iff mr.aestronglyMeasurable nz ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp₀.le]
    apply int.congr
    filter_upwards [pos] with x hx
    rw [Real.norm_of_nonneg hx]
  let μ := V.withDensity (fun x => ENNReal.ofReal (r x))
  have : IsFiniteMeasure μ :=
    isFiniteMeasure_withDensity_ofReal (lp.integrable hp₁).hasFiniteIntegral
  have ac : μ ≪ V := withDensity_absolutelyContinuous _ _
  let s := fun y => ((μ.map q).rnDeriv (V.map q) y).toReal
  have ms : Measurable s := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have ns : ∀ y, 0 ≤ s y := fun _ => ENNReal.toReal_nonneg
  have up : (fun x => (μ.rnDeriv V x).toReal) =ᵐ[V] r := by
    filter_upwards [Measure.rnDeriv_withDensity V mr.ennreal_ofReal, pos] with x hx hx'
    exact (congrArg ENNReal.toReal hx).trans (ENNReal.toReal_ofReal hx')
  have norm : eLpNorm s (ENNReal.ofReal p) (V.map q) ≤ eLpNorm r (ENNReal.ofReal p) V := by
    rw [eLpNorm_map_measure ms.aestronglyMeasurable mq.aemeasurable,
      eLpNorm_congr_ae (show s ∘ q =ᵐ[V] _ from toReal_rnDeriv_map ac mq),
      ← eLpNorm_congr_ae up]
    exact eLpNorm_condExp_le_eLpNorm _ hp₁
  refine ⟨s, ms, ns, ?_, ?_, norm⟩
  · change μ.map q = _
    rw [← Measure.withDensity_rnDeriv_eq (μ.map q) (V.map q) (ac.map mq)]
    apply withDensity_congr_ae
    filter_upwards [Measure.rnDeriv_ne_top (μ.map q) (V.map q)] with y hy
    exact (ENNReal.ofReal_toReal hy).symm
  · have hs : MemLp s (ENNReal.ofReal p) (V.map q) :=
      lt_of_le_of_lt norm lp
    simpa only [Real.norm_of_nonneg (ns _), ENNReal.toReal_ofReal hp₀.le] using
      hs.integrable_norm_rpow nz ENNReal.ofReal_ne_top

/-- The same exponent works for the projected density and for its product
with any finite measure on the parameter space. -/
theorem project_density_prod [IsFiniteMeasure V] (η : Measure Z) [IsFiniteMeasure η]
    {r : X → ℝ} {p : ℝ} (mq : Measurable q) (mr : Measurable r)
    (pos : ∀ᵐ x ∂V, 0 ≤ r x) (hp : 1 < p) (int : Integrable (fun x => r x ^ p) V) :
    let σ := (V.withDensity (fun x => ENNReal.ofReal (r x))).map q
    HasHigherDensity σ (V.map q) ∧ HasHigherDensity (σ.prod η) ((V.map q).prod η) := by
  obtain ⟨s, ms, ns, eq, hs, -⟩ := project_density mq mr pos hp.le int
  refine ⟨⟨s, p, ms, ns, hp, hs, eq⟩,
    fun y => s y.1, p, ms.comp measurable_fst, fun _ => ns _, hp, hs.comp_fst η, ?_⟩
  dsimp only
  rw [eq, prod_withDensity_left ms.ennreal_ofReal]

end MeasureTheory
