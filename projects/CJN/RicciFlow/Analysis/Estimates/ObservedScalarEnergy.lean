/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.MetricScalarCompactness
import RicciFlow.Analysis.Sobolev.RelaxedSlopePointwise


/-! Actual finite-energy classes and canonical slope bounds for scalar limits
that are bounded and Lipschitz only on a finite observation. -/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal BoundedContinuousFunction
namespace RicciFlow.Analysis.Estimates

/-- A function bounded and Lipschitz only on a finite observation has an actual
finite-energy L2 class, with energy and canonical slope bounds on that same
measure. The function need not be globally bounded or globally Lipschitz. -/
theorem finite_energy_of_lipschitz_on_observation
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (ν : FiniteMeasure Y) (S : Set Y) (hS : S.Nonempty)
    (hcarry : ∀ᵐ y ∂(ν : Measure Y), y ∈ S)
    (u : Y → ℝ) (L C : ℝ≥0)
    (hu : LipschitzOnWith L u S) (huC : ∀ y ∈ S, |u y| ≤ C) :
    ∃ (hm : MemLp u 2 (ν : Measure Y))
      (he : cheegerEnergy (ν : Measure Y) (hm.toLp u) ≠ (⊤ : ℝ≥0∞)),
      cheegerEnergy (ν : Measure Y) (hm.toLp u) ≤
        (2 : ℝ≥0∞)⁻¹ * (L : ℝ≥0∞) ^ 2 * (ν : Measure Y) univ ∧
      ∀ᵐ y ∂(ν : Measure Y), minimalRelaxedSlope (hm.toLp u) he y ≤ L := by
  classical
  let : Nonempty Y := hS.nonempty
  obtain ⟨g, hg, hgC, hge⟩ := exists_bounded_lipschitz_approximation_of_additive_error
    hS (fun x : S => u x) L C (show (0 : ℝ) ≤ 0 by rfl)
    (fun x y => by
      change u x ≤ u y + (L : ℝ) * dist x y + 0
      simpa only [add_zero, Set.domRestrict] using hu.to_restrict.le_add_mul x y)
    (fun x => huC x x.property)
  let φ : Y →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup g hg.continuous C
    (fun y => hgC y)
  have heq (y : Y) (hy : y ∈ S) : φ y = u y :=
    sub_eq_zero.mp (abs_nonpos_iff.mp (hge ⟨y, hy⟩))
  have hae : (φ : Y → ℝ) =ᵐ[(ν : Measure Y)] u := hcarry.mono fun y hy => heq y hy
  have hφ : MemLp φ 2 (ν : Measure Y) :=
    MemLp.of_bound φ.continuous.aestronglyMeasurable C
      (Eventually.of_forall fun y => hgC y)
  have hm : MemLp u 2 (ν : Measure Y) := hφ.ae_eq hae
  have hclass : hφ.toLp φ = hm.toLp u := MemLp.toLp_congr hφ hm hae
  have hE : cheegerEnergy (ν : Measure Y) (hm.toLp u) ≤
      (2 : ℝ≥0∞)⁻¹ * (L : ℝ≥0∞) ^ 2 * (ν : Measure Y) univ := by
    rw [← hclass]
    exact (cheegerEnergy_le_lipschitzPreEnergy φ hg hφ).trans
      (lipschitzPreEnergy_le_lipschitzBound hg)
  have he : cheegerEnergy (ν : Measure Y) (hm.toLp u) ≠ (⊤ : ℝ≥0∞) :=
    ne_top_of_le_ne_top (by finiteness) hE
  have hL : MemLp (fun _ : Y => (L : ℝ)) 2 (ν : Measure Y) := memLp_const _
  let G := hL.toLp (fun _ : Y => (L : ℝ))
  have hrel : IsRelaxedSlope (ν : Measure Y) (hm.toLp u) G := by
    apply subset_closure
    refine ⟨φ, L, hg, hφ, hclass, ?_⟩
    filter_upwards [hL.coeFn_toLp] with y hy
    rw [hy]
    exact ENNReal.toReal_mono ENNReal.coe_ne_top (asymptoticLipschitz_le hg y)
  refine ⟨hm, he, hE, ?_⟩
  have hmin := (Lp.coeFn_le _ _).mpr (minimalRelaxedSlope_le (hm.toLp u) he hrel)
  filter_upwards [hmin, hL.coeFn_toLp] with y hy hGy
  exact hy.trans_eq hGy

end RicciFlow.Analysis.Estimates
