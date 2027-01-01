/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Operator.Gradient.Coordinates
import Mathlib.Analysis.Calculus.LineDeriv.Measurable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-! # Measurable gradient energy from time samples and smooth spatial slices

No joint continuity or joint smoothness of the coordinate is assumed. Spatial
derivatives at a fixed chart point are limits of measurable difference quotients.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy

/-- Measurable parameter samples give measurable directional derivatives at
each point where every spatial slice is differentiable. -/
theorem measurable_fderiv_apply_of_measurable_samples
    {T E : Type*} [MeasurableSpace T] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : T → E → ℝ) (hv : ∀ y, Measurable (fun t => v t y)) (x e : E)
    (hd : ∀ t, DifferentiableAt ℝ (v t) x) :
    Measurable (fun t => fderiv ℝ (v t) x e) := by
  let d : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hlim : Tendsto d atTop (𝓝[≠] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall ?_⟩
    intro n
    change d n ≠ 0
    exact ne_of_gt (by dsimp only [d]; positivity)
  apply measurable_of_tendsto_metrizable
    (f := fun n t => (d n)⁻¹ * (v t (x + d n • e) - v t x))
  · intro n
    exact measurable_const.mul ((hv _).sub (hv _))
  · rw [tendsto_pi_nhds]
    intro t
    simpa only [smul_eq_mul, Function.comp_def] using
      ((hd t).hasFDerivAt.hasLineDerivAt e).tendsto_slope_zero.comp hlim

section Manifold
variable {T E M : Type*} [MeasurableSpace T]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [TopologicalSpace.MetrizableSpace M]
  [SecondCountableTopology M]

/-- The squared physical gradient is jointly Borel measurable from smooth
spatial slices, measurable time samples, and measurable actual inverse-metric
coefficients at each chart center. -/
theorem measurable_gradient_energy_of_samples
    (G : T → SmoothRiemannianMetric 𝓘(ℝ, E) M) (v : T → M → ℝ)
    (hv : ∀ y, Measurable (fun t => v t y))
    (hs : ∀ t, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (v t))
    (hG : ∀ x, ∀ i j : Fin (Module.finrank ℝ E),
      Measurable (fun t => chartInvGramMatrix (G t) x x i j)) :
    Measurable (fun z : T × M => normGradSqFun (G z.1) (v z.1) z.2) := by
  have ht (x : M) : Measurable (fun t => normGradSqFun (G t) (v t) x) := by
    have hx : x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).baseSet := by
      rw [trivializationAt_baseSet_eq_chartAt_source]
      exact mem_chart_source E x
    have hz : extChartAt 𝓘(ℝ, E) x x ∈ interior (extChartAt 𝓘(ℝ, E) x).target := by
      rw [(isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x).interior_eq]
      exact mem_extChartAt_target x
    have hp (i : Fin (Module.finrank ℝ E)) : Measurable (fun t =>
        partialDeriv i (scalarOnE (I := 𝓘(ℝ, E)) x (v t)) (extChartAt 𝓘(ℝ, E) x x)) := by
      apply measurable_fderiv_apply_of_measurable_samples
      · intro y
        exact hv _
      · intro t
        exact ((scalarOnE_contDiffOn x (hs t)).contDiffAt
          ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x).mem_nhds
            (mem_extChartAt_target x))).differentiableAt (by simp)
    have hm : Measurable (fun t => ∑ k : Fin (Module.finrank ℝ E),
        ∑ i : Fin (Module.finrank ℝ E), chartInvGramMatrix (G t) x x k i *
          partialDeriv i (scalarOnE (I := 𝓘(ℝ, E)) x (v t)) (extChartAt 𝓘(ℝ, E) x x) *
          partialDeriv k (scalarOnE (I := 𝓘(ℝ, E)) x (v t))
            (extChartAt 𝓘(ℝ, E) x x)) :=
      Finset.measurable_sum _ (fun k _ => Finset.measurable_sum _
        (fun i _ => ((hG x k i).mul (hp i)).mul (hp k)))
    convert hm using 1
    funext t
    exact normGradSqFun_eq_chartInvGram_sum (G t) x hx hz
  have hm := measurable_uncurry_of_continuous_of_measurable
    (u := fun x t => normGradSqFun (G t) (v t) x)
    (fun t => normGradSqFun_continuous (G t) (hs t)) ht
  exact hm.comp measurable_swap

end Manifold
end RicciFlow.VolumeDichotomy
