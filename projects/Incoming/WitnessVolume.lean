/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted descent in the given scalar normalization.
-/
import VolumePullback
import GivenSpeed
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointforward

noncomputable section
open Filter Set MeasureTheory Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential
open scoped Manifold ContDiff Topology ENNReal

namespace MMPCheck
open DifferentialGeometry.PDE.RicciFlow
attribute [local instance] ComplexManifold.realIsManifold

variable {E N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

variable {V : Type*} [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
    [T2Space V] [SigmaCompactSpace V]
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ N] [T2Space N] [SigmaCompactSpace N]
    [IsManifold 𝓘(ℂ, E) ∞ V] [T2Space V] [SigmaCompactSpace V] in
/-- The given comparison map is a measurable embedding for the two Borel structures. -/
theorem forward_measurable {j : N → V} (hj : nativeDiscPointForward E j) :
    MeasurableEmbedding j := by
  obtain ⟨D, e, _, he⟩ := hj.2
  have h : Topology.IsOpenEmbedding j := by
    rw [show j = (Subtype.val : D → V) ∘ e from funext fun x => (he x).symm]
    exact D.isOpen.isOpenEmbedding_subtypeVal.comp e.toHomeomorph.isOpenEmbedding
  exact h.measurableEmbedding

/-- Compare the two physical volumes at one proper time. The same positive
exponential occurs on both sides, and multiplication by its inverse is
legitimate for arbitrary measures. -/
theorem witness_volume (k g : SmoothRiemannianMetric II N)
    (h : SmoothRiemannianMetric II V) (j : N → V) (hj : nativeDiscPointForward E j)
    (hv : MeasurePreserving j (riemannianVolumeMeasure II N g) (riemannianVolumeMeasure II V h))
    (μ : Measure V) (W : N → ℝ) (ν : V → ℝ) (cν : Continuous ν)
    (he : kahlerVolume h = μ.withDensity (fun y => ENNReal.ofReal (Real.exp (ν y / 2))))
    (cw : Continuous W) (pw : ∀ x, 0 < W x)
    (hs : ∀ x, ν (j x) = 2 * Real.log (riemannianVolumeDensity k g x / W x)) :
    adaptedVolume k W = μ.comap j := by
  let u := ν ∘ j
  have hu : Continuous u := cν.comp hj.1.continuous
  have left := measure_of_speed k g W u cw pw hs
  have right := volume_pullback g h j (forward_measurable hj) hv μ _ he
  let P := fun v => ENNReal.ofReal (Real.exp (u v / 2))
  let Z := fun v => ENNReal.ofReal (Real.exp (-(u v / 2)))
  have mP : Measurable P :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp (hu.div_const 2)).measurable
  have mZ : Measurable Z :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp (hu.div_const 2).neg).measurable
  have hone : P * Z = 1 := by
    funext v
    change ENNReal.ofReal (Real.exp (u v / 2)) * ENNReal.ofReal (Real.exp (-(u v / 2))) = 1
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, ENNReal.ofReal_one]
  have hs' : (adaptedVolume k W).withDensity P = (μ.comap j).withDensity P :=
    left.symm.trans right
  have hZ := congrArg (fun m : Measure N => m.withDensity Z) hs'
  simpa only [← withDensity_mul _ mP mZ, hone, withDensity_one] using hZ


end MMPCheck
end
