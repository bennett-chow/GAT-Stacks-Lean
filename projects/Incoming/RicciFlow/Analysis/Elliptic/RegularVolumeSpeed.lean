/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.AffineTimeChart
import RicciFlow.Analysis.Elliptic.InteriorApproximation
import RicciFlow.Analysis.Elliptic.LocalVolumeEquation

/-! # Passing from the implicit measure equation to the speed at every point -/

open Filter Real Set
open scoped ContDiff ComplexOrder

namespace MeasureTheory.RegularMassChart

variable {X Y I E : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] {n : ℕ} {C : RegularMassChart X Y n}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : I → LeviMean Y} {P : Set (X → ℝ)} {m : (X → ℝ) → Measure X}
  {μ τ : Measure X} {R u v : X → ℝ} {h : ℝ}

/-- The fixed density and continuity of the invariant log ratio.
An individual frame determinant need not be continuous in the center. -/
structure HasVolumeFrame (C : RegularMassChart X Y n) (τ μ : Measure X) (R : X → ℝ) : Prop where
  measurable : Measurable R
  density : μ = τ.withDensity fun x => ENNReal.ofReal (exp (R x))
  ratio : ∀ v : X → ℝ, (∀ x, ContDiffAt ℝ ∞ (v ∘ C.chart x) 0) →
    (∀ x, (C.spatialMatrix v x).PosDef) → Continuous (C.volumeSpeed R v)

variable [BorelSpace X]

/-- The smooth volume law for this same representative gives a
continuous logarithmic density relative to the fixed measure. -/
theorem HasVolumeFrame.logDensity (frame : C.HasVolumeFrame τ μ R)
    (model : C.HasStokesModel E A τ P m) (reg : v ∈ C.regularOutputs A) :
    HasLogDensityOn (m v) μ univ (fun x => C.volumeSpeed R v x / 2) := by
  obtain ⟨smooth, pos, f, cf, rep, strict⟩ := reg
  have cv := (frame.ratio v smooth pos).div_const (2 : ℝ)
  have vol : m v = τ.withDensity (fun x =>
      ENNReal.ofReal (C.spatialMatrix v x).topCoefficient) := by
    subst v
    exact (model.volume f cf strict smooth).2.2.2
  refine ⟨cv, fun U _ _ => ?_⟩
  rw [vol, frame.density, exp_density_add τ frame.measurable cv.measurable]
  suffices (fun x => ENNReal.ofReal (C.spatialMatrix v x).topCoefficient) =
      (fun x => ENNReal.ofReal (exp (R x + C.volumeSpeed R v x / 2))) by rw [this]
  funext x
  have hp := (Complex.lt_def.mp (pos x).det_pos).1
  have p : 0 < (C.spatialMatrix v x).topCoefficient := by
    unfold Matrix.topCoefficient
    exact mul_pos (by positivity) hp
  rw [volumeSpeed, show R x + 2 * (log (C.spatialMatrix v x).topCoefficient - R x) / 2 =
    log (C.spatialMatrix v x).topCoefficient by ring, exp_log p]

variable [T2Space Y] [BorelSpace Y] [μ.IsOpenPosMeasure] [CompleteSpace E]

/-- The equation is pointwise, including points in sets of zero volume.
Use the same frame at every step even when an approximation chose a
different measurable representative of the logarithmic density. -/
theorem HasVolumeFrame.increment (frame : C.HasVolumeFrame τ μ R)
    (model : C.HasStokesModel E A τ P m) (reg : v ∈ C.regularOutputs A)
    (step : SolvesExponentialStep P m μ h u v) (hh : 0 < h) (cu : Continuous u) (x : X) :
    v x - u x = h * C.volumeSpeed R v x := by
  have eq := step.log_density model.disks.moments.fixed cu isOpen_univ
    (frame.logDensity model reg) (mem_univ x)
  change C.volumeSpeed R v x / 2 = (v x - u x) / (2 * h) at eq
  field_simp at eq
  linarith

/-- Solve from a single family of approximating equations. Both the
global measure equation and the chart speed refer to the chosen output. -/
theorem HasInteriorApproximation.regular_step [SigmaCompactSpace X] [CompactSpace Y]
    {f : Y → ℝ} (data : C.HasInteriorApproximation A τ μ h f)
    (model : C.HasStokesModel E A τ P m) (frame : C.HasVolumeFrame τ μ R)
    (hh : 0 < h) (cf : Continuous f) :
    ∃ v, SolvesExponentialStep P m μ h (f ∘ C.inclusion) v ∧ v ∈ C.regularOutputs A ∧
      ∀ x, v x - f (C.inclusion x) = h * C.volumeSpeed R v x := by
  obtain ⟨v, lim⟩ := data.limit ⟨model.inducing, model.dense⟩ cf hh
  have cu := cf.comp model.inducing.continuous
  have step := lim.solve model cu.measurable
  exact ⟨v, step, lim.regular.1, frame.increment model lim.regular.1 step hh cu⟩

end MeasureTheory.RegularMassChart
