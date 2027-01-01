/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDensityPower
import RicciFlow.Geometry.Flow.RicciFlow.NativeTerminalBalls
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingVolume

/-! # Hölder control of physical events by the ambient measure -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

/-- Pull the ambient density power bound back to events in the
open carrying the physical terminal measure. -/
def nativeDiscMarkingMassContract : Prop :=
  ∀ {G R : Type*} [MeasurableSpace G] [MeasurableSpace R]
    (i : G → R) (μ : Measure G) (η : Measure R) [IsFiniteMeasure η] (p : ℝ) (H : R → ℝ),
    MeasurableEmbedding i → 1 < p → (∀ x, 0 ≤ H x) → MemLp H (ENNReal.ofReal p) η →
    μ.map i ≤ η.withDensity (fun x => ENNReal.ofReal (H x)) →
    let ρ := η.comap i
    IsFiniteMeasure ρ ∧ IsFiniteMeasure μ ∧
      ∃ D θ : ℝ, 0 ≤ D ∧ 0 < θ ∧
        ∀ B : Set G, MeasurableSet B → μ.real B ≤ D * ρ.real B ^ θ

/-- Domination suffices. Take the image of each measurable event
before applying the fixed ambient Hölder inequality. -/
theorem native_disc_marking_mass : nativeDiscMarkingMassContract := by
  intro G R _ _ i μ η _ p H hj hp hH hi hdom ρ
  have hρ (s) (hs : MeasurableSet s) : ρ s = η (i '' s) :=
    Measure.comap_apply i hj.injective (fun _ => hj.measurableSet_image.mpr) η hs
  let ν := η.withDensity (fun x => ENNReal.ofReal (H x))
  have hi₁ : Integrable H η := hi.integrable (by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp.le)
  have hν : IsFiniteMeasure ν := by
    constructor
    unfold ν
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi₁ (ae_of_all _ hH)]
    exact ENNReal.ofReal_lt_top
  have hle (s : Set G) : μ s ≤ ν (i '' s) :=
    (Measure.le_map_apply_image hj.measurable.aemeasurable _).trans (hdom _)
  have hpq := Real.HolderConjugate.conjExponent hp
  obtain ⟨C, hC, hevent⟩ := native_density_power η p _ H hpq hH hi
  refine ⟨⟨by rw [hρ _ MeasurableSet.univ]; exact measure_lt_top _ _⟩,
    ⟨(hle _).trans_lt (measure_lt_top _ _)⟩, C, _, hC, one_div_pos.mpr hpq.right_pos, ?_⟩
  intro s hs
  rw [measureReal_def ρ, hρ s hs]
  exact (ENNReal.toReal_mono (measure_ne_top ν _) (hle s)).trans
    (hevent _ (hj.measurableSet_image.mpr hs))

end DifferentialGeometry.PDE.RicciFlow
end
