/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscOpenLength

/-! # Restriction of physical densities across a full open -/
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

/-- A measure-preserving embedding identifies all real L² classes
by actual restriction and transports their positive density measures. -/
def nativeDiscOpenTransportContract : Prop :=
  ∀ {U Y : Type*} [MeasurableSpace U] [MeasurableSpace Y]
    (μ : Measure U) (ν : Measure Y) (i : U → Y),
    MeasurableEmbedding i → MeasurePreserving i μ ν →
    ∃ R : Lp ℝ 2 ν ≃ₗᵢ[ℝ] Lp ℝ 2 μ,
      ∀ k, (R k : U → ℝ) =ᵐ[μ] (fun x => k (i x)) ∧
        (nativeRowMeasure μ (R k)).map i = nativeRowMeasure ν k

/-- Extend representatives arbitrarily by zero outside the embedding.
Their pulled-back classes and density measures are independent of the extension. -/
theorem native_disc_open_transport : nativeDiscOpenTransportContract := by
  intro U Y _ _ μ ν i hi hp
  let R : Lp ℝ 2 ν →ₗᵢ[ℝ] Lp ℝ 2 μ := Lp.compMeasurePreservingₗᵢ ℝ i hp
  have he (k : Lp ℝ 2 ν) : (R k : U → ℝ) =ᵐ[μ] k ∘ i :=
    Lp.coeFn_compMeasurePreserving k hp
  have hs : Function.Surjective R := by
    intro f
    let g : Y → ℝ := Function.extend i (f : U → ℝ) 0
    have he' : g ∘ i = (f : U → ℝ) := funext fun x => hi.injective.extend_apply _ _ x
    have hg : MemLp g 2 ν := by
      rw [← hp.map_eq, hi.memLp_map_measure_iff, he']
      exact Lp.memLp f
    refine ⟨hg.toLp g, ?_⟩
    apply Lp.ext
    exact (he _).trans (((hp.quasiMeasurePreserving.ae_eq_comp hg.coeFn_toLp)).trans
      (EventuallyEq.of_eq he'))
  refine ⟨LinearIsometryEquiv.ofSurjective R hs, ?_⟩
  rw [LinearIsometryEquiv.coe_ofSurjective]
  intro k
  refine ⟨he k, ?_⟩
  ext s hmeas
  rw [hi.map_apply, nativeRowMeasure, nativeRowMeasure, withDensity_apply _ (hi.measurable hmeas),
    withDensity_apply _ hmeas]
  have he' : ν.restrict s = (μ.restrict (i ⁻¹' s)).map i := by
    rw [← hp.map_eq, hi.restrict_map]
  rw [he', hi.lintegral_map]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (he k)] with x hx
  exact congrArg ENNReal.ofReal hx

end DifferentialGeometry.PDE.RicciFlow
end
