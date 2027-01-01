/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the regular solution with its resolution trace.
-/
import PositiveConcavity
import RegularUniform
import DifferentialGeometry.Analysis.Integration.Measure.OpenSubtype

/-! # Uniform trace on the resolution open with its smooth volume

Use the restriction of a fixed smooth metric on the compact resolution
to measure convergence and dominate local averages. The measure in the
scalar equation is a separate datum. Only the prescribed initial value
needs to be continuous on the whole resolution.
-/

noncomputable section
open Bundle Manifold ComplexManifold ComplexManifold.PotentialCurrent Set MeasureTheory Filter
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (Ω : TopologicalSpace.Opens M) : MeasurableSpace Ω := borel Ω
private local instance (Ω : TopologicalSpace.Opens M) : BorelSpace Ω := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

/-- Inclusion pushes the smooth volume on the open to the restriction of
the finite volume on the resolution. Every nonempty open has positive volume. -/
theorem open_volume_measure (h : SmoothRiemannianMetric II M) (Ω : TopologicalSpace.Opens M)
    [SigmaCompactSpace Ω] :
    let ν := riemannianVolumeMeasure II Ω (h.restrictOpen Ω)
    IsFiniteMeasure ν ∧ ν.IsOpenPosMeasure := by
  intro ν
  refine ⟨?_, riemannianVolumeMeasure_isOpenPosMeasure (h.restrictOpen Ω)⟩
  let : IsFiniteMeasure (riemannianVolumeMeasure II M h) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace h
  have hm : AEMeasurable (Subtype.val : Ω → M) ν :=
    continuous_subtype_val.measurable.aemeasurable
  apply (Measure.isFiniteMeasure_map_iff hm).mp
  unfold ν
  rw [map_riemannianVolumeMeasure_restrictOpen h Ω]
  infer_instance

/-- A trace in measure on the resolution open suffices. The equation and
the comparison poles supply corrected concavity, and the proper slab
bounds come from the same positive solution. -/
theorem open_volume_trace (h : SmoothRiemannianMetric II M) (Ω : TopologicalSpace.Opens M)
    [SigmaCompactSpace Ω] {T : ℝ} {A χ : Form E Ω 2} {μ : Measure Ω}
    {φ : ℝ → C^∞⟮II, Ω; ℝ⟯} {g : ℝ → SmoothRiemannianMetric II Ω}
    (hT : 0 < T) (sol : PositiveSolution T A χ μ φ g)
    (poles : ∀ r ∈ Ioo 0 T, ∃ L : C^∞⟮II, Ω; ℝ⟯, (∀ z : ℝ, IsCompact {x | z ≤ L x}) ∧
      (∀ x, L x ≤ 0) ∧ ∀ x, ∀ u : TangentSpace II x, let e := ![u, J x u]
        0 ≤ A x e + r * χ x e + manifoldDdc J L L.contMDiff x e)
    {U : M → ℝ} (hU : Continuous U)
    (trace : TendstoInMeasure (riemannianVolumeMeasure II Ω (h.restrictOpen Ω))
      (fun t (x : Ω) => φ t x) (𝓝[>] (0 : ℝ)) (U ∘ Subtype.val))
    (means : HasCorrectedMeans (𝓝[>] (0 : ℝ)) (Subtype.val : Ω → M)
      (riemannianVolumeMeasure II Ω (h.restrictOpen Ω)) (fun t _ x => φ t x)) :
    ∃ ε : ℝ → ℝ, Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x : Ω, |φ t x - U x.val| ≤ ε t := by
  let ν := riemannianVolumeMeasure II Ω (h.restrictOpen Ω)
  let : IsFiniteMeasure ν := (open_volume_measure h Ω).1
  let : ν.IsOpenPosMeasure := (open_volume_measure h Ω).2
  exact regular_uniform (F := fun t x => φ t x) (μ := ν) (d := (Module.finrank ℝ E : ℝ))
    hT (Subtype.val : Ω → M) continuous_subtype_val hU
    (fun t _ => (φ t).contMDiff.continuous) sol.2.1
    (positive_concavity hT sol poles) trace means

end MMPCheck
end
