/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalSolitonDefect
import RicciFlow.Bamler.MetricFlow.ConjugateSupportPair

/-! # The actual scalar shrinking defect on the supported canonical metric flows

The scalar error in almost selfsimilarity uses the physical conjugate kernel.
Projection from the canonical supported pair pushes its distinguished law
to exactly this measure, so its scalar error tends to zero on the original
sources used by the structure theorem.
-/
noncomputable section
open Set Filter MeasureTheory Bamler Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Structure
open scoped Topology ENNReal NNReal Manifold ContDiff
namespace BryantBlueprint
universe u
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}

namespace PhysicalSourceSlabs
variable {R : PhysicalTangentSequence S Q} (B : PhysicalSourceSlabs R)

/-- The supported scalar law in the original-source regularity framework. -/
abbrev supportedPair (j : ℕ) := MetricFlowPair.ofConjugateHeatFlowSupport (B.measures j)

/-- Projecting each supported slice to the physical manifold gives the actual
pole-based conjugate probability, for every nonnegative integrand. -/
theorem lintegral_supported_eq (j : ℕ) (t : physicalWindow j) (F : S.Space → ℝ≥0∞) :
    (∫⁻ y, F y.val ∂((B.supportedPair j).conjugate.probability t).toMeasure) =
      ∫⁻ x, F x ∂conjugateKernelMeasure (R.physicalMetricFamily (B.index j)) (B.normalizedKernel j)
        0 ((S.coords (R.physicalPoleTime (B.index j))).symm (R.physicalPole (B.index j))) t := by
  have h := MetricFlowPair.ofConjugateHeatFlowSupport_map_probability (B.measures j) t
  have he := MeasurableEmbedding.subtype_coe
    (Measure.isClosed_support
      (μ := ((B.measures j).probability t : Measure ((B.flow j).Slice t)))).measurableSet
  have hm := (he.lintegral_map (μ := ((B.supportedPair j).conjugate.probability t).toMeasure)
    (show (B.flow j).Slice t → ℝ≥0∞ from F)).symm
  refine hm.trans ?_
  have h₁ := congrArg (fun ν : Measure ((B.flow j).Slice t) => ∫⁻ x, F x ∂ν) h
  refine h₁.trans ?_
  let w : physicalWindow j := ⟨0,(greatest j).1⟩
  let p := (S.coords (R.physicalPoleTime (B.index j))).symm (R.physicalPole (B.index j))
  exact congrArg (fun ν : Measure S.Space => ∫⁻ x, F x ∂ν)
    (((B.flow j).conjugateHeatKernelOfGreatest_probability (greatest j) p t).trans
      (B.flow_kernel j (v := t) (w := w) t.2.2 p))

/-- The nonnegative differential-bracket error as an observable of a supported
spacetime point, using its true scalar curvature, log-density and entropy. -/
def scalarBracketError (j : ℕ) (r : ℝ) (z : (B.supportedPair j).flow.SpaceTime) : ℝ :=
  let g := R.physicalMetricFamily (B.index j)
  let K := B.normalizedKernel j
  let p := (S.coords (R.physicalPoleTime (B.index j))).symm (R.physicalPole (B.index j))
  |DifferentialGeometry.PDE.RicciFlow.Entropy.perelmanDifferentialBracket (g z.time)
    (0 - (z.time : ℝ)) (kernelPotential g K z.time 0 p) z.point.val -
    pointedNashEntropy g K (0-r^2) 0 p|

theorem lintegral_supported_scalarBracketError (j : ℕ) (r : ℝ) (t : physicalWindow j) :
    (∫⁻ x, ENNReal.ofReal (B.scalarBracketError j r ⟨t,x⟩)
      ∂((B.supportedPair j).conjugate.probability t).toMeasure) =
      selfsimilarScalarError (B.originalSolution j).family.metric (B.normalizedKernel j) 0 r
        ((S.coords (R.physicalPoleTime (B.index j))).symm (R.physicalPole (B.index j))) t := by
  let g := R.physicalMetricFamily (B.index j)
  let p := (S.coords (R.physicalPoleTime (B.index j))).symm (R.physicalPole (B.index j))
  let K := B.normalizedKernel j
  exact B.lintegral_supported_eq j t (fun x => ENNReal.ofReal
    |DifferentialGeometry.PDE.RicciFlow.Entropy.perelmanDifferentialBracket (g t)
      (0 - (t : ℝ)) (kernelPotential g K t 0 p) x - pointedNashEntropy g K (0-r^2) 0 p|)

/-- At every strict physical time the supported differential-bracket observable
is Borel measurable. -/
theorem measurable_scalarBracketError (j : ℕ) (r : ℝ) (t : physicalWindow j) (ht : (t : ℝ) < 0) :
    Measurable (fun x : (B.supportedPair j).flow.Slice t => B.scalarBracketError j r ⟨t,x⟩) := by
  let g := R.physicalMetricFamily (B.index j)
  let p := (S.coords (R.physicalPoleTime (B.index j))).symm (R.physicalPole (B.index j))
  let K := B.normalizedKernel j
  have hI : Icc (t : ℝ) 0 ⊆ physicalWindow j := ordConnected_Ioc.out t.2 (greatest j).1
  have hK := B.rescaled j t 0 ht hI
  have hf := kernelPotential_contMDiff hK le_rfl ht le_rfl p
  have hv : Continuous (fun x : S.Space =>
    |DifferentialGeometry.PDE.RicciFlow.Entropy.perelmanDifferentialBracket (g t) (0 - (t : ℝ))
      (kernelPotential g K t 0 p) x - pointedNashEntropy g K (0-r^2) 0 p|) :=
    ((DifferentialGeometry.PDE.RicciFlow.Entropy.perelmanDifferentialBracket_contMDiff
      (g t) (0 - (t : ℝ)) hf).continuous.sub continuous_const).abs
  exact hv.measurable.comp measurable_subtype_coe

end PhysicalSourceSlabs

/-- A numerical error sequence tending to zero controls the supported original
source errors at every actual index where the strict test time is admitted. -/
theorem EntropyFlatTangent.exists_supported_scalar_error_bound (E : EntropyFlatTangent S Q)
    (B : PhysicalSourceSlabs E.toPhysicalTangentSequence) {r θ t : ℝ} (hr : 0 < r) (hθ : 0 < θ)
    (ht : t ∈ Icc (splittingStart 0 θ r) (splittingEnd 0 θ r)) :
    ∃ err : ℕ → ℝ≥0∞, Tendsto err atTop (𝓝 0) ∧ ∀ n (h : t ∈ physicalWindow n),
      ∫⁻ x, ENNReal.ofReal (B.scalarBracketError n r ⟨⟨t,h⟩,x⟩)
        ∂((B.supportedPair n).conjugate.probability ⟨t,h⟩).toMeasure = err n :=
  ⟨_,(E.tendsto_soliton_defects B hr hθ).2 t ht,fun n h => B.lintegral_supported_scalarBracketError
    n r ⟨t,h⟩⟩

end BryantBlueprint
