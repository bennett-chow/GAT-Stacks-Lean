/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.EntropyFlatTangent
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RepresentativeSequence

/-! # The entropy-flat sequence under replacement of the limiting representative -/
noncomputable section
open Set Filter MeasureTheory Bamler TopologicalSpace
open scoped Topology ENNReal NNReal
namespace BryantBlueprint.EntropyFlatTangent
universe u
open MetricFlowPair Bamler.SmoothFlow
variable {S : ClosedFlowSource.{u}} {Q V : MetricFlowPair.{u} (Iic (0 : ℝ))}
attribute [local instance] PhysicalTangentSequence.scale_ne PhysicalTangentSequence.secondScale_ne

/-- Changing to an almost-always isometric representative that retains the
terminal pole preserves the same original indices, kernels and limiting entropy. -/
theorem nonempty_of_tangent_isometry (E : EntropyFlatTangent S Q) (e : Q.AEIsometry V)
    (hz : 0 ∈ e.times) : ∃ E' : EntropyFlatTangent S V, E'.entropy = E.entropy := by
  let R := E.toPhysicalTangentSequence
  let W := rescaledPairFamily (fun n =>
    (S.flow.rescaledPointedPair (R.time n) (R.pole n) (R.scale n)).pointedPast
      ⟨R.secondTime, R.actual n⟩ (R.secondPole n)) R.secondTime V R.secondScale
  obtain ⟨D,hc,hs,ht,hconv⟩ := R.converges.exists_representative_correspondence
    ordConnected_Iic W (fun _ => rfl) e
  let R' : PhysicalTangentSequence S V := { R with
    terminal := (e.hasSingletonSlice_iff ⟨0,hz⟩).mp R.terminal, correspondence := D
    complete := hc, separable := hs, times_eq := ht, converges := hconv }
  exact ⟨⟨R',E.entropy,E.kernel,E.original,E.flat⟩,rfl⟩

/-- Both the almost-everywhere geometry and the canonical source entropies survive
the choice of a future-continuous representative on the full closed half-line. -/
theorem exists_realized_futureContinuous_tangent (E : EntropyFlatTangent S Q) :
    ∃ (V : MetricFlowPair.{u} (Iic (0 : ℝ))) (e : Q.AEIsometry V),
      0 ∈ e.times ∧ (∃ E' : EntropyFlatTangent S V, E'.entropy = E.entropy) ∧
      V.times = Iic 0 ∧ V.HasSingletonSlice 0 ∧ V.flow.IsHConcentrated (bamlerHn 4) ∧
      V.flow.IsFutureContinuous ∧ ∀ t : V.times, V.conjugate.variance t ≤
        ENNReal.ofReal ((bamlerHn 4 : ℝ) * -(t : ℝ)) := by
  obtain ⟨V,e,hz,hV,hVz,hc,hf,hv⟩ := E.toPhysicalTangentSequence.exists_futureContinuous_tangent
  exact ⟨V,e,hz,E.nonempty_of_tangent_isometry e hz,hV,hVz,hc,hf,hv⟩

end BryantBlueprint.EntropyFlatTangent
