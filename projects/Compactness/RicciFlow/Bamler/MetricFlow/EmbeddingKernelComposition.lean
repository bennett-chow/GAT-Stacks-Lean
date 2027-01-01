/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.FlowIsometry
import Mathlib.Probability.Kernel.Composition.CompMap
/-! # Kernel reproduction through original slices of a flow extension -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow
/-- Pull back the source points of an extended flow's kernels through the old
slice isometries. Reproduction through any original intermediate time survives,
including when the earlier target slice is newly added. -/
theorem kernel_comp_comap_of_flow_embedding
    {I J : Set ℝ} (F : MetricFlow.{u} I) (P : MetricFlow.{u} J)
    (hIJ : I ⊆ J) (f : FlowIsometricEmbedding F P hIJ)
    (S : J) (R T : I) (hSR : (S : ℝ) ≤ R) (hRT : R ≤ T) :
    (P.kernel S ⟨R, hIJ R.property⟩ hSR).comap
        (f.slice R) (f.slice R).continuous.measurable ∘ₖ F.kernel R T hRT =
      (P.kernel S ⟨T, hIJ T.property⟩ (hSR.trans hRT)).comap
        (f.slice T) (f.slice T).continuous.measurable := by
  let eR : F.Slice R → P.Slice ⟨R, hIJ R.property⟩ := f.slice R
  let eT : F.Slice T → P.Slice ⟨T, hIJ T.property⟩ := f.slice T
  have hmR : Measurable eR := (f.slice R).continuous.measurable
  have hmT : Measurable eT := (f.slice T).continuous.measurable
  let η := P.kernel S ⟨R, hIJ R.property⟩ hSR
  let ρ := P.kernel ⟨R, hIJ R.property⟩ ⟨T, hIJ T.property⟩ hRT
  have he : (F.kernel R T hRT).map eR = ρ.comap eT hmT := by
    apply Kernel.ext
    intro z
    exact (Kernel.map_apply _ hmR z).trans (f.map_kernel R T hRT z)
  change η.comap eR hmR ∘ₖ F.kernel R T hRT =
    (P.kernel S ⟨T, hIJ T.property⟩ (hSR.trans hRT)).comap eT hmT
  calc
    _ = η ∘ₖ (F.kernel R T hRT).map eR := (Kernel.comp_map _ _ hmR).symm
    _ = η ∘ₖ ρ.comap eT hmT := congrArg (fun k => η ∘ₖ k) he
    _ = η ∘ₖ (ρ ∘ₖ Kernel.deterministic eT hmT) :=
      congrArg (fun k => η ∘ₖ k) (Kernel.comp_deterministic_eq_comap ρ hmT).symm
    _ = (η ∘ₖ ρ) ∘ₖ Kernel.deterministic eT hmT := (Kernel.comp_assoc _ _ _).symm
    _ = (η ∘ₖ ρ).comap eT hmT := Kernel.comp_deterministic_eq_comap _ hmT
    _ = _ := congrArg (fun k => k.comap eT hmT) (P.kernel_comp S _ _ hSR hRT)

end Bamler.MetricFlow
