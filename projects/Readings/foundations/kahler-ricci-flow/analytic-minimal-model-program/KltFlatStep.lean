/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.KltApproximation

/-! # The product estimate at a positive step -/

open Real

namespace MeasureTheory.RegularMassChart

variable {X Y I : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] {d : ℕ} {ι : X → Y}
  {σ : Measure X} {θ : Measure Y} {h p : ℝ}

variable {C : RegularMassChart (X × AddCircle p × AddCircle p)
    (Y × AddCircle p × AddCircle p) d}
  {τ : Measure (X × AddCircle p × AddCircle p)} {ν : Measure (AddCircle p × AddCircle p)}
  {D : I → LeviMean (Y × AddCircle p × AddCircle p)} {v : Y × AddCircle p × AddCircle p → ℝ}

/-- The smooth product equations use the same torus measure as the
two limiting volumes. The old potential v need not split. -/
def HasFlatData (C : RegularMassChart (X × AddCircle p × AddCircle p)
    (Y × AddCircle p × AddCircle p) d)
    (D : I → LeviMean (Y × AddCircle p × AddCircle p))
    (τ : Measure (X × AddCircle p × AddCircle p)) (σ : Measure X) (θ : Measure Y)
    (ν : Measure (AddCircle p × AddCircle p))
    (h : ℝ) (v : Y × AddCircle p × AddCircle p → ℝ) : Prop :=
  ∃ V, C.HasResolutionData D τ (σ.prod ν) (θ.prod ν) h v V ∧
    HasFlatSmoothing (fun j => V j ∘ C.inclusion) h ν

/-- Lift the integrability estimate and the reference separately.
The interior calculation then runs in the full product dimension. -/
theorem HasFlatData.approximation [SFinite σ] [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]
    (data : C.HasFlatData D τ σ θ ν h v) (volume : HasKltVolume ι σ θ)
    (incl : ∀ x, C.inclusion x = (ι x.1, x.2)) (hh : 0 < h) :
    C.HasInteriorApproximation D τ (σ.prod ν) h v := by
  obtain ⟨V, localData, flat⟩ := data
  exact localData.approximation hh (volume.product ν incl) (flat.bound hh)

end MeasureTheory.RegularMassChart
