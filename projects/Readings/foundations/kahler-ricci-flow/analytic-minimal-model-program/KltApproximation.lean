/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ResolvedPatches
import RicciFlow.Analysis.Elliptic.FlatSmoothing
import RicciFlow.Analysis.Elliptic.KltProduct

/-! # The estimate inputs common to the two spaces -/

open Filter Real Set
open scoped Topology

namespace MeasureTheory.RegularMassChart

variable {X Y I : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y]
  {d : ℕ} {C : RegularMassChart X Y d} {τ σ : Measure X} {θ : Measure Y}
  {D : I → LeviMean Y} {v : Y → ℝ} {h : ℝ} {V : ℕ → Y → ℝ}

/-- Keep the equation and analytic inputs distinct from uniform bounds.
The same sequence enters the approximate equation and the patch data. -/
def HasResolutionData (C : RegularMassChart X Y d) (D : I → LeviMean Y)
    (τ σ : Measure X) (θ : Measure Y) (h : ℝ) (v : Y → ℝ) (V : ℕ → Y → ℝ) : Prop :=
  (∀ x, map (C.chart x) (𝓝 0) = 𝓝 x) ∧
  ∃ (J : Type) (A : PotentialCover C.inclusion J) (m : (X → ℝ) → Measure X)
    (K L : X → Set (Fin d → ℂ)) (F : X → ℝ),
    C.HasRegularGeometry τ m A ∧ A.ExtendsLocal ∧
    HasPowerContinuity A.admissible (pushRegularMass C.inclusion m) θ ∧
    Measurable F ∧ σ = τ.withDensity (fun x => ENNReal.ofReal (exp (F x))) ∧
    C.HasResolvedPatches V D h K L ∧ C.HasApproximateLaw V h v F

/-- Once the two scalar estimates are known, the same argument works
on the spatial resolution and on its product with the flat curve. -/
theorem HasResolutionData.approximation (data : C.HasResolutionData D τ σ θ h v V)
    (hh : 0 < h) (density : HasHigherDensity (σ.map C.inclusion) θ)
    (estimate : ∃ U : ℝ, ∀ j x, |V j (C.inclusion x)| ≤ U) :
    C.HasInteriorApproximation D τ σ h v := by
  obtain ⟨charts, J, A, m, K, L, F, reg, ext, cont, mf, ref, patches, law⟩ := data
  obtain ⟨U, bound⟩ := estimate
  obtain ⟨est, margins⟩ := patches.estimates hh bound
  refine ⟨charts, J, A, m, θ, V, K, L, -U, U, F, reg, ext, cont, density, mf, ref, est,
    ?_, margins, law⟩
  rintro j _ ⟨x, rfl⟩
  exact abs_le.mp (bound j x)

/-- Input for a fixed spatial equation with positive time step. -/
def HasSpatialData (C : RegularMassChart X Y d) (D : I → LeviMean Y)
    (τ σ : Measure X) (θ : Measure Y) (h : ℝ) (v : Y → ℝ) : Prop :=
  ∃ V, C.HasResolutionData D τ σ θ h v V ∧ HasSpatialSmoothing (fun j => V j ∘ C.inclusion) h

/-- The ambient density and the normalized smooth references play
different roles in this implication. -/
theorem HasSpatialData.approximation (data : C.HasSpatialData D τ σ θ h v)
    (volume : HasKltVolume C.inclusion σ θ) (hh : 0 < h) :
    C.HasInteriorApproximation D τ σ h v := by
  obtain ⟨V, localData, spatial⟩ := data
  exact localData.approximation hh volume.higher (spatial.bound hh)

end MeasureTheory.RegularMassChart
