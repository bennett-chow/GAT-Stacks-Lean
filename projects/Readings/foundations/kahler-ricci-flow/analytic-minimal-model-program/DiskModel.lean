/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.CoordinatePatch
import RicciFlow.Analysis.Elliptic.MomentModel

/-! # A mass model with geometric disk data -/

open Set Real Topology Filter
open scoped ContDiff

namespace MeasureTheory.RegularMassChart

variable {X Y I : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] {n : ℕ}

/-- Keep the smooth volume law and the measure assumptions. Replace
the coordinate moments and shifted-test assertions by the geometry
of holomorphic disks and the lower bound on the scale primitive. -/
structure HasDiskModel (C : RegularMassChart X Y n)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : I → LeviMean Y) (τ : Measure X) (P : Set (X → ℝ))
    (m : (X → ℝ) → Measure X) : Prop where
  inducing : IsInducing C.inclusion
  dense : DenseRange C.inclusion
  admissible : IsMeanClass D C.inclusion P
  centers : ∀ x, Tendsto (C.inclusion ∘ C.chart x) (𝓝 0) (𝓝 (C.inclusion x))
  reference : ∃ a : Y → ℝ, Continuous a ∧ ∀ y ∈ range C.inclusion, HasStrictMeans D y a
  volume : ∀ f : Y → ℝ, Continuous f → (∀ y ∈ range C.inclusion, HasStrictMeans D y f) →
    (∀ x, ContDiffAt ℝ ∞ ((f ∘ C.inclusion) ∘ C.chart x) 0) →
    f ∘ C.inclusion ∈ P ∧ (∀ x v, 0 ≤ (C.spatialMatrix (f ∘ C.inclusion) x).chartValue v) ∧
      Measurable (fun x => (C.spatialMatrix (f ∘ C.inclusion) x).topCoefficient) ∧
      m (f ∘ C.inclusion) = τ.withDensity fun x =>
        ENNReal.ofReal (C.spatialMatrix (f ∘ C.inclusion) x).topCoefficient
  patches : HasDiskCover E D C.inclusion (fun x => C.inclusion ∘ C.chart x) (range C.inclusion)
  finite : ∀ u ∈ P, m u univ ≠ ⊤
  mass : ∀ u ∈ P, ∀ v ∈ P, m u univ = m v univ
  locality : ∀ u ∈ P, ∀ v ∈ P, ∀ U, IsOpen U → EqOn u v U → m u U = m v U
  invariant : ∀ u ∈ P, ∀ t : ℝ, m (fun x => u x + t) = m u
  mixed : HasMixingMass P m n

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : RegularMassChart X Y n}
  {P : Set (X → ℝ)} {m : (X → ℝ) → Measure X} {τ : Measure X} {D : I → LeviMean Y}

/-- Each patch uses one family of disks for both analytic requirements. -/
theorem HasDiskModel.moments [T2Space Y] [BorelSpace Y] [CompleteSpace E]
    (model : C.HasDiskModel E D τ P m) : C.HasMomentModel E D τ P m :=
  ⟨model.inducing, model.dense, model.admissible, model.centers, model.reference,
    model.volume, model.patches.moments, model.finite, model.mass, model.locality,
    model.invariant, model.mixed⟩

end MeasureTheory.RegularMassChart
