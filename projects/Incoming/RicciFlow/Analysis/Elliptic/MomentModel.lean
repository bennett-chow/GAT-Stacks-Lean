/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ChartSeparation

/-! # A chart model giving the spatial approximations and the weak mass law -/

open Set Real Topology Filter
open scoped ContDiff

namespace MeasureTheory.RegularMassChart

variable {X Y I : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] {n : ℕ}

/-- The remaining geometric data for a mass operator. The weak tests
describe the entire admissible class. Only a smooth volume formula is
required, together with locality, the mass and mixing laws. -/
structure HasMomentModel (C : RegularMassChart X Y n)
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
  patches : HasMomentCover E D C.inclusion (fun x => C.inclusion ∘ C.chart x) (range C.inclusion)
  finite : ∀ u ∈ P, m u univ ≠ ⊤
  mass : ∀ u ∈ P, ∀ v ∈ P, m u univ = m v univ
  locality : ∀ u ∈ P, ∀ v ∈ P, ∀ U, IsOpen U → EqOn u v U → m u U = m v U
  invariant : ∀ u ∈ P, ∀ t : ℝ, m (fun x => u x + t) = m u
  mixed : HasMixingMass P m n

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : RegularMassChart X Y n}
  {P : Set (X → ℝ)} {m : (X → ℝ) → Measure X} {τ : Measure X} {D : I → LeviMean Y}

/-- Global mean tests include the tests in any one neighborhood. -/
theorem HasMomentModel.means (h : C.HasMomentModel E D τ P m) : C.HasMeanData D τ P m := by
  refine ⟨h.centers, ?_, h.reference, h.volume⟩
  intro u hu
  obtain ⟨f, cf, rep, all⟩ := (h.admissible u).mp hu
  exact ⟨f, cf, rep, fun _ _ => ⟨univ, univ_mem, cf.continuousOn, fun i _ => all i⟩⟩

variable [T2Space Y] [OpensMeasurableSpace Y]

/-- Derive continuity and stability under translations and maxima
from the test description. -/
theorem HasMomentModel.fixed (h : C.HasMomentModel E D τ P m) : IsLocalFixedMass P m := by
  refine ⟨?_, h.finite, h.mass, h.locality,
    fun u hu t => ⟨h.admissible.translate hu t, h.invariant u hu t⟩,
    fun _ hu _ hv => h.admissible.maximum hu hv⟩
  intro u hu
  obtain ⟨f, cf, rfl, _⟩ := (h.admissible u).mp hu
  exact cf.comp h.inducing.continuous

variable [FiniteDimensional ℝ E]

/-- The sequence for evaluating the mass on separated potentials. -/
theorem HasMomentModel.spatial [CompactSpace Y] (h : C.HasMomentModel E D τ P m) :
    C.HasDenseSpatialVolumes τ P m := by
  obtain ⟨_, _, _, rich⟩ := h.patches.richberg
  exact h.means.dense rich

/-- The same patch geometry, now used to separate compact sets,
supplies weak continuity. -/
theorem HasMomentModel.weak [BorelSpace X] [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X]
    [SigmaCompactSpace X] (h : C.HasMomentModel E D τ P m) : IsWeaklyContinuousMass P m :=
  h.means.weak_of_cover h.fixed h.inducing h.dense h.admissible h.mixed h.patches

end MeasureTheory.RegularMassChart
