/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.MeanClosure
import RicciFlow.Analysis.Elliptic.WeakNode
import RicciFlow.MeasureTheory.Measure.CompactCrossing
import RicciFlow.MeasureTheory.Measure.FixedPortmanteau

/-! # Weak continuity by comparison with perturbed potentials -/

open Set Filter Real
open scoped Topology

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X] [SigmaCompactSpace X]
  {P : Set (X → ℝ)} {m : (X → ℝ) → Measure X} {d : ℕ}

/-- Compact-set comparison followed by the open-set criterion suffices
on the regular locus. Its compactification is absent from this argument. -/
theorem IsLocalFixedMass.weak_of_mixing (h : IsLocalFixedMass P m)
    (mix : HasMixingMass P m d) (sep : HasSeparatingPotentials P)
    (closed : ∀ v : ℕ → X → ℝ, ∀ u, (∀ n, v n ∈ P) → TendstoUniformly v u atTop → u ∈ P) :
    IsWeaklyContinuousMass P m := by
  intro v u hv lim
  have hu := closed v u hv lim
  have : IsFiniteMeasure (m u) := ⟨lt_top_iff_ne_top.mpr (h.finite u hu)⟩
  exact ⟨hu, tendsto_lintegral_of_fixed_mass_of_isOpen (h.finite u hu)
    (fun n => h.mass _ (hv n) _ hu) (h.open_le_liminf mix sep hu hv lim)⟩

/-- A mean description of the admissible class supplies the closure
hypothesis in the comparison proof. -/
theorem IsLocalFixedMass.weak_of_mean_class (h : IsLocalFixedMass P m)
    {Y I : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [T2Space Y]
    [OpensMeasurableSpace Y] {ι : X → Y} {D : I → LeviMean Y}
    (cls : IsMeanClass D ι P) (dense : DenseRange ι) (mix : HasMixingMass P m d)
    (sep : HasSeparatingPotentials P) : IsWeaklyContinuousMass P m :=
  h.weak_of_mixing mix sep fun _ _ => cls.closed dense

end MeasureTheory
