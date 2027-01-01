/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairQuotient
/-! # Singleton slices of metric flow pairs and their quotient classes -/
open MeasureTheory ProbabilityTheory Set
universe u
namespace Bamler.MetricFlowPair
variable {I J K : Set ℝ}
/-- The actual slice at t consists of one point; nonemptiness follows from its probability. -/
def HasSingletonSlice (P : MetricFlowPair.{u} I) (t : ℝ) : Prop :=
  ∃ ht : t ∈ P.times, Subsingleton (P.flow.Slice ⟨t, ht⟩)
/-- An actual pair isometry preserves the singleton-slice property on its common domain. -/
theorem AEIsometry.hasSingletonSlice_iff {P : MetricFlowPair.{u} I}
    {Q : MetricFlowPair.{u} K} (φ : AEIsometry P Q) (t : φ.times) :
    P.HasSingletonSlice t ↔ Q.HasSingletonSlice t := by
  let j : P.flow.Slice ⟨t, φ.subset_left t.2⟩ ≃ᵢ
      Q.flow.Slice ⟨t, φ.subset_right t.2⟩ := φ.iso.slice t
  constructor
  · rintro ⟨_, hP⟩
    let : Subsingleton (P.flow.Slice ⟨t, φ.subset_left t.2⟩) := hP
    exact ⟨φ.subset_right t.2, ⟨fun x y => j.symm.injective (Subsingleton.elim _ _)⟩⟩
  · rintro ⟨_, hQ⟩
    let : Subsingleton (Q.flow.Slice ⟨t, φ.subset_right t.2⟩) := hQ
    exact ⟨φ.subset_left t.2, ⟨fun x y => j.injective (Subsingleton.elim _ _)⟩⟩
/-- A singleton slice is invariant under equivalence retaining that time. -/
theorem IsAEIsometricOn.hasSingletonSlice_iff {P : MetricFlowPair.{u} I}
    {Q : MetricFlowPair.{u} K} (h : P.IsAEIsometricOn Q J) {t : ℝ} (ht : t ∈ J) :
    P.HasSingletonSlice t ↔ Q.HasSingletonSlice t := by
  obtain ⟨φ, hφ⟩ := h
  exact φ.hasSingletonSlice_iff ⟨t, hφ ht⟩
end Bamler.MetricFlowPair
namespace Bamler.MetricFlowPairSpace
variable {I J : Set ℝ}
/-- The singleton-slice property descends at retained times. When t is the
maximum of I, its truth set is the source subclass F_I^{J,*} (Definition5.2). -/
def HasSingletonSlice (q : MetricFlowPairSpace.{u} I J) (t : ℝ) (ht : t ∈ J) : Prop :=
  Quotient.liftOn q (fun P => P.1.HasSingletonSlice t)
    (fun _ _ h => propext (MetricFlowPair.IsAEIsometricOn.hasSingletonSlice_iff h ht))
/-- The quotient singleton-slice property is exactly the representative property. -/
theorem hasSingletonSlice_ofPair (P : MetricFlowPair.{u} I)
    (hP : P.IsFullyDefinedOn J) (t : ℝ) (ht : t ∈ J) :
    (ofPair P hP).HasSingletonSlice t ht ↔ P.HasSingletonSlice t := Iff.rfl
end Bamler.MetricFlowPairSpace
