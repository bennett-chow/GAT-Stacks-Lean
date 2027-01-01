/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorChiralDiracExchange

/-! # Closed original chiral sectors with dense original native projected sections -/
public section
noncomputable section
open Bundle
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (s : TangentSpinLift I M)

/-- The actual positive sector inside the original L2 completion:
exactly those elements whose opposite original projection vanishes. -/
@[expose] def spinorL2PositiveSubspace : Submodule ℂ s.SpinorL2 :=
  s.spinorL2Negative.ker

instance spinorL2PositiveSubspaceComplete : CompleteSpace s.spinorL2PositiveSubspace :=
  inferInstanceAs (CompleteSpace s.spinorL2Negative.ker)

/-- Membership is equivalently being fixed by the original same-chirality projection. -/
theorem mem_spinorL2PositiveSubspace_iff (u : s.SpinorL2) :
    u ∈ s.spinorL2PositiveSubspace ↔ s.spinorL2Positive u = u := by
  change s.spinorL2Negative u = 0 ↔ s.spinorL2Positive u = u
  constructor
  · intro h
    have he := s.spinorL2Positive_add_negative u
    simpa only [h, zero_add, add_zero] using he
  · intro h
    rw [← h]
    exact s.spinorL2Negative_positive u

/-- The original bounded projection, with its proved actual chiral codomain. -/
@[expose] def spinorL2PositiveProjection : s.SpinorL2 →L[ℂ] s.spinorL2PositiveSubspace :=
  s.spinorL2Positive.codRestrict s.spinorL2PositiveSubspace
    (fun u => s.spinorL2Negative_positive u)

/-- The subspace projection retains exactly the original underlying value. -/
theorem spinorL2PositiveProjection_apply (u : s.SpinorL2) :
    (s.spinorL2PositiveProjection u : s.SpinorL2) = s.spinorL2Positive u := rfl

/-- Every actual chiral completion element is fixed by the projection onto its sector. -/
theorem spinorL2PositiveProjection_subtype (u : s.spinorL2PositiveSubspace) :
    s.spinorL2PositiveProjection (u : s.SpinorL2) = u := by
  apply Subtype.ext
  exact (s.mem_spinorL2PositiveSubspace_iff u).mp u.property

/-- This sector is the actual projection range, not a replacement completion. -/
theorem range_spinorL2Positive : s.spinorL2Positive.range = s.spinorL2PositiveSubspace := by
  ext u
  constructor
  · rintro ⟨v, rfl⟩
    exact s.spinorL2Negative_positive v
  · intro hu
    exact ⟨u, (s.mem_spinorL2PositiveSubspace_iff u).mp hu⟩

/-- The projected original native sections are dense in precisely this closed sector. -/
theorem denseRange_spinorL2PositiveProjection_embedding :
    DenseRange (fun ψ : s.SmoothSpinorL2 =>
      s.spinorL2PositiveProjection (s.spinorL2Embedding ψ)) := by
  have hs : Function.Surjective s.spinorL2PositiveProjection := fun u =>
    ⟨u, s.spinorL2PositiveProjection_subtype u⟩
  exact hs.denseRange.comp s.denseRange_spinorL2Embedding
    s.spinorL2PositiveProjection.continuous

/-- The actual negative sector inside the original L2 completion:
exactly those elements whose opposite original projection vanishes. -/
@[expose] def spinorL2NegativeSubspace : Submodule ℂ s.SpinorL2 :=
  s.spinorL2Positive.ker

instance spinorL2NegativeSubspaceComplete : CompleteSpace s.spinorL2NegativeSubspace :=
  inferInstanceAs (CompleteSpace s.spinorL2Positive.ker)

/-- Membership is equivalently being fixed by the original same-chirality projection. -/
theorem mem_spinorL2NegativeSubspace_iff (u : s.SpinorL2) :
    u ∈ s.spinorL2NegativeSubspace ↔ s.spinorL2Negative u = u := by
  change s.spinorL2Positive u = 0 ↔ s.spinorL2Negative u = u
  constructor
  · intro h
    have he := s.spinorL2Positive_add_negative u
    simpa only [h, zero_add, add_zero] using he
  · intro h
    rw [← h]
    exact s.spinorL2Positive_negative u

/-- The original bounded projection, with its proved actual chiral codomain. -/
@[expose] def spinorL2NegativeProjection : s.SpinorL2 →L[ℂ] s.spinorL2NegativeSubspace :=
  s.spinorL2Negative.codRestrict s.spinorL2NegativeSubspace
    (fun u => s.spinorL2Positive_negative u)

/-- The subspace projection retains exactly the original underlying value. -/
theorem spinorL2NegativeProjection_apply (u : s.SpinorL2) :
    (s.spinorL2NegativeProjection u : s.SpinorL2) = s.spinorL2Negative u := rfl

/-- Every actual chiral completion element is fixed by the projection onto its sector. -/
theorem spinorL2NegativeProjection_subtype (u : s.spinorL2NegativeSubspace) :
    s.spinorL2NegativeProjection (u : s.SpinorL2) = u := by
  apply Subtype.ext
  exact (s.mem_spinorL2NegativeSubspace_iff u).mp u.property

/-- This sector is the actual projection range, not a replacement completion. -/
theorem range_spinorL2Negative : s.spinorL2Negative.range = s.spinorL2NegativeSubspace := by
  ext u
  constructor
  · rintro ⟨v, rfl⟩
    exact s.spinorL2Positive_negative v
  · intro hu
    exact ⟨u, (s.mem_spinorL2NegativeSubspace_iff u).mp hu⟩

/-- The projected original native sections are dense in precisely this closed sector. -/
theorem denseRange_spinorL2NegativeProjection_embedding :
    DenseRange (fun ψ : s.SmoothSpinorL2 =>
      s.spinorL2NegativeProjection (s.spinorL2Embedding ψ)) := by
  have hs : Function.Surjective s.spinorL2NegativeProjection := fun u =>
    ⟨u, s.spinorL2NegativeProjection_subtype u⟩
  exact hs.denseRange.comp s.denseRange_spinorL2Embedding
    s.spinorL2NegativeProjection.continuous

/-- The actual positive sector inside the original H1 completion:
exactly those elements whose opposite original projection vanishes. -/
@[expose] def spinorH1PositiveSubspace : Submodule ℂ s.SpinorH1 :=
  s.spinorH1Negative.ker

instance spinorH1PositiveSubspaceComplete : CompleteSpace s.spinorH1PositiveSubspace :=
  inferInstanceAs (CompleteSpace s.spinorH1Negative.ker)

/-- Membership is equivalently being fixed by the original same-chirality projection. -/
theorem mem_spinorH1PositiveSubspace_iff (u : s.SpinorH1) :
    u ∈ s.spinorH1PositiveSubspace ↔ s.spinorH1Positive u = u := by
  change s.spinorH1Negative u = 0 ↔ s.spinorH1Positive u = u
  constructor
  · intro h
    have he := s.spinorH1Positive_add_negative u
    simpa only [h, zero_add, add_zero] using he
  · intro h
    rw [← h]
    exact s.spinorH1Negative_positive u

/-- The original bounded projection, with its proved actual chiral codomain. -/
@[expose] def spinorH1PositiveProjection : s.SpinorH1 →L[ℂ] s.spinorH1PositiveSubspace :=
  s.spinorH1Positive.codRestrict s.spinorH1PositiveSubspace
    (fun u => s.spinorH1Negative_positive u)

/-- The subspace projection retains exactly the original underlying value. -/
theorem spinorH1PositiveProjection_apply (u : s.SpinorH1) :
    (s.spinorH1PositiveProjection u : s.SpinorH1) = s.spinorH1Positive u := rfl

/-- Every actual chiral completion element is fixed by the projection onto its sector. -/
theorem spinorH1PositiveProjection_subtype (u : s.spinorH1PositiveSubspace) :
    s.spinorH1PositiveProjection (u : s.SpinorH1) = u := by
  apply Subtype.ext
  exact (s.mem_spinorH1PositiveSubspace_iff u).mp u.property

/-- This sector is the actual projection range, not a replacement completion. -/
theorem range_spinorH1Positive : s.spinorH1Positive.range = s.spinorH1PositiveSubspace := by
  ext u
  constructor
  · rintro ⟨v, rfl⟩
    exact s.spinorH1Negative_positive v
  · intro hu
    exact ⟨u, (s.mem_spinorH1PositiveSubspace_iff u).mp hu⟩

/-- The projected original native sections are dense in precisely this closed sector. -/
theorem denseRange_spinorH1PositiveProjection_embedding :
    DenseRange (fun ψ : s.SmoothSpinorH1 =>
      s.spinorH1PositiveProjection (s.spinorH1Embedding ψ)) := by
  have hs : Function.Surjective s.spinorH1PositiveProjection := fun u =>
    ⟨u, s.spinorH1PositiveProjection_subtype u⟩
  exact hs.denseRange.comp s.denseRange_spinorH1Embedding
    s.spinorH1PositiveProjection.continuous

/-- The actual negative sector inside the original H1 completion:
exactly those elements whose opposite original projection vanishes. -/
@[expose] def spinorH1NegativeSubspace : Submodule ℂ s.SpinorH1 :=
  s.spinorH1Positive.ker

instance spinorH1NegativeSubspaceComplete : CompleteSpace s.spinorH1NegativeSubspace :=
  inferInstanceAs (CompleteSpace s.spinorH1Positive.ker)

/-- Membership is equivalently being fixed by the original same-chirality projection. -/
theorem mem_spinorH1NegativeSubspace_iff (u : s.SpinorH1) :
    u ∈ s.spinorH1NegativeSubspace ↔ s.spinorH1Negative u = u := by
  change s.spinorH1Positive u = 0 ↔ s.spinorH1Negative u = u
  constructor
  · intro h
    have he := s.spinorH1Positive_add_negative u
    simpa only [h, zero_add, add_zero] using he
  · intro h
    rw [← h]
    exact s.spinorH1Positive_negative u

/-- The original bounded projection, with its proved actual chiral codomain. -/
@[expose] def spinorH1NegativeProjection : s.SpinorH1 →L[ℂ] s.spinorH1NegativeSubspace :=
  s.spinorH1Negative.codRestrict s.spinorH1NegativeSubspace
    (fun u => s.spinorH1Positive_negative u)

/-- The subspace projection retains exactly the original underlying value. -/
theorem spinorH1NegativeProjection_apply (u : s.SpinorH1) :
    (s.spinorH1NegativeProjection u : s.SpinorH1) = s.spinorH1Negative u := rfl

/-- Every actual chiral completion element is fixed by the projection onto its sector. -/
theorem spinorH1NegativeProjection_subtype (u : s.spinorH1NegativeSubspace) :
    s.spinorH1NegativeProjection (u : s.SpinorH1) = u := by
  apply Subtype.ext
  exact (s.mem_spinorH1NegativeSubspace_iff u).mp u.property

/-- This sector is the actual projection range, not a replacement completion. -/
theorem range_spinorH1Negative : s.spinorH1Negative.range = s.spinorH1NegativeSubspace := by
  ext u
  constructor
  · rintro ⟨v, rfl⟩
    exact s.spinorH1Positive_negative v
  · intro hu
    exact ⟨u, (s.mem_spinorH1NegativeSubspace_iff u).mp hu⟩

/-- The projected original native sections are dense in precisely this closed sector. -/
theorem denseRange_spinorH1NegativeProjection_embedding :
    DenseRange (fun ψ : s.SmoothSpinorH1 =>
      s.spinorH1NegativeProjection (s.spinorH1Embedding ψ)) := by
  have hs : Function.Surjective s.spinorH1NegativeProjection := fun u =>
    ⟨u, s.spinorH1NegativeProjection_subtype u⟩
  exact hs.denseRange.comp s.denseRange_spinorH1Embedding
    s.spinorH1NegativeProjection.continuous

end Smoothability.TangentSpinLift
