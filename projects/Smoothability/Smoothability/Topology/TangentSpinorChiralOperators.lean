/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorChiralSectors

/-! # Actual chiral restrictions of original J, Dirac and quaternionic symmetry -/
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

/-- Restriction of the SAME original H1 realization to its actual positive sector. -/
@[expose] def positiveSpinorH1ToL2 :
    s.spinorH1PositiveSubspace →L[ℂ] s.spinorL2PositiveSubspace :=
  (s.spinorH1ToL2.domRestrict s.spinorH1PositiveSubspace).codRestrict
    s.spinorL2PositiveSubspace (by
      intro u
      change s.spinorL2Negative (s.spinorH1ToL2 (u : s.SpinorH1)) = 0
      rw [← s.spinorH1ToL2_negative,
        show s.spinorH1Negative (u : s.SpinorH1) = 0 from u.property, map_zero])

/-- The actual bounded chiral Dirac restriction discards no output component. -/
@[expose] def positiveSpinorH1Dirac :
    s.spinorH1PositiveSubspace →L[ℂ] s.spinorL2NegativeSubspace :=
  (s.spinorH1Dirac.domRestrict s.spinorH1PositiveSubspace).codRestrict
    s.spinorL2NegativeSubspace (by
      intro u
      change s.spinorL2Positive (s.spinorH1Dirac (u : s.SpinorH1)) = 0
      rw [← s.spinorH1Dirac_negative,
        show s.spinorH1Negative (u : s.SpinorH1) = 0 from u.property, map_zero])

/-- The chiral inclusion is literally the original J on its existing domain. -/
theorem positiveSpinorH1ToL2_apply (u : s.spinorH1PositiveSubspace) :
    (s.positiveSpinorH1ToL2 u : s.SpinorL2) = s.spinorH1ToL2 (u : s.SpinorH1) := rfl

/-- The chiral operator is literally the original D on its existing domain. -/
theorem positiveSpinorH1Dirac_apply (u : s.spinorH1PositiveSubspace) :
    (s.positiveSpinorH1Dirac u : s.SpinorL2) = s.spinorH1Dirac (u : s.SpinorH1) := rfl

/-- The original Dirac exchange square also holds with the actual sector codomains. -/
theorem positiveSpinorH1Dirac_projection (u : s.SpinorH1) :
    s.positiveSpinorH1Dirac (s.spinorH1PositiveProjection u) =
      s.spinorL2NegativeProjection (s.spinorH1Dirac u) := by
  apply Subtype.ext
  exact s.spinorH1Dirac_positive u

/-- Restriction of the SAME original H1 realization to its actual negative sector. -/
@[expose] def negativeSpinorH1ToL2 :
    s.spinorH1NegativeSubspace →L[ℂ] s.spinorL2NegativeSubspace :=
  (s.spinorH1ToL2.domRestrict s.spinorH1NegativeSubspace).codRestrict
    s.spinorL2NegativeSubspace (by
      intro u
      change s.spinorL2Positive (s.spinorH1ToL2 (u : s.SpinorH1)) = 0
      rw [← s.spinorH1ToL2_positive,
        show s.spinorH1Positive (u : s.SpinorH1) = 0 from u.property, map_zero])

/-- The actual bounded chiral Dirac restriction discards no output component. -/
@[expose] def negativeSpinorH1Dirac :
    s.spinorH1NegativeSubspace →L[ℂ] s.spinorL2PositiveSubspace :=
  (s.spinorH1Dirac.domRestrict s.spinorH1NegativeSubspace).codRestrict
    s.spinorL2PositiveSubspace (by
      intro u
      change s.spinorL2Negative (s.spinorH1Dirac (u : s.SpinorH1)) = 0
      rw [← s.spinorH1Dirac_positive,
        show s.spinorH1Positive (u : s.SpinorH1) = 0 from u.property, map_zero])

/-- The chiral inclusion is literally the original J on its existing domain. -/
theorem negativeSpinorH1ToL2_apply (u : s.spinorH1NegativeSubspace) :
    (s.negativeSpinorH1ToL2 u : s.SpinorL2) = s.spinorH1ToL2 (u : s.SpinorH1) := rfl

/-- The chiral operator is literally the original D on its existing domain. -/
theorem negativeSpinorH1Dirac_apply (u : s.spinorH1NegativeSubspace) :
    (s.negativeSpinorH1Dirac u : s.SpinorL2) = s.spinorH1Dirac (u : s.SpinorH1) := rfl

/-- The original Dirac exchange square also holds with the actual sector codomains. -/
theorem negativeSpinorH1Dirac_projection (u : s.SpinorH1) :
    s.negativeSpinorH1Dirac (s.spinorH1NegativeProjection u) =
      s.spinorL2PositiveProjection (s.spinorH1Dirac u) := by
  apply Subtype.ext
  exact s.spinorH1Dirac_negative u

/-- The already proved original quaternionic isometry restricts to this actual sector. -/
@[expose] def positiveSpinorL2Quaternionic :
    s.spinorL2PositiveSubspace →ₛₗᵢ[starRingEnd ℂ] s.spinorL2PositiveSubspace where
  toLinearMap := s.spinorL2Quaternionic.toLinearMap.restrict (by
    intro u hu
    change s.spinorL2Negative (s.spinorL2Quaternionic u) = 0
    rw [s.spinorL2Negative_quaternionic, show s.spinorL2Negative u = 0 from hu, map_zero])
  norm_map' u := s.spinorL2Quaternionic.norm_map u

/-- The restricted quaternionic isometry retains the original negative square. -/
theorem positiveSpinorL2Quaternionic_sq (u : s.spinorL2PositiveSubspace) :
    s.positiveSpinorL2Quaternionic (s.positiveSpinorL2Quaternionic u) = -u := by
  apply Subtype.ext
  exact s.spinorL2Quaternionic_sq u

/-- The already proved original quaternionic isometry restricts to this actual sector. -/
@[expose] def negativeSpinorL2Quaternionic :
    s.spinorL2NegativeSubspace →ₛₗᵢ[starRingEnd ℂ] s.spinorL2NegativeSubspace where
  toLinearMap := s.spinorL2Quaternionic.toLinearMap.restrict (by
    intro u hu
    change s.spinorL2Positive (s.spinorL2Quaternionic u) = 0
    rw [s.spinorL2Positive_quaternionic, show s.spinorL2Positive u = 0 from hu, map_zero])
  norm_map' u := s.spinorL2Quaternionic.norm_map u

/-- The restricted quaternionic isometry retains the original negative square. -/
theorem negativeSpinorL2Quaternionic_sq (u : s.spinorL2NegativeSubspace) :
    s.negativeSpinorL2Quaternionic (s.negativeSpinorL2Quaternionic u) = -u := by
  apply Subtype.ext
  exact s.spinorL2Quaternionic_sq u

/-- The already proved original quaternionic isometry restricts to this actual sector. -/
@[expose] def positiveSpinorH1Quaternionic :
    s.spinorH1PositiveSubspace →ₛₗᵢ[starRingEnd ℂ] s.spinorH1PositiveSubspace where
  toLinearMap := s.spinorH1Quaternionic.toLinearMap.restrict (by
    intro u hu
    change s.spinorH1Negative (s.spinorH1Quaternionic u) = 0
    rw [s.spinorH1Negative_quaternionic, show s.spinorH1Negative u = 0 from hu, map_zero])
  norm_map' u := s.spinorH1Quaternionic.norm_map u

/-- The restricted quaternionic isometry retains the original negative square. -/
theorem positiveSpinorH1Quaternionic_sq (u : s.spinorH1PositiveSubspace) :
    s.positiveSpinorH1Quaternionic (s.positiveSpinorH1Quaternionic u) = -u := by
  apply Subtype.ext
  exact s.spinorH1Quaternionic_sq u

/-- The already proved original quaternionic isometry restricts to this actual sector. -/
@[expose] def negativeSpinorH1Quaternionic :
    s.spinorH1NegativeSubspace →ₛₗᵢ[starRingEnd ℂ] s.spinorH1NegativeSubspace where
  toLinearMap := s.spinorH1Quaternionic.toLinearMap.restrict (by
    intro u hu
    change s.spinorH1Positive (s.spinorH1Quaternionic u) = 0
    rw [s.spinorH1Positive_quaternionic, show s.spinorH1Positive u = 0 from hu, map_zero])
  norm_map' u := s.spinorH1Quaternionic.norm_map u

/-- The restricted quaternionic isometry retains the original negative square. -/
theorem negativeSpinorH1Quaternionic_sq (u : s.spinorH1NegativeSubspace) :
    s.negativeSpinorH1Quaternionic (s.negativeSpinorH1Quaternionic u) = -u := by
  apply Subtype.ext
  exact s.spinorH1Quaternionic_sq u

/-- The SAME chiral Dirac restriction intertwines its actual domain and target symmetries. -/
theorem positiveSpinorH1Dirac_quaternionic (u : s.spinorH1PositiveSubspace) :
    s.positiveSpinorH1Dirac (s.positiveSpinorH1Quaternionic u) =
      s.negativeSpinorL2Quaternionic (s.positiveSpinorH1Dirac u) := by
  apply Subtype.ext
  exact s.spinorH1Dirac_quaternionic u

/-- The SAME chiral Dirac restriction intertwines its actual domain and target symmetries. -/
theorem negativeSpinorH1Dirac_quaternionic (u : s.spinorH1NegativeSubspace) :
    s.negativeSpinorH1Dirac (s.negativeSpinorH1Quaternionic u) =
      s.positiveSpinorL2Quaternionic (s.negativeSpinorH1Dirac u) := by
  apply Subtype.ext
  exact s.spinorH1Dirac_quaternionic u

end Smoothability.TangentSpinLift
