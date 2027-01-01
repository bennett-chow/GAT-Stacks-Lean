/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ActualTangentSpinLift
public import Smoothability.Topology.IntersectionSignatureAtlas
public import Smoothability.Topology.Smoothable

/-! # The explicit hypothetical X3 contract on actual tangent Spin structures

This proposition states the permitted hypothetical eleven-eighths inequality
for an actual smooth four-manifold with a genuine continuous tangent Spin lift.
It uses the original integral singular pairing's signature and rank. No proof
of the inequality is asserted: every numerical adapter takes the explicit
parameter `hX3`. The internal even-to-tangent-Spin theorem supplies the geometric
Spin input. No old analytic or negative-Clifford Spin-c producer is identified
with this contract.
-/

public section
noncomputable section

open DifferentialGeometry.Topology IndexTheory.Donaldson
open scoped Manifold ContDiff

namespace Smoothability

/-- Hypothetical external contract X3 for the actual original tangent Spin
structure and the actual integral intersection signature and rank. -/
@[expose] def actualSpinElevenEighthsStatement : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace Model4 M] [IsManifold (𝓡 4) ∞ M] [SimplyConnectedSpace M],
    TangentSpinLift (𝓡 4) M →
    ∀ (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u),
      11 * |intersectionSignature u hu| ≤
        8 * (Module.finrank ℤ (IntegralH2 M) : ℤ)

/-- The hypothetical X3 bound applies to an even original smooth intersection
form because its actual tangent Spin structure is constructed internally. -/
theorem actualSpinElevenEighthsStatement.bound_of_even
    (hX3 : actualSpinElevenEighthsStatement)
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace Model4 M] [IsManifold (𝓡 4) ∞ M] [SimplyConnectedSpace M]
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u)
    (hEven : ∀ a : IntegralH2 M, Even (intersectionForm u a a)) :
    11 * |intersectionSignature u hu| ≤
      8 * (Module.finrank ℤ (IntegralH2 M) : ℤ) := by
  obtain ⟨s⟩ := nonempty_tangentSpinLift_of_even u hu hEven
  exact hX3 M s u hu

/-- A smoothing of the given topology supplies the smooth atlas used by X3.
The original fundamental class, integral pairing, signature and rank remain the
ones in the conclusion; the preselected topological atlas need not be smooth. -/
theorem actualSpinElevenEighthsStatement.bound_of_smoothable_of_even
    (hX3 : actualSpinElevenEighthsStatement)
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [cs₀ : ChartedSpace Model4 M] [SimplyConnectedSpace M]
    (hSmooth : Smoothable (𝓡 4) M)
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u)
    (hEven : ∀ a : IntegralH2 M, Even (intersectionForm u a a)) :
    11 * |intersectionSignature u hu| ≤
      8 * (Module.finrank ℤ (IntegralH2 M) : ℤ) := by
  obtain ⟨cs, hcs⟩ := hSmooth
  have hsig := intersectionSignature_eq_of_chartedSpace cs₀ cs u hu
  let : ChartedSpace Model4 M := cs
  let : IsManifold (𝓡 4) ∞ M := hcs
  rw [hsig]
  exact hX3.bound_of_even u hu hEven

end Smoothability
