/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicNeighborhood
/-! # Time-preserving, time-equivariant and time-slice-preserving maps
Journal Definition 3.6, for a map `φ : U ⊂ 𝒳¹ → 𝒳²` between the space-times of two metric
flows (written as a map of space-time points with a domain `U`): `φ` is time-preserving if
`𝔱(φ x) = 𝔱 x`, `a`-time-equivariant if `𝔱(φ x) = a 𝔱 x + t₀` for one `t₀`, and
time-slice-preserving if each slice of `U` is mapped into one slice.

The printed third clause reads "for any `x ∈ U ∩ 𝒳¹_t` we have `𝔱(φ(x)) ∈ 𝒳²_t`"; it is read
with `t = t₁` and the conclusion `𝔱(φ(x)) = t₂`.
-/
open Set
universe u v
namespace Bamler.MetricFlow
variable {I₁ I₂ : Set ℝ} {F₁ : MetricFlow.{u} I₁} {F₂ : MetricFlow.{v} I₂}

/-- Journal Definition 3.6(1): `φ` is time-preserving on `U`. -/
def IsTimePreservingOn (φ : F₁.SpaceTime → F₂.SpaceTime) (U : Set F₁.SpaceTime) : Prop :=
  ∀ x ∈ U, ((φ x).time : ℝ) = x.time

/-- Journal Definition 3.6(2): `φ` is `a`-time-equivariant on `U`. -/
def IsTimeEquivariantOn (a : ℝ) (φ : F₁.SpaceTime → F₂.SpaceTime) (U : Set F₁.SpaceTime) :
    Prop :=
  ∃ t₀ : ℝ, ∀ x ∈ U, ((φ x).time : ℝ) = a * x.time + t₀

/-- Journal Definition 3.6(3): `φ` is time-slice-preserving on `U`: the points of `U` in any one
slice are mapped into one slice. -/
def IsTimeSlicePreservingOn (φ : F₁.SpaceTime → F₂.SpaceTime) (U : Set F₁.SpaceTime) : Prop :=
  ∀ t₁ : I₁, ∃ t₂ : I₂, ∀ x ∈ U, x.time = t₁ → (φ x).time = t₂

/-- Time-preserving maps are `1`-time-equivariant, with shift `0`. -/
theorem IsTimePreservingOn.isTimeEquivariantOn {φ : F₁.SpaceTime → F₂.SpaceTime}
    {U : Set F₁.SpaceTime} (h : IsTimePreservingOn φ U) : IsTimeEquivariantOn 1 φ U :=
  ⟨0, fun x hx => by rw [h x hx, one_mul, add_zero]⟩

/-- Time-equivariant maps are time-slice-preserving, once the target has some time (needed for
slices of `U` that are empty). -/
theorem IsTimeEquivariantOn.isTimeSlicePreservingOn [Nonempty I₂] {a : ℝ}
    {φ : F₁.SpaceTime → F₂.SpaceTime} {U : Set F₁.SpaceTime} (h : IsTimeEquivariantOn a φ U) :
    IsTimeSlicePreservingOn φ U := by
  classical
  obtain ⟨t₀, ht₀⟩ := h
  intro t₁
  by_cases hU : ∃ x ∈ U, x.time = t₁
  · obtain ⟨x, hx, hxt⟩ := hU
    refine ⟨(φ x).time, fun y hy hyt => Subtype.ext ?_⟩
    rw [ht₀ y hy, ht₀ x hx, hyt, hxt]
  · exact ⟨Classical.arbitrary I₂, fun x hx hxt => absurd ⟨x, hx, hxt⟩ hU⟩

/-- Time-preserving maps are time-slice-preserving whenever the target time domain is nonempty.
-/
theorem IsTimePreservingOn.isTimeSlicePreservingOn [Nonempty I₂]
    {φ : F₁.SpaceTime → F₂.SpaceTime} {U : Set F₁.SpaceTime} (h : IsTimePreservingOn φ U) :
    IsTimeSlicePreservingOn φ U :=
  h.isTimeEquivariantOn.isTimeSlicePreservingOn

/-- The predicates pass to smaller domains. -/
theorem IsTimePreservingOn.mono {φ : F₁.SpaceTime → F₂.SpaceTime} {U V : Set F₁.SpaceTime}
    (h : IsTimePreservingOn φ U) (hVU : V ⊆ U) : IsTimePreservingOn φ V :=
  fun x hx => h x (hVU hx)

theorem IsTimeEquivariantOn.mono {a : ℝ} {φ : F₁.SpaceTime → F₂.SpaceTime}
    {U V : Set F₁.SpaceTime} (h : IsTimeEquivariantOn a φ U) (hVU : V ⊆ U) :
    IsTimeEquivariantOn a φ V := by
  obtain ⟨t₀, ht₀⟩ := h
  exact ⟨t₀, fun x hx => ht₀ x (hVU hx)⟩

theorem IsTimeSlicePreservingOn.mono {φ : F₁.SpaceTime → F₂.SpaceTime}
    {U V : Set F₁.SpaceTime} (h : IsTimeSlicePreservingOn φ U) (hVU : V ⊆ U) :
    IsTimeSlicePreservingOn φ V := fun t₁ => by
  obtain ⟨t₂, ht₂⟩ := h t₁
  exact ⟨t₂, fun x hx hxt => ht₂ x (hVU hx) hxt⟩
end Bamler.MetricFlow
