/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TopFundamentalClass
public import Smoothability.Topology.IntersectionRealSignature
public import Smoothability.Algebra.Group.CyclicGenerator

/-! # Independence of the fundamental class up to orientation sign -/

public section

noncomputable section

open DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability.TopOrientation

universe u

/-- The two integral fundamental classes of a closed connected topological manifold
are negatives of one another. Simple connectivity and smoothness are unnecessary. -/
theorem fundamental_class_eq_or_eq_neg {E X : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace X] [T2Space X]
    [ChartedSpace E X] [CompactSpace X] [ConnectedSpace X]
    (n : ℕ) (hn : Module.finrank ℝ E ≤ n) (a b : integralSingularHomology n X)
    (ha : ∀ x : X, Function.Bijective (fun z : ℤ =>
      z • integralAbsoluteToRelative n ({x}ᶜ : Set X) a))
    (hb : ∀ x : X, Function.Bijective (fun z : ℤ =>
      z • integralAbsoluteToRelative n ({x}ᶜ : Set X) b)) : b = a ∨ b = -a :=
  AddCommGroup.eq_or_eq_neg_of_bijective_zsmul a b
    (absolute_generator_of_local_generators (E := E) n hn a ha (Classical.arbitrary X))
    (absolute_generator_of_local_generators (E := E) n hn b hb (Classical.arbitrary X))

end Smoothability.TopOrientation

namespace Smoothability

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Model4 M] [SimplyConnectedSpace M]

/-- The actual four-dimensional local-generator fundamental class is unique up to sign. -/
theorem fundamentalClass4_eq_or_eq_neg (u v : integralSingularHomology 4 M)
    (hu : IsFundamentalClass4 u) (hv : IsFundamentalClass4 v) : v = u ∨ v = -u :=
  TopOrientation.fundamental_class_eq_or_eq_neg (E := Model4) 4
    (by simp only [Model4, finrank_euclideanSpace_fin, le_refl]) u v hu hv

/-- Absolute signature is independent of every choice of actual fundamental class. -/
theorem abs_intersectionSignature_eq (u v : integralSingularHomology 4 M)
    (hu : IsFundamentalClass4 u) (hv : IsFundamentalClass4 v) :
    |intersectionSignature v hv| = |intersectionSignature u hu| := by
  rcases fundamentalClass4_eq_or_eq_neg u v hu hv with rfl | rfl
  · rfl
  · exact abs_intersectionSignature_neg u hu

/-- Definiteness is independent of every choice of actual fundamental class. -/
theorem intersectionForm_isDefinite_iff (u v : integralSingularHomology 4 M)
    (hu : IsFundamentalClass4 u) (hv : IsFundamentalClass4 v) :
    IsDefinite (intersectionForm v) ↔ IsDefinite (intersectionForm u) := by
  rcases fundamentalClass4_eq_or_eq_neg u v hu hv with rfl | rfl
  · rfl
  · rw [intersectionForm_neg, isDefinite_neg_iff]

/-- Signed standardness is independent of every choice of actual fundamental class. -/
theorem intersectionForm_isSignedStandard_iff (u v : integralSingularHomology 4 M)
    (hu : IsFundamentalClass4 u) (hv : IsFundamentalClass4 v) :
    IsSignedStandard (intersectionForm v) ↔ IsSignedStandard (intersectionForm u) := by
  rcases fundamentalClass4_eq_or_eq_neg u v hu hv with rfl | rfl
  · rfl
  · rw [intersectionForm_neg, isSignedStandard_neg_iff]

/-- Parity of the actual intersection form is independent of the fundamental class. -/
theorem intersectionForm_even_iff (u v : integralSingularHomology 4 M)
    (hu : IsFundamentalClass4 u) (hv : IsFundamentalClass4 v) :
    (∀ x, Even (intersectionForm v x x)) ↔ ∀ x, Even (intersectionForm u x x) := by
  rcases fundamentalClass4_eq_or_eq_neg u v hu hv with rfl | rfl
  · rfl
  · simp only [intersectionForm_neg, LinearMap.neg_apply, even_neg]

end Smoothability
