/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic.Linarith

/-! # Exhausting an open set by bounded test functions -/

open Set Filter
open scoped Topology

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {U : Set X} {φ : ℕ → X → ℝ}

/-- A single exhaustion will be used for several mixed measures.
No regularity of their boundaries is needed. -/
structure ExhaustsMass (U : Set X) (φ : ℕ → X → ℝ) : Prop where
  measurable : ∀ k, Measurable (φ k)
  bound : ∀ k x, ‖φ k x‖ ≤ 1
  limit : ∀ x, Tendsto (fun k => φ k x) atTop (𝓝 (U.indicator 1 x))

/-- The tests recover exactly the mass in the open set, even if
there is a charge on its frontier. -/
theorem ExhaustsMass.tendsto (e : ExhaustsMass U φ) (hu : MeasurableSet U)
    (μ : Measure X) [IsFiniteMeasure μ] :
    Tendsto (fun k => ∫ x, φ k x ∂μ) atTop (𝓝 (μ.real U)) := by
  rw [← integral_indicator_one hu]
  exact tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun k => (e.measurable k).aestronglyMeasurable) (integrable_const _)
    (fun k => Eventually.of_forall (e.bound k)) (Eventually.of_forall e.limit)

end MeasureTheory

/-! # The two positive parts of a test against a closed product -/

open Set

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {U : Set X}

/-- A signed measure supported in the test region and annihilating
constants. For the whole space one uses the constant test upstairs,
whose differentiated measure vanishes. No disjointness is needed. -/
structure StokesPair (U : Set X) where
  /-- Positive measure entering the response with a plus sign. -/
  left : Measure X
  /-- Positive measure subtracted from the first in the response. -/
  right : Measure X
  leftFinite : IsFiniteMeasure left
  rightFinite : IsFiniteMeasure right
  insideLeft : ∀ᵐ x ∂left, x ∈ U
  insideRight : ∀ᵐ x ∂right, x ∈ U
  balance : left univ = right univ
  whole : U = univ → left = right

namespace StokesPair

variable (s : StokesPair U)

/-- The response to a change of primitive. -/
noncomputable def response (f : X → ℝ) : ℝ :=
  (∫ x, f x ∂s.left) - ∫ x, f x ∂s.right

/-- For the constant test the response vanishes for every change. -/
theorem global (h : U = univ) (f : X → ℝ) : s.response f = 0 := by
  rw [response, s.whole h, sub_self]

/-- A constant on the test region need not be constant elsewhere. -/
theorem local_const {f : X → ℝ} {c : ℝ} (h : ∀ x ∈ U, f x = c) :
    s.response f = 0 := by
  have la : f =ᵐ[s.left] fun _ => c := s.insideLeft.mono h
  have ra : f =ᵐ[s.right] fun _ => c := s.insideRight.mono h
  rw [response, integral_congr_ae la, integral_congr_ae ra, integral_const, integral_const,
    measureReal_def, measureReal_def, s.balance, sub_self]

/-- A scalar multiple of a difference produces the same multiple
of the response. -/
theorem scale (a : ℝ) (f : X → ℝ) :
    s.response (fun x => a * f x) = a * s.response f := by
  rw [response, integral_const_mul, integral_const_mul, response, mul_sub]

end StokesPair

end MeasureTheory

/-! # Testing one factor of a mixed measure at a time -/

open Set Filter
open scoped Topology

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {n : ℕ}

/-- Two tuples of admissible potentials that agree away from slot i. -/
def MatchesOff (P : Set (X → ℝ)) (i : Fin n) (p q : Fin n → X → ℝ) : Prop :=
  (∀ j, p j ∈ P) ∧ (∀ j, q j ∈ P) ∧ ∀ j, j ≠ i → p j = q j

/-- A positive finite mixed product with a tested integration by parts
identity. The signed pair may depend on the test, slot and all the
other potentials. It is independent of the potential put in that slot.
On the whole space this includes testing by one on a compactification. -/
structure HasMixedStokes (P : Set (X → ℝ)) (m : (X → ℝ) → Measure X) (n : ℕ)
    (M : (Fin n → X → ℝ) → Measure X) : Prop where
  finite : ∀ p, (∀ j, p j ∈ P) → IsFiniteMeasure (M p)
  diagonal : ∀ u ∈ P, m u = M (fun _ => u)
  tests : ∀ U, IsOpen U → ∀ i : Fin n, ∀ p : Fin n → X → ℝ, (∀ j, p j ∈ P) →
    ∃ (φ : ℕ → X → ℝ) (s : ℕ → StokesPair U), ExhaustsMass U φ ∧
      ∀ q, MatchesOff P i p q → ∀ k,
        (∫ x, φ k x ∂M q) - (∫ x, φ k x ∂M p) =
          (s k).response (fun x => q i x - p i x)

variable [OpensMeasurableSpace X] {P : Set (X → ℝ)} {m : (X → ℝ) → Measure X}
  {M : (Fin n → X → ℝ) → Measure X} {i : Fin n} {p q : Fin n → X → ℝ} {U : Set X}

/-- Exhaust a single open set. Keep the very same responses for
every replacement, including an interpolated potential. -/
theorem HasMixedStokes.responses (h : HasMixedStokes P m n M) (hu : IsOpen U)
    (i : Fin n) (hp : ∀ j, p j ∈ P) :
    ∃ s : ℕ → StokesPair U, ∀ q, MatchesOff P i p q →
      Tendsto (fun k => (s k).response (fun x => q i x - p i x)) atTop
        (𝓝 ((M q).real U - (M p).real U)) := by
  obtain ⟨φ, s, e, test⟩ := h.tests U hu i p hp
  refine ⟨s, fun q same => ?_⟩
  let _ := h.finite p hp
  let _ := h.finite q same.2.1
  simp_rw [← test q same]
  exact (e.tendsto hu.measurableSet (M q)).sub (e.tendsto hu.measurableSet (M p))

end MeasureTheory

/-! # Consequences of the tested identity for a single replacement -/

open Set Filter
open scoped Topology

namespace MeasureTheory.HasMixedStokes

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {n : ℕ} {P : Set (X → ℝ)} {m : (X → ℝ) → Measure X}
  {M : (Fin n → X → ℝ) → Measure X} {i : Fin n} {p q r : Fin n → X → ℝ} {U : Set X}

/-- Equal total mass and local invariance under constant differences
have distinct explanations. In the first case the test is constant.
In the second case the change of primitive is constant on its support. -/
theorem slot_equal (h : HasMixedStokes P m n M) (hu : IsOpen U) (same : MatchesOff P i p q)
    (hyp : U = univ ∨ ∃ c, ∀ x ∈ U, q i x - p i x = c) :
    M q U = M p U := by
  obtain ⟨s, lim⟩ := h.responses hu i same.1
  let _ := h.finite p same.1
  let _ := h.finite q same.2.1
  have zero : (fun k => (s k).response (fun x => q i x - p i x)) = fun _ => (0 : ℝ) := by
    funext k
    rcases hyp with all | ⟨c, hc⟩
    · exact (s k).global all _
    exact (s k).local_const hc
  have e := lim q same
  rw [zero] at e
  exact (measureReal_eq_measureReal_iff).mp
    (sub_eq_zero.mp (tendsto_nhds_unique e tendsto_const_nhds))

/-- Compare two changes to the same baseline. Scaling the change of
one primitive gives an affine, rather than homogeneous, law. -/
theorem slot_affine_open (h : HasMixedStokes P m n M) (hu : IsOpen U)
    (sq : MatchesOff P i p q) (sr : MatchesOff P i p r) (t : ℝ)
    (eq : ∀ x, r i x = (1 - t) * p i x + t * q i x) :
    (M r).real U = (1 - t) * (M p).real U + t * (M q).real U := by
  obtain ⟨s, lim⟩ := h.responses hu i sq.1
  have diff : (fun x => r i x - p i x) = fun x => t * (q i x - p i x) := by
    funext x
    rw [eq x]
    ring
  have le := lim r sr
  simp_rw [diff, StokesPair.scale] at le
  have e := tendsto_nhds_unique le ((lim q sq).const_mul t)
  linarith

end MeasureTheory.HasMixedStokes
