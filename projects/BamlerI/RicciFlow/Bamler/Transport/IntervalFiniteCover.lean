/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Transport.IntervalContainment
import RicciFlow.Combinatorics.FinitePacking
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Finite transport covers on arbitrary time intervals

Intersection recentering uses an admitted closed restriction containing
only the finitely many points in that comparison. A bound on all finite
packings then gives a cover of an arbitrary set, even if its times approach
an excluded endpoint. All probabilities use the original actual kernel.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Transport

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {J : Set ℝ}
  (hJ : OrdConnected J) (hK : IsEvolvingHeatKernelOn g J K)
  (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J)
  (hSR : ∀ t ∈ interior J, ∀ (x : M) (v : TangentSpace I x),
    -2 * ricciTensor (g t) x v v ≤ deriv (fun u => (g u).inner x v v) t)
include hg hSR

/-- Intersecting equal-radius balls recenter inside a triple-radius ball.
Only the latter's actual past face must be supplied as an admitted time. -/
theorem transportBallOn_subset_triple_of_inter_nonempty
    (p q : TimePoint M J) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hi : (transportBallOn g K hK hJ p ℓ ∩
      transportBallOn g K hK hJ q ℓ).Nonempty)
    (hpast : q.2.1 - (3 * ℓ) ^ 2 ∈ J) :
    transportBallOn g K hK hJ p ℓ ⊆ transportBallOn g K hK hJ q (3 * ℓ) := by
  have hrad : 2 * ℓ + ℓ = 3 * ℓ := by ring
  simpa only [hrad] using transportBallOn_subset_of_inter_nonempty g K hK hJ hg hSR p q
    hℓ.le hℓ.le hi (by simpa only [hrad] using hpast)

/-- A finite-packing bound gives a finite cover on the original interval,
with centers in the original arbitrary set and no rounding loss. -/
theorem exists_finset_transportBallOn_cover_of_card_le
    (X : Set (TimePoint M J)) {ℓ B : ℝ} (hℓ : 0 < ℓ)
    (hpast : ∀ p ∈ X, p.2.1 - (3 * ℓ) ^ 2 ∈ J)
    (hcard : ∀ F : Finset (TimePoint M J), (F : Set (TimePoint M J)) ⊆ X →
      Set.PairwiseDisjoint (F : Set (TimePoint M J))
        (fun p => transportBallOn g K hK hJ p ℓ) → (F.card : ℝ) ≤ B) :
    ∃ F : Finset (TimePoint M J), (F : Set (TimePoint M J)) ⊆ X ∧
      Set.PairwiseDisjoint (F : Set (TimePoint M J))
        (fun p => transportBallOn g K hK hJ p ℓ) ∧
      (F.card : ℝ) ≤ B ∧ X ⊆ ⋃ p ∈ F, transportBallOn g K hK hJ p (3 * ℓ) := by
  have hself (p : TimePoint M J) (hp : p ∈ X) :
      p ∈ transportBallOn g K hK hJ p ℓ := by
    apply mem_transportBallOn_self g K hK hJ p hℓ
    exact hJ.out (hpast p hp) p.2.2
      ⟨by nlinarith [sq_nonneg ℓ], sub_le_self _ (sq_nonneg ℓ)⟩
  have hinter (p : TimePoint M J) (_hp : p ∈ X)
      (q : TimePoint M J) (hq : q ∈ X)
      (hi : (transportBallOn g K hK hJ p ℓ ∩ transportBallOn g K hK hJ q ℓ).Nonempty) :
      transportBallOn g K hK hJ p ℓ ⊆ transportBallOn g K hK hJ q (3 * ℓ) :=
    transportBallOn_subset_triple_of_inter_nonempty hJ hK hg hSR p q hℓ hi (hpast q hq)
  have hnat (F : Finset (TimePoint M J)) (hFX : (F : Set (TimePoint M J)) ⊆ X)
      (hFD : Set.PairwiseDisjoint (F : Set (TimePoint M J))
        (fun p => transportBallOn g K hK hJ p ℓ)) : F.card ≤ Nat.ceil B := by
    have hreal : (F.card : ℝ) ≤ (Nat.ceil B : ℝ) := (hcard F hFX hFD).trans (Nat.le_ceil B)
    exact_mod_cast hreal
  obtain ⟨F, hFX, hFD, _, hcover⟩ :=
    Set.exists_finset_pairwiseDisjoint_cover_of_card_le X
      (fun p => transportBallOn g K hK hJ p ℓ)
      (fun p => transportBallOn g K hK hJ p (3 * ℓ)) (Nat.ceil B) hself hinter hnat
  exact ⟨F, hFX, hFD, hcard F hFX hFD, hcover⟩

end RicciFlow.Bamler.Transport
