/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Combinatorics.FinitePacking
import RicciFlow.Bamler.Transport.Neighborhoods
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Transport covers from finite packing bounds

An actual bound on every finite disjoint transport packing gives a finite
cover with centers in the original arbitrary set. Triple-radius
intersection recentering supplies the cover, and the original real bound
is reapplied to the selected packing without any rounding loss.

This is a conditional covering dependency. The geometric cardinal bound
must still be produced from the source flow assumptions.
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

/-- A real bound for every finite disjoint transport packing gives a
triple-radius cover with exactly that bound. The set may be arbitrary or
empty; no finite maximal packing or measurability is assumed. -/
theorem exists_finset_transportBall_cover_of_card_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b ℓ B : ℝ}
    (hK : IsEvolvingHeatKernel g a b K)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ t ∈ Ioo a b, ∀ (x : M) (v : TangentSpace I x),
      -2 * ricciTensor (g t) x v v ≤ deriv (fun u => (g u).inner x v v) t)
    (X : Set (SlabPoint M a b)) (hℓ : 0 < ℓ)
    (hpast : ∀ p ∈ X, a ≤ p.2.1 - (3 * ℓ) ^ 2)
    (hcard : ∀ F : Finset (SlabPoint M a b), (F : Set (SlabPoint M a b)) ⊆ X →
      Set.PairwiseDisjoint (F : Set (SlabPoint M a b))
        (fun p => transportBall g K hK p ℓ) → (F.card : ℝ) ≤ B) :
    ∃ F : Finset (SlabPoint M a b), (F : Set (SlabPoint M a b)) ⊆ X ∧
      Set.PairwiseDisjoint (F : Set (SlabPoint M a b))
        (fun p => transportBall g K hK p ℓ) ∧
      (F.card : ℝ) ≤ B ∧ X ⊆ ⋃ p ∈ F, transportBall g K hK p (3 * ℓ) := by
  have hself (p : SlabPoint M a b) (hp : p ∈ X) :
      p ∈ transportBall g K hK p ℓ := by
    apply mem_transportBall_self g K hK p hℓ
    have h := hpast p hp
    nlinarith [sq_nonneg ℓ]
  have hinter (p : SlabPoint M a b) (_hp : p ∈ X)
      (q : SlabPoint M a b) (hq : q ∈ X)
      (hi : (transportBall g K hK p ℓ ∩ transportBall g K hK q ℓ).Nonempty) :
      transportBall g K hK p ℓ ⊆ transportBall g K hK q (3 * ℓ) := by
    have hthree : 2 * ℓ + ℓ = 3 * ℓ := by ring
    have ha : a ≤ q.2.1 - (2 * ℓ + ℓ) ^ 2 := by rw [hthree]; exact hpast q hq
    simpa only [hthree] using
      transportBall_subset_of_inter_nonempty g K hK hg hSR p q hℓ.le hℓ.le hi ha
  have hnat (F : Finset (SlabPoint M a b)) (hFX : (F : Set (SlabPoint M a b)) ⊆ X)
      (hFD : Set.PairwiseDisjoint (F : Set (SlabPoint M a b))
        (fun p => transportBall g K hK p ℓ)) : F.card ≤ Nat.ceil B := by
    have hreal : (F.card : ℝ) ≤ (Nat.ceil B : ℝ) :=
      (hcard F hFX hFD).trans (Nat.le_ceil B)
    exact_mod_cast hreal
  obtain ⟨F, hFX, hFD, _, hcover⟩ :=
    Set.exists_finset_pairwiseDisjoint_cover_of_card_le X
      (fun p => transportBall g K hK p ℓ) (fun p => transportBall g K hK p (3 * ℓ))
      (Nat.ceil B) hself hinter hnat
  exact ⟨F, hFX, hFD, hcard F hFX hFD, hcover⟩

end RicciFlow.Bamler.Transport
