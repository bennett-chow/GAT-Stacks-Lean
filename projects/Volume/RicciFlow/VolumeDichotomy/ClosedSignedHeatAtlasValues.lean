/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Topology.Sequences.DiagonalSubsequence
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Basic
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! # Common convergence of signed heat values and derivatives on a countable atlas

The same extraction preserves locally uniform values in the physical charts
and every derivative in the model spaces. The limits retain their heat
equation and any pointwise splitting identities supplied at extraction.
-/
open Set Filter DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
namespace RicciFlow.VolumeDichotomy

private theorem eventually_on_diagonal {a b r : ℕ → ℕ} {N : ℕ}
    (hr : StrictMono r) (he : ∀ i, a (N + i) = b (r i)) {p : ℕ → Prop}
    (h : ∀ᶠ i in atTop, p (b i)) : ∀ᶠ i in atTop, p (a i) := by
  obtain ⟨j, hj⟩ := eventually_atTop.mp (hr.tendsto_atTop.eventually h)
  refine eventually_atTop.mpr ⟨N + j, fun i hi => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ i by omega)
  rw [he k]
  exact hj k (by omega)

/-- One strict subsequence of the input rows works at once for all physical
values and chart jets. The chart parameter can include a spatial patch and
an interior time interval, with a different manifold on each member. -/
theorem closedLine_common_signed_values_and_jets {ι : Type*} [Countable ι]
    {A V C : ι → Type*} [∀ k, TopologicalSpace (A k)]
    [∀ k, NormedAddCommGroup (V k)] [∀ k, NormedSpace ℝ (V k)]
    (D : ∀ k, Set (A k)) (U : ∀ k, C k → Set (V k)) (e : ∀ k, C k → V k → A k)
    (f : ∀ k, ℕ → A k → ℝ) (P : ∀ k, (A k → ℝ) → Prop)
    (hlocal : ∀ k (σ : ℕ → ℕ), StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ∃ v : A k → ℝ, P k v ∧
        TendstoLocallyUniformlyOn (fun n => f k (σ (τ n))) v atTop (D k) ∧
        ∀ c, MapCInfConvergenceOnCompacts (U k c)
          (fun n x => f k (σ (τ n)) (e k c x)) (fun x => v (e k c x))) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ k, ∃ v : A k → ℝ, P k v ∧
      TendstoLocallyUniformlyOn (fun n => f k (σ n)) v atTop (D k) ∧
      ∀ c, MapCInfConvergenceOnCompacts (U k c)
        (fun n x => f k (σ n) (e k c x)) (fun x => v (e k c x)) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨id, strictMono_id, fun k => isEmptyElim k⟩
  | inr h =>
    obtain ⟨member, hm⟩ := exists_surjective_nat ι
    let T := {s : ℕ → ℕ // StrictMono s}
    choose r hr v hv hval hjet using fun n (s : T) => hlocal (member n) s.val s.property
    let step (n : ℕ) (s : T) : T := ⟨s.val ∘ r n s, s.property.comp (hr n s)⟩
    let q : ℕ → T := Nat.rec ⟨id, strictMono_id⟩ step
    obtain ⟨σ, hσ, ht⟩ := exists_strictMono_diagonal_of_nested_ranges
      (fun n => (q n).val) (fun n => (q n).property) (fun n _ ⟨i, h⟩ => ⟨r n (q n) i, h⟩)
    refine ⟨σ, hσ, ?_⟩
    intro k
    obtain ⟨n, rfl⟩ := hm k
    obtain ⟨ρ, hρ, he⟩ := ht (n + 1)
    have transfer (p : ℕ → Prop) (h : ∀ᶠ i in atTop, p ((q (n + 1)).val i)) :
        ∀ᶠ i in atTop, p (σ i) := eventually_on_diagonal hρ he h
    refine ⟨v n (q n), hv n (q n), ?_, ?_⟩
    · intro Z hZ x hx
      obtain ⟨B, hB, hclose⟩ := hval n (q n) Z hZ x hx
      refine ⟨B, hB, ?_⟩
      exact transfer (fun i => ∀ y ∈ B, (v n (q n) y, f (member n) i y) ∈ Z) hclose
    · intro c K hK hKU m ε hε
      obtain ⟨b, hb⟩ := hjet n (q n) c K hK hKU m ε hε
      exact eventually_atTop.mp (transfer (fun i => ∀ j ≤ m, ∀ x ∈ K,
        mapDerivNorm j (fun x => f (member n) i (e (member n) c x))
          (fun x => v n (q n) (e (member n) c x)) x ≤ ε) (eventually_atTop.mpr ⟨b, hb⟩))

end RicciFlow.VolumeDichotomy
