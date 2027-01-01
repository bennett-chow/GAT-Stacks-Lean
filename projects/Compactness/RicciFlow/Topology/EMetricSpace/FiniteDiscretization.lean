/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.EMetricSpace.Basic
import Mathlib.Tactic.Linarith

/-!
# Finite descriptions and total boundedness
-/

open Set Function Filter
open scoped ENNReal Topology

universe u v

namespace EMetric
/-- A family with a finite description determining each member to arbitrary
extended-metric accuracy has totally bounded range. -/
theorem totallyBounded_range_of_finite_discretization
    {α : Type u} [PseudoEMetricSpace α] {ι : Type*} (f : ι → α)
    (H : ∀ ε > (0 : ℝ≥0∞),
      ∃ (β : Type v) (_ : Fintype β) (F : ι → β),
        ∀ i j, F i = F j → edist (f i) (f j) < ε) :
    TotallyBounded (range f) := by
  classical
  by_cases hι : Nonempty ι
  · let : Nonempty ι := hι
    let : Inhabited ι := Classical.inhabited_of_nonempty hι
    apply totallyBounded_iff.mpr
    intro ε hε
    obtain ⟨β, _, F, hF⟩ := H ε hε
    let Finv := Function.invFun F
    refine ⟨range (f ∘ Finv), finite_range _, ?_⟩
    rintro _ ⟨i, rfl⟩
    have hcode : F (Finv (F i)) = F i := Function.invFun_eq ⟨i, rfl⟩
    exact mem_iUnion₂.mpr ⟨f (Finv (F i)), mem_range_self (F i),
      hF i (Finv (F i)) hcode.symm⟩
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    simpa only [range_eq_empty] using (totallyBounded_empty : TotallyBounded (∅ : Set α))
end EMetric

namespace EMetric
/-- Arbitrarily accurate approximation by totally bounded subsets implies
total boundedness, including in an extended pseudometric space. -/
theorem totallyBounded_of_totallyBounded_approximations
    {α : Type*} [PseudoEMetricSpace α] {s : Set α}
    (H : ∀ ε : ℝ, 0 < ε → ∃ t : Set α, TotallyBounded t ∧
      ∀ x ∈ s, ∃ y ∈ t, edist x y ≤ ENNReal.ofReal ε) :
    TotallyBounded s := by
  apply totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨η, _, hη, hηε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have hηpos : 0 < η := ENNReal.ofReal_pos.mp hη
  have hthird : 0 < η / 3 := by linarith
  obtain ⟨t, ht, happrox⟩ := H (η / 3) hthird
  obtain ⟨c, hc, hcover⟩ := totallyBounded_iff.mp ht
    (ENNReal.ofReal (η / 3)) (ENNReal.ofReal_pos.mpr hthird)
  refine ⟨c, hc, ?_⟩
  intro x hx
  obtain ⟨y, hyt, hxy⟩ := happrox x hx
  obtain ⟨z, hzc, hyz⟩ := mem_iUnion₂.mp (hcover hyt)
  refine mem_iUnion₂.mpr ⟨z, hzc, ?_⟩
  change edist x z < ε
  calc
    edist x z ≤ edist x y + edist y z := edist_triangle _ _ _
    _ ≤ ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) :=
      add_le_add hxy hyz.le
    _ = ENNReal.ofReal (η / 3 + η / 3) :=
      (ENNReal.ofReal_add hthird.le hthird.le).symm
    _ < ENNReal.ofReal η := (ENNReal.ofReal_lt_ofReal_iff hηpos).mpr (by linarith)
    _ < ε := hηε
end EMetric
