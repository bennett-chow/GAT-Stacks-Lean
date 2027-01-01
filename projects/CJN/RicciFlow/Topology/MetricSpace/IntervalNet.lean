/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Fintype.EquivFin

/-! Finite real interval nets chosen solely from endpoints and resolution. -/

noncomputable section
open Set
namespace Metric
/-- A compact real interval has a finite indexed net chosen solely from
its endpoints and the requested positive sampling scale. -/
theorem exists_finite_interval_net {a b ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ grid : Fin N → ℝ,
      (∀ i, grid i ∈ Icc a b) ∧ ∀ t ∈ Icc a b, ∃ i, |t - grid i| ≤ ε := by
  classical
  obtain ⟨s, hs, hfin, hcover⟩ := (isCompact_Icc : IsCompact (Icc a b)).finite_cover_balls hε
  let S := hfin.toFinset
  let e := S.equivFin
  let grid := fun i : Fin S.card => (e.symm i).val
  refine ⟨S.card, grid, ?_, ?_⟩
  · intro i
    exact hs (by simpa only [S, Set.Finite.mem_toFinset] using (e.symm i).property)
  · intro t ht
    obtain ⟨z, hz, htz⟩ := mem_iUnion₂.mp (hcover ht)
    let zS : S := ⟨z, by simpa only [S, Set.Finite.mem_toFinset] using hz⟩
    refine ⟨e zS, ?_⟩
    have he : grid (e zS) = z := by simp only [grid, Equiv.symm_apply_apply, zS]
    rw [he]
    have hd : dist t z < ε := htz
    simpa only [Real.dist_eq] using hd.le
end Metric

namespace Metric
private def intervalNetData (a b ε : ℝ) :
    {p : Σ N : ℕ, Fin N → ℝ // 0 < ε →
      (∀ i, p.2 i ∈ Icc a b) ∧ ∀ t ∈ Icc a b, ∃ i, |t - p.2 i| ≤ ε} := by
  classical
  by_cases hε : 0 < ε
  · let hn := exists_finite_interval_net (a := a) (b := b) hε
    exact ⟨⟨hn.choose, hn.choose_spec.choose⟩, fun _ => hn.choose_spec.choose_spec⟩
  · exact ⟨⟨0, Fin.elim0⟩, fun h => False.elim (hε h)⟩
/-- Cardinality of one finite interval net, chosen only from its endpoints
and positive resolution; zero is used for a nonpositive resolution. -/
def intervalNetCard (a b ε : ℝ) : ℕ := (intervalNetData a b ε).val.1
/-- One finite interval net with its chosen cardinality. -/
def intervalNet (a b ε : ℝ) : Fin (intervalNetCard a b ε) → ℝ := (intervalNetData a b ε).val.2
/-- The chosen finite net lies in the interval and covers it at the
specified positive resolution. -/
theorem intervalNet_spec {a b ε : ℝ} (hε : 0 < ε) :
    (∀ i, intervalNet a b ε i ∈ Icc a b) ∧
      ∀ t ∈ Icc a b, ∃ i, |t - intervalNet a b ε i| ≤ ε :=
  (intervalNetData a b ε).property hε
end Metric
