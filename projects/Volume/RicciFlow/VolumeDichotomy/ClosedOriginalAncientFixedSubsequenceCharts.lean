/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowSynchronizedComparisons
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientChartMass

/-! # Common physical comparisons on every finite part of the strict-past atlas -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]

namespace ClosedNoncollapsedLimitPresentation
variable {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- For a finite collection of prescribed charts, choose one tail offset
before any further subsequence or slice is specified. Every compact mass
and every embedding then uses precisely that subsequence with this initial
segment omitted. This permits the signed fields and heat kernels to use
the same rows even if the signed atlas was selected first. -/
theorem original_strict_past_comparisons_on_fixed_subsequence
    (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ) {ι : Type*} [Finite ι]
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) :
    let R := P.originalOpenPairs none
    ∃ j : ℕ, ∀ (τ : ℕ → ℕ), StrictMono τ → ∀ k t (ht : t ∈ interior (K k).lim.times),
      ∀ (W : Opens (K k).lim.Carrier) (p : W),
        let q : R.times := ⟨t, (K k).lim.times_subset (interior_subset ht)⟩
        let μ := (R.conjugate.probability q : Measure (R.flow.Slice q))
        ∃ c : RegularSliceComparison ((K k).lim.metric t) p.val (fun i => P.metric i t)
            (P.sliceKernel t) (fun C => μ.real ((K k).lim.slice ⟨t, interior_subset ht⟩ '' C)),
          c.domain = W ∧ c.seq = (fun i => σ (τ (i+j))) ∧ ∀ i,
            ∃ hi : t ∈ ((K k).chart (τ (i+j))).times, ∀ x : c.domain,
              c.embed i x = (((K k).chart (τ (i+j))).slice ⟨t, hi⟩
                ((K k).toCarrier (τ (i+j)) x.val)).val := by
  classical
  intro R
  let : Fintype ι := Fintype.ofFinite ι
  choose off compare using fun k =>
    P.original_strict_past_compact_mass_on_prescribed_maps full hH σ hσ (K k)
  let j := Finset.univ.sup off
  refine ⟨j, ?_⟩
  intro τ hτ k t ht W p q μ
  obtain ⟨c, hw, hs, he⟩ := compare k t ht W p
  have hj : off k ≤ j := Finset.le_sup (Finset.mem_univ k)
  let row (i : ℕ) := τ (i + j) - off k
  have eq (i : ℕ) : row i + off k = τ (i + j) :=
    Nat.sub_add_cancel (hj.trans ((Nat.le_add_left j i).trans (hτ.id_le _)))
  have hrow : StrictMono row := by
    intro a b hab
    have lt := hτ (Nat.add_lt_add_right hab j)
    have e₁ := eq a
    have e₂ := eq b
    omega
  refine ⟨c.onRows row hrow, hw, ?_, ?_⟩
  · funext i
    exact (congrFun hs (row i)).trans (congrArg σ (eq i))
  · intro i
    rw [← eq i]
    exact he (row i)

end ClosedNoncollapsedLimitPresentation
end RicciFlow.VolumeDichotomy
