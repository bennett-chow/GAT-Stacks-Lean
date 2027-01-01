/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowSynchronizedComparisons

/-! # Chart comparisons on the previously chosen signed-coordinate subsequence -/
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
theorem original_window_comparisons_on_fixed_subsequence {a b : ℝ} (hbh : b ≤ h)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) {ι : Type*} [Finite ι]
    (K : ι → ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅) :
    let R := restrictFamily P.poleRows (Ioo a b) none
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
  intro R
  obtain ⟨j,H⟩ := P.original_window_synchronized_slice_comparisons hbh htimes σ hσ K
  refine ⟨j, ?_⟩
  intro τ hτ k t ht W p q μ
  let ρ (i : ℕ) := τ (i+j) - j
  have hj (i : ℕ) : j ≤ τ (i+j) := (Nat.le_add_left j i).trans (hτ.id_le _)
  have same (i : ℕ) : ρ i + j = τ (i+j) := Nat.sub_add_cancel (hj i)
  have hρ : StrictMono ρ := by
    intro a b hab
    have hlt := hτ (Nat.add_lt_add_right hab j)
    have h₁ := same a
    have h₂ := same b
    omega
  obtain ⟨c,hw,hs,he⟩ := H k ρ hρ t ht W p
  refine ⟨c,hw,hs.trans (funext fun i => congrArg σ (same i)), ?_⟩
  intro i
  rw [← same i]
  exact he i

end ClosedNoncollapsedLimitPresentation
end RicciFlow.VolumeDichotomy
