/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowCompactMass
import DifferentialGeometry.Geometry.Metric.Convergence.Restriction

/-! # Compact-mass comparisons on common rows for a finite family of original charts -/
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

/-- Taking the same further rows in the metric and the kernel mass comparison preserves
every compact test and retains exactly the prescribed spatial embeddings. -/
def RegularSliceComparison.onRows {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M] [T2Space M]
    {g : SmoothRiemannianMetric (𝓡 d) M} {p : M} {G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N}
    {ν : ℕ → Measure N} {m : Set M → ℝ} (c : RegularSliceComparison g p G ν m)
    (ρ : ℕ → ℕ) (hρ : StrictMono ρ) : RegularSliceComparison g p G ν m where
  domain := c.domain
  contains := c.contains
  seq := c.seq ∘ ρ
  strict := c.strict.comp hρ
  embed := c.embed ∘ ρ
  localDiffeo i := c.localDiffeo (ρ i)
  injective i := c.injective (ρ i)
  metric := c.metric.comp_subseq hρ
  compactMass C hC := (c.compactMass C hC).comp hρ.tendsto_atTop

namespace ClosedNoncollapsedLimitPresentation
variable {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- One depth offset works for the entire finite family, before selecting a time, a test
domain, a center, or a further subsequence. In particular the earlier seed and later pole
charts can always be used on exactly the same sequence of physical closed flows. -/
theorem original_window_synchronized_slice_comparisons {a b : ℝ} (hbh : b ≤ h)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) {ι : Type*} [Finite ι]
    (K : ι → ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅) :
    let R := restrictFamily P.poleRows (Ioo a b) none
    ∃ j : ℕ, ∀ k (ρ : ℕ → ℕ), StrictMono ρ → ∀ t (ht : t ∈ interior (K k).lim.times),
      ∀ (W : Opens (K k).lim.Carrier) (p : W),
        let τ : R.times := ⟨t, (K k).lim.times_subset (interior_subset ht)⟩
        let μ := (R.conjugate.probability τ : Measure (R.flow.Slice τ))
        ∃ c : RegularSliceComparison ((K k).lim.metric t) p.val (fun i => P.metric i t)
            (P.sliceKernel t) (fun C => μ.real ((K k).lim.slice ⟨t, interior_subset ht⟩ '' C)),
          c.domain = W ∧ c.seq = (fun i => σ (ρ i + j)) ∧ ∀ i,
            ∃ hi : t ∈ ((K k).chart (ρ i + j)).times, ∀ x : c.domain,
              c.embed i x = (((K k).chart (ρ i + j)).slice ⟨t, hi⟩
                ((K k).toCarrier (ρ i + j) x.val)).val := by
  classical
  intro R
  let : Fintype ι := Fintype.ofFinite ι
  choose offset hoffset using fun k =>
    P.original_window_compact_mass_on_prescribed_maps hbh htimes σ hσ (K k)
  let j := Finset.univ.sup offset
  refine ⟨j, ?_⟩
  intro k ρ hρ t ht W p τ μ
  obtain ⟨c, hW, hc, he⟩ := hoffset k t ht W p
  have hj : offset k ≤ j := Finset.le_sup (Finset.mem_univ k)
  let θ i := ρ i + (j - offset k)
  have hθ : StrictMono θ := fun _ _ h => Nat.add_lt_add_right (hρ h) _
  have hrow (i : ℕ) : θ i + offset k = ρ i + j := by dsimp only [θ]; omega
  refine ⟨c.onRows θ hθ, hW, ?_, ?_⟩
  · funext i
    change c.seq (θ i) = _
    exact (congrFun hc (θ i)).trans (congrArg σ (hrow i))
  · intro i
    rw [← hrow i]
    exact he (θ i)

end ClosedNoncollapsedLimitPresentation
end RicciFlow.VolumeDichotomy
