/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.NestedHausdorff
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.MeasureTheory.HausdorffMeasureLimit

/-! Simultaneous compatible compact graphs, measures and basepoints.
Arbitrary source probabilities need not agree under inclusions; no measure
compatibility is asserted without an additional source restriction identity. -/

noncomputable section
open Set Metric Filter TopologicalSpace
open scoped Topology
open MeasureTheory
namespace Metric

/-- One subsequence extracts all adjacent graphs, original probabilities and compatible
basepoints. -/
theorem exists_countable_compatible_measured_subseq
    (X : ℕ → ℕ → Type*) [∀ m n, MetricSpace (X m n)]
    [∀ m n, CompactSpace (X m n)] [∀ m n, Nonempty (X m n)]
    [∀ m n, MeasurableSpace (X m n)] [∀ m n, BorelSpace (X m n)]
    (Z : ℕ → Type*) [∀ m, MetricSpace (Z m)] [∀ m, CompactSpace (Z m)]
    [∀ m, MeasurableSpace (Z m)] [∀ m, BorelSpace (Z m)]
    (i : ∀ m n, X m n → X (m + 1) n) (hi : ∀ m n, Isometry (i m n))
    (e : ∀ m n, X m n → Z m) (he : ∀ m n, Isometry (e m n))
    (L : ∀ m, NonemptyCompacts (Z m))
    (hL : ∀ m, Tendsto (fun n => hausdorffDist (range (e m n)) (L m : Set (Z m)))
      atTop (𝓝 0))
    (o : ∀ m n, X m n) (ho : ∀ m n, i m n (o m n) = o (m + 1) n)
    (σ : ∀ m n, ProbabilityMeasure (X m n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (j : ∀ m, L m → L (m + 1)) (ν : ∀ m, ProbabilityMeasure (Z m))
        (p : ∀ m, L m),
        (∀ m, Isometry (j m)) ∧
        (∀ m, Tendsto (fun n => hausdorffDist
          (range fun x => (e m (φ n) x, e (m + 1) (φ n) (i m (φ n) x)))
          (range fun x : L m => ((x : Z m), (j m x : Z (m + 1))))) atTop (𝓝 0)) ∧
        (∀ m, Tendsto (fun n => (σ m (φ n)).map (e m (φ n))) atTop (𝓝 (ν m))) ∧
        (∀ m, (ν m : Measure (Z m)) (L m : Set (Z m)) = 1) ∧
        (∀ m, Tendsto (fun n => e m (φ n) (o m (φ n))) atTop (𝓝 (p m : Z m))) ∧
        (∀ m, j m (p m) = p (m + 1)) ∧
        ∀ m (x : ∀ n, X m (φ n)) (z : L m),
          Tendsto (fun n => e m (φ n) (x n)) atTop (𝓝 (z : Z m)) →
          Tendsto (fun n => e (m + 1) (φ n) (i m (φ n) (x n)))
            atTop (𝓝 (j m z : Z (m + 1))) := by
  let gs (m n : ℕ) : NonemptyCompacts (Z m × Z (m + 1)) :=
    ⟨⟨range (fun x => (e m n x, e (m + 1) n (i m n x))),
      isCompact_range ((he m n).continuous.prodMk
        ((he (m + 1) n).comp (hi m n)).continuous)⟩, range_nonempty _⟩
  let es (m n : ℕ) : NonemptyCompacts (Z m) :=
    ⟨⟨range (e m n), isCompact_range (he m n).continuous⟩, range_nonempty _⟩
  let v (n : ℕ) (m : ℕ) := (gs m n, (σ m n).map (e m n), e m n (o m n))
  obtain ⟨vlim, φ, hφ, hv⟩ := CompactSpace.tendsto_subseq v
  let G (m : ℕ) := (vlim m).1
  let ν (m : ℕ) := (vlim m).2.1
  let p (m : ℕ) := (vlim m).2.2
  have hgs (m : ℕ) : Tendsto (fun n => gs m (φ n)) atTop (𝓝 (G m)) :=
    ((tendsto_pi_nhds.mp hv) m).fst_nhds
  have hν (m : ℕ) : Tendsto (fun n => (σ m (φ n)).map (e m (φ n))) atTop (𝓝 (ν m)) :=
    ((tendsto_pi_nhds.mp hv) m).snd_nhds.fst_nhds
  have hp (m : ℕ) : Tendsto (fun n => e m (φ n) (o m (φ n))) atTop (𝓝 (p m)) :=
    ((tendsto_pi_nhds.mp hv) m).snd_nhds.snd_nhds
  have hes (m : ℕ) : Tendsto (fun n => es m (φ n)) atTop (𝓝 (L m)) :=
    tendsto_iff_dist_tendsto_zero.mpr ((hL m).comp hφ.tendsto_atTop)
  have hpL (m : ℕ) : p m ∈ L m :=
    NonemptyCompacts.mem_of_tendsto_of_eventually_mem (hes m) (hp m)
      (Eventually.of_forall fun n => mem_range_self (o m (φ n)))
  have hνL (m : ℕ) : (ν m : Measure (Z m)) (L m : Set (Z m)) = 1 := by
    apply ProbabilityMeasure.measure_eq_one_of_tendsto_hausdorff (hes m) (hν m)
    intro n
    rw [ProbabilityMeasure.map_apply' _ (he m (φ n)).continuous.measurable.aemeasurable
      (es m (φ n)).isCompact.measurableSet]
    change (σ m (φ n) : Measure (X m (φ n))) ((e m (φ n)) ⁻¹' range (e m (φ n))) = 1
    rw [preimage_range, measure_univ]
  have hex (m : ℕ) := exists_isometry_of_tendsto_compact_graphs
    (fun n => X m (φ n)) (fun n => e m (φ n))
    (fun n => e (m + 1) (φ n) ∘ i m (φ n)) (fun n => he m (φ n))
    (fun n => (he (m + 1) (φ n)).comp (hi m (φ n)))
    (L m) (G m) ((hL m).comp hφ.tendsto_atTop)
    (tendsto_iff_dist_tendsto_zero.mp (hgs m))
  choose j hj hgraph hmove using hex
  have hlanding (m : ℕ) (z : L m) : j m z ∈ L (m + 1) := by
    obtain ⟨x, hx⟩ := ContinuousMap.exists_source_tendsto_of_hausdorffDist
      (fun n => X m (φ n)) (fun n => ⟨e m (φ n), (he m (φ n)).continuous⟩)
      ((hL m).comp hφ.tendsto_atTop) z.property
    exact NonemptyCompacts.mem_of_tendsto_of_eventually_mem (hes (m + 1)) (hmove m x z hx)
      (Eventually.of_forall fun n => mem_range_self (i m (φ n) (x n)))
  let j' (m : ℕ) (z : L m) : L (m + 1) := ⟨j m z, hlanding m z⟩
  let p' (m : ℕ) : L m := ⟨p m, hpL m⟩
  refine ⟨φ, hφ, j', ν, p', (fun m x y => hj m x y), ?_, hν, hνL, hp, ?_, hmove⟩
  · intro m
    exact (hgraph m) ▸ tendsto_iff_dist_tendsto_zero.mp (hgs m)
  · intro m
    apply Subtype.ext
    have hh := hmove m (fun n => o m (φ n)) (p' m) (hp m)
    apply tendsto_nhds_unique hh
    exact (hp (m + 1)).congr fun n => by dsimp only [Function.comp_apply]; rw [ho]
end Metric
