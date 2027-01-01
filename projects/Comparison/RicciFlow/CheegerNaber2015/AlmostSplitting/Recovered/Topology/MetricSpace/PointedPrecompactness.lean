/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PointedCompactAssembly
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.CountableGromovRealization
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.HausdorffBallCapture
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.MeasureTheory.CountableCompatible

/-! Proper pointed precompactness from uniform finite covers of cofinal compact balls. -/
noncomputable section
open Set Filter Metric TopologicalSpace MeasureTheory
open scoped Topology
namespace Metric

/-- Uniform finite covers on cofinally many balls produce a proper pointed
subsequential limit. No source length-space or geodesic hypothesis is needed. -/
theorem exists_pointed_limit_subseq_of_closedBall_finset_covers
    (X : ℕ → Type*) [∀ i, MetricSpace (X i)] [∀ i, ProperSpace (X i)]
    (o : ∀ i, X i) (R : ℕ → ℝ) (hR : ∀ m, 0 ≤ R m)
    (hmono : Monotone R) (hRtop : Tendsto R atTop atTop)
    {u : ℕ → ℝ} {K : ℕ → ℕ → ℕ} (hu : Tendsto u atTop (𝓝 0))
    (hcover : ∀ m i n, ∃ s : Finset (closedBall (o i) (R m)), s.card ≤ K m n ∧
      ∀ y : closedBall (o i) (R m), ∃ x ∈ s, dist y x < u n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Y : Type) (dY : MetricSpace Y),
      letI := dY
      ∃ (_ : ProperSpace Y) (b : Y),
        TendstoPointedGromovHausdorff (fun i => X (φ i)) (fun i => o (φ i)) b := by
  classical
  let B (m i : ℕ) : Type _ := ↥(closedBall (o i) (R m))
  let oi (m i : ℕ) : B m i := ⟨o i, mem_closedBall_self (hR m)⟩
  let : ∀ m i, Nonempty (B m i) := fun m i => ⟨oi m i⟩
  have hdiam (m i : ℕ) : diam (univ : Set (B m i)) ≤ 2 * R m := by
    have hd := (isometry_subtype_coe : Isometry ((↑) : B m i → X i)).diam_range
    rw [Subtype.range_coe] at hd
    rw [← hd]
    exact diam_closedBall (hR m)
  obtain ⟨ψ, hψ, hex⟩ :=
    GromovHausdorff.exists_countable_compact_realizations_subseq_of_finset_covers
      B hu hdiam hcover
  choose Z mZ cZ e he L hL using hex
  let C (m i : ℕ) := B m (ψ i)
  let ci (m i : ℕ) : C m i := oi m (ψ i)
  let : ∀ m i, Nonempty (C m i) := fun m i => ⟨ci m i⟩
  let : ∀ m i, MeasurableSpace (C m i) := fun m i => borel (C m i)
  let : ∀ m i, BorelSpace (C m i) := fun _ _ => ⟨rfl⟩
  let : ∀ m, MeasurableSpace (Z m) := fun m => borel (Z m)
  let : ∀ m, BorelSpace (Z m) := fun _ => ⟨rfl⟩
  let inc (m i : ℕ) : C m i → C (m + 1) i :=
    Set.inclusion (closedBall_subset_closedBall (hmono (Nat.le_succ m)))
  have hi (m i : ℕ) : Isometry (inc m i) := fun _ _ => rfl
  let σ (m i : ℕ) : ProbabilityMeasure (C m i) := ⟨Measure.dirac (ci m i), inferInstance⟩
  obtain ⟨χ, hχ, j, _, p, hj, hgraph, _, _, hp, hjp, _⟩ :=
    exists_countable_compatible_measured_subseq C Z inc hi e he L hL ci
      (fun _ _ => rfl) σ
  have hcapture (m : ℕ) : ball (p (m + 1)) (R m) ⊆ range (j m) := by
    have hc : ball (p (m + 1) : Z (m + 1)) (R m) ∩
        (L (m + 1) : Set (Z (m + 1))) ⊆
          range (fun x : L m => (j m x : Z (m + 1))) := by
      apply ball_inter_subset_range_of_compact_graphs
        (fun i => C m (χ i)) (fun i => C (m + 1) (χ i))
        (fun i => inc m (χ i)) (fun i => (hi m (χ i)).continuous)
        (fun i => e m (χ i)) (fun i => (he m (χ i)).continuous)
        (fun i => e (m + 1) (χ i)) (fun i => he (m + 1) (χ i))
        (L m) (L (m + 1)) (fun x => (j m x : Z (m + 1)))
        (continuous_subtype_val.comp (hj m).continuous) (hgraph m)
        ((hL (m + 1)).comp hχ.tendsto_atTop) (fun i => ci (m + 1) (χ i))
        (p (m + 1)) (hp (m + 1)) (R m)
      intro i y hy
      have hyd : dist (y : X (ψ (χ i))) (o (ψ (χ i))) < R m := hy
      have hy' : (y : X (ψ (χ i))) ∈ closedBall (o (ψ (χ i))) (R m) := hyd.le
      exact ⟨⟨y, hy'⟩, rfl⟩
    intro y hy
    obtain ⟨x, hx⟩ := hc ⟨hy, y.property⟩
    exact ⟨x, Subtype.ext hx⟩
  obtain ⟨Y, dY, pY, b, hlim⟩ := exists_pointed_limit_of_compact_ball_realizations
    (fun i => X (ψ (χ i))) (fun i => o (ψ (χ i))) R hR hmono hRtop Z
    (fun m i => e m (χ i)) (fun m i => he m (χ i)) L
    (fun m => (hL m).comp hχ.tendsto_atTop) j hj p hjp hp hcapture
  exact ⟨ψ ∘ χ, hψ.comp hχ, Y, dY, pY, b, hlim⟩
end Metric
