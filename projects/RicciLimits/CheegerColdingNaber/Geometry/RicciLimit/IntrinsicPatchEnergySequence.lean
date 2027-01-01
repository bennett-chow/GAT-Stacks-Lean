/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.IntrinsicPatchEnergyTransplant
import CheegerColdingNaber.MeasureTheory.FinitePatchCostLimit

/-! Constructed finite-region competitors on every source of a measured realization. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory Function Metric
open scoped Manifold ContDiff Topology NNReal ENNReal ProbabilityTheory
namespace DifferentialGeometry
open Geometry.Operator Integral.Measure Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Fixed buffered local target slopes and separated continuity regions produce
competitors on every original source manifold. Their global constants tend to
the target constant, their realization errors tend uniformly to zero, and their
energy upper limit is the finite local cost in the actual limit probability.
Early indices use ordinary intrinsic extension, so no index is discarded. -/
theorem exists_intrinsic_hausdorff_patch_energy_sequence
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {Z ι : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [Fintype ι]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) 1 → Z)
    (he : ∀ i x y, edist (e i x) (e i y) = riemannianEDistOf (g i) (x : M i) (y : M i))
    (S : TopologicalSpace.NonemptyCompacts Z)
    (hHaus : Tendsto (fun i => hausdorffDist (range (e i)) (S : Set Z)) atTop (𝓝 0))
    {F : Z → ℝ} {A d : ℝ≥0} (hF : LipschitzWith A F) (hd : 0 < d)
    (z : ι → Z) (r R : ι → ℝ) (K : ι → ℝ≥0) (hKA : ∀ j, K j ≤ A)
    (hrR : ∀ j, r j < R j)
    (hlocal : ∀ j, LipschitzOnWith (K j) F ((S : Set Z) ∩ closedBall (z j) (R j)))
    (hsep : ∀ j k, j ≠ k → ∀ x ∈ closedBall (z j) (r j),
      ∀ y ∈ closedBall (z k) (r k), (d : ℝ) ≤ dist x y)
    (ν : ProbabilityMeasure Z)
    (hbd : ∀ j, (ν : Measure Z) (frontier (ball (z j) (r j))) = 0) :
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (o i) 1 (by norm_num)).map (e i))
      atTop (𝓝 ν) →
    ∃ (f : ∀ i, M i → ℝ) (C : ℕ → ℝ≥0),
      Tendsto (fun i => (C i : ℝ)) atTop (𝓝 (A : ℝ)) ∧
      (∀ i x y, edist (f i x) (f i y) ≤ (C i : ℝ≥0∞) * riemannianEDistOf (g i) x y) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
        ∀ x : riemannianClosedBallOf (g i) (o i) 1, |f i x - F (e i x)| < ε) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
        (∫ x in riemannianBallOf (g i) (o i) 1, normGradSqFun (g i) (f i) x
          ∂riemannianVolumeMeasure I (M i) (g i)) /
          (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) 1) ≤
        (∑ j, (K j : ℝ) ^ 2 * (ν : Measure Z).real (ball (z j) (r j))) +
          (A : ℝ) ^ 2 * (ν : Measure Z).real (⋃ j, ball (z j) (r j))ᶜ + ε := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hν
  let δ (i : ℕ) := hausdorffDist (range (e i)) (S : Set Z)
  let C (i : ℕ) : ℝ≥0 := A + 2 * (2 * A * (δ i).toNNReal) / d
  let νi (i : ℕ) := (riemannianBallProbability (g i) (hg i) (o i) 1 (by norm_num)).map (e i)
  let energy (i : ℕ) (f : M i → ℝ) :=
    (∫ x in riemannianBallOf (g i) (o i) 1, normGradSqFun (g i) f x
      ∂riemannianVolumeMeasure I (M i) (g i)) /
      (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) 1)
  let cost (i : ℕ) := (∑ j, (K j : ℝ) ^ 2 * (νi i : Measure Z).real (ball (z j) (r j))) +
    (C i : ℝ) ^ 2 * (νi i : Measure Z).real (⋃ j, ball (z j) (r j))ᶜ
  let good (i : ℕ) : Prop := ∀ j, r j + δ i ≤ R j
  have hC (i : ℕ) : (C i : ℝ) = A + 2 * (2 * (A : ℝ) * δ i) / d := by
    simp only [C, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat,
      Real.coe_toNNReal (δ i) (show 0 ≤ δ i from hausdorffDist_nonneg)]
  have hClim : Tendsto (fun i => (C i : ℝ)) atTop (𝓝 (A : ℝ)) := by
    simp only [hC]
    have ht := ((hHaus.const_mul (2 * (A : ℝ))).const_mul 2).div_const (d : ℝ)
    simpa only [mul_zero, zero_div, add_zero] using ht.const_add (A : ℝ)
  have hgood : ∀ᶠ i in atTop, good i := by
    apply eventually_all.mpr
    intro j
    filter_upwards [hHaus.eventually (gt_mem_nhds (sub_pos.mpr (hrR j)))] with i hi
    change δ i < R j - r j at hi
    linarith
  have hex (i : ℕ) : ∃ f : M i → ℝ,
      (∀ x y, edist (f x) (f y) ≤ (C i : ℝ≥0∞) * riemannianEDistOf (g i) x y) ∧
      (∀ x : riemannianClosedBallOf (g i) (o i) 1, |f x - F (e i x)| ≤ 2 * (A : ℝ) * δ i) ∧
      (good i → energy i f ≤ cost i) := by
    by_cases hi : good i
    · let c : riemannianClosedBallOf (g i) (o i) 1 := ⟨o i, by
        change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal 1
        rw [riemannianEDistOf_self]
        exact bot_le⟩
      have hfin := hausdorffEDist_ne_top_of_nonempty_of_bounded
        (show (range (e i)).Nonempty from ⟨e i c, mem_range_self c⟩) S.nonempty
        (isCompact_univ.isBounded.subset (subset_univ _)) S.isCompact.isBounded
      obtain ⟨f, hf, hfclose, henergy⟩ := exists_intrinsic_hausdorff_patch_energy_transplant
        (g i) (hg i) (o i) (by norm_num : (0 : ℝ) < 1) (e i) (he i) hF hd
        S.isCompact S.nonempty hfin z r R K hKA hi hlocal hsep
      exact ⟨f, hf, hfclose, fun _ => henergy⟩
    · obtain ⟨f, hf, heq⟩ := exists_intrinsic_lipschitz_extension_of_realization
        (g i) (e i) (he i) hF
      have hAC : A ≤ C i := le_add_of_nonneg_right (by positivity)
      refine ⟨f, fun x y => (hf x y).trans ?_, ?_, fun h => (hi h).elim⟩
      · exact mul_le_mul (ENNReal.coe_le_coe.mpr hAC) le_rfl (by positivity) (by positivity)
      · intro x
        rw [heq x, sub_self, abs_zero]
        exact mul_nonneg (by positivity) hausdorffDist_nonneg
  choose f hf hfclose henergy using hex
  refine ⟨f, C, hClim, hf, ?_, ?_⟩
  · have herr : Tendsto (fun i => 2 * (A : ℝ) * δ i) atTop (𝓝 0) := by
      simpa only [mul_zero] using hHaus.const_mul (2 * (A : ℝ))
    intro ε hε
    filter_upwards [herr.eventually (gt_mem_nhds hε)] with i hi
    exact fun x => (hfclose i x).trans_lt hi
  · have hcost := tendsto_finite_patch_energy_cost hν
      (fun j => ball (z j) (r j)) hbd (fun j => (K j : ℝ)) hClim
    intro ε hε
    filter_upwards [hgood, hcost.eventually (gt_mem_nhds (by
      linarith : (∑ j, (K j : ℝ) ^ 2 * (ν : Measure Z).real (ball (z j) (r j))) +
        (A : ℝ) ^ 2 * (ν : Measure Z).real (⋃ j, ball (z j) (r j))ᶜ <
        (∑ j, (K j : ℝ) ^ 2 * (ν : Measure Z).real (ball (z j) (r j))) +
        (A : ℝ) ^ 2 * (ν : Measure Z).real (⋃ j, ball (z j) (r j))ᶜ + ε))] with i hi hj
    exact (henergy i hi).trans hj.le
end DifferentialGeometry
