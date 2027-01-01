/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.LocalSlopePatches
import RicciFlow.Analysis.Estimates.BufferedDistanceRecovery
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-! A concrete recovery family through the original approximation maps.
Buffered local slope patches and a fixed distortion tolerance are chosen on
the proper target space. Nearby anchors supplied by the maps transfer those
patches to every sufficiently accurate source. The finitely many coarse
initial members use zero. No subsequence or new comparison map is introduced. -/

noncomputable section
open Set Metric Filter Bundle Manifold MeasureTheory
open scoped NNReal ENNReal Topology Manifold ContDiff BoundedContinuousFunction
namespace RicciFlow.Analysis.Estimates
open DifferentialGeometry Geometry.Operator Geometry.Riemannian Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- The local slope patches select one recovery family on the original source
sequence and original maps. A fixed continuous slope majorant controls the
actual gradients, with a uniform error coefficient times the distortion. -/
theorem exists_compact_recovery_family_of_slope_majorant
    (M : ℕ → Type*) [∀ n, MetricSpace (M n)] [∀ n, ProperSpace (M n)]
    [∀ n, ChartedSpace H (M n)] [∀ n, IsManifold I ∞ (M n)]
    (g : ∀ n, SmoothRiemannianMetric I (M n))
    (hmetric : ∀ n (x y : M n), edist x y = riemannianEDistOf (g n) x y)
    (o : ∀ n, M n) {Y : Type*} [MetricSpace Y] [ProperSpace Y] (z : Y)
    {t b B R : ℝ} (hR : 0 < R) (htb : t < b) (hbB : b < B) (hBR : B < R)
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    (F : ∀ n, Metric.closedBall (o n) R → Y)
    (hbase : ∀ n, F n ⟨o n, mem_closedBall_self hR.le⟩ = z)
    (hdist : ∀ n (x y : Metric.closedBall (o n) R),
      |dist (F n x) (F n y) - dist (x : M n) y| ≤ δ n)
    (hdense : ∀ n y, y ∈ Metric.ball z R → ∃ x, dist (F n x) y ≤ δ n)
    (φ : Y →ᵇ ℝ) {L : ℝ≥0} (hφ : LipschitzWith L φ)
    (hsupp : tsupport φ ⊆ Metric.closedBall z t)
    (A : Y →ᵇ ℝ) (hmajor : ∀ y, (asymptoticLipschitz φ y).toReal ≤ A y)
    {η : ℝ} (hη : 0 < η) :
    let : ∀ n, MeasurableSpace (M n) := fun n => borel (M n)
    let : ∀ n, BorelSpace (M n) := fun _ => ⟨rfl⟩
    ∃ (K : ℝ≥0) (κ : ℝ), 0 ≤ κ ∧ ∃ u : ∀ n, M n → ℝ,
      (∀ n, LipschitzWith K (u n)) ∧ (∀ n, HasCompactSupport (u n)) ∧
      (∀ n, tsupport (u n) ⊆ Metric.ball (o n) R) ∧
      (∀ n x, |u n x| ≤ ‖φ‖) ∧
      (∀ᶠ n in atTop, ∀ x : Metric.closedBall (o n) R,
        |u n x - φ (F n x)| ≤ (L : ℝ) * δ n) ∧
      ∀ n, ∀ᵐ x ∂riemannianVolumeMeasure I (M n) (g n),
        ∀ hx : x ∈ Metric.closedBall (o n) R,
          normGradSqFun (g n) (u n) x ≤ (A (F n ⟨x, hx⟩) + η + κ * δ n) ^ 2 := by
  classical
  let : ∀ n, MeasurableSpace (M n) := fun n => borel (M n)
  let : ∀ n, BorelSpace (M n) := fun _ => ⟨rfl⟩
  obtain ⟨s, r, ℓ, τ, hτ, hp, hcover, htol⟩ :=
    exists_uniform_buffered_slope_patches hφ A.continuous hmajor z htb hbB hBR hη
  let P : ℝ≥0 := 2 * ∑ i : s, Real.toNNReal (1 / (2 * r i))
  let K : ℝ≥0 := ∑ i : s, (‖φ‖₊ * P + ℓ i)
  let κ : ℝ := (L : ℝ) * (Fintype.card s : ℝ) * (P : ℝ)
  have hκ : 0 ≤ κ := by dsimp only [κ]; positivity
  have hA (y : Y) : 0 ≤ A y := ENNReal.toReal_nonneg.trans (hmajor y)
  have hC (y : Y) : |φ y| ≤ (‖φ‖₊ : ℝ) := φ.norm_coe_le_norm y
  have hgood (n : ℕ) (hn : δ n < τ) :
      ∃ u : M n → ℝ, LipschitzWith K u ∧ HasCompactSupport u ∧
        tsupport u ⊆ Metric.ball (o n) R ∧ (∀ x, |u x| ≤ ‖φ‖) ∧
        (∀ x : Metric.closedBall (o n) R, |u x - φ (F n x)| ≤ (L : ℝ) * δ n) ∧
        ∀ᵐ x ∂riemannianVolumeMeasure I (M n) (g n),
          ∀ hx : x ∈ Metric.closedBall (o n) R,
            normGradSqFun (g n) u x ≤ (A (F n ⟨x, hx⟩) + η + κ * δ n) ^ 2 := by
    obtain ⟨htn, hbn, hin⟩ := htol (δ n) (hδ n) hn
    have hcent (i : s) : (i : Y) ∈ Metric.ball z R :=
      (mem_closedBall.mp (hp i i.property).1).trans_lt hBR
    choose a ha using fun i : s => hdense n i (hcent i)
    have hh := exists_compact_recovery_of_buffered_distance_patches (g n) (hmetric n)
      (o n) z hR (hbB.le.trans hBR.le) htn hbn (hδ n) hη.le (F n) (hbase n) (hdist n)
      (fun i : s => (i : Y)) (fun i : s => r i) a
      (fun i => (hp i i.property).1) (fun i => (hp i i.property).2.1)
      (fun i => (hin i i.property).1) (fun i => (hin i i.property).2) ha
      (fun y hy => by
        obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (hcover hy)
        exact ⟨⟨i, hi⟩, hyi⟩)
      L ‖φ‖₊ hC hsupp (fun i : s => ℓ i) (fun i => (hp i i.property).2.2.1)
      (fun i => (hp i i.property).2.2.2.1) A hA
      (fun i y hy => ((hp i i.property).2.2.2.2 y hy).le)
    obtain ⟨u, hu, huc, hus, hub, hue, hug⟩ := hh
    refine ⟨u, hu, huc, hus, hub, hue, ?_⟩
    filter_upwards [hug] with x hx
    intro hxD
    have heq : (L : ℝ) * δ n * (Fintype.card s : ℝ) * (P : ℝ) = κ * δ n := by
      dsimp only [κ]
      ring
    have hh := hx hxD
    change normGradSqFun (g n) u x ≤
      (A (F n ⟨x, hxD⟩) + η + (L : ℝ) * δ n * (Fintype.card s : ℝ) * (P : ℝ)) ^ 2 at hh
    rwa [heq] at hh
  have hall (n : ℕ) :
      ∃ u : M n → ℝ, LipschitzWith K u ∧ HasCompactSupport u ∧
        tsupport u ⊆ Metric.ball (o n) R ∧ (∀ x, |u x| ≤ ‖φ‖) ∧
        (δ n < τ → ∀ x : Metric.closedBall (o n) R,
          |u x - φ (F n x)| ≤ (L : ℝ) * δ n) ∧
        ∀ᵐ x ∂riemannianVolumeMeasure I (M n) (g n),
          ∀ hx : x ∈ Metric.closedBall (o n) R,
            normGradSqFun (g n) u x ≤ (A (F n ⟨x, hx⟩) + η + κ * δ n) ^ 2 := by
    by_cases hn : δ n < τ
    · obtain ⟨u, hu, hc, hs, hb, he, hg⟩ := hgood n hn
      exact ⟨u, hu, hc, hs, hb, fun _ => he, hg⟩
    · refine ⟨fun _ => 0, (LipschitzWith.const (0 : ℝ)).weaken bot_le,
        HasCompactSupport.zero, ?_, ?_, fun h => (hn h).elim, ?_⟩
      · simp
      · intro x
        simpa only [abs_zero] using norm_nonneg φ
      · apply Eventually.of_forall
        intro x hx
        simp only [normGradSqFun, gradFun_const, ContinuousLinearMap.map_zero]
        exact sq_nonneg _
  choose u hu hc hs hb he hg using hall
  refine ⟨K, κ, hκ, u, hu, hc, hs, hb, ?_, hg⟩
  filter_upwards [hδlim.eventually (gt_mem_nhds hτ)] with n hn
  exact he n hn

end RicciFlow.Analysis.Estimates
