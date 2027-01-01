/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowNashLimit

/-! # An uncentered second moment uniform over limiting poles and heat ages -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology NNReal
namespace RicciFlow.VolumeDichotomy
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- The constant is chosen on the original terminal window before the earlier time,
pole, subsequence and compact tests. It bounds the full limiting second moment,
including for a family of moving poles and a whole band of earlier times. -/
theorem ClosedNoncollapsedLimitPresentation.exists_original_window_limit_square_budget
    {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
    {a : ℝ} (ha : a < h) (R : ℝ≥0) :
    ∃ B : ℝ, ∀ (s : ℝ), a ≤ s →
      ∀ (ι : ℕ → ℕ), Tendsto ι atTop atTop →
      ∀ (z : ∀ i, (P.poleRows (some (ι i))).flow.SpaceTime),
        (∀ᶠ i in atTop, s < ((z i).time : ℝ)) →
        (∀ᶠ i in atTop, z i ∈ (P.poleRows (some (ι i))).flow.starBall (P.terminalRow (ι i)) R) →
      ∀ {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
        (F : X → ℝ), AEStronglyMeasurable F μ →
      ∀ (n : ℕ → ℕ) (C : ∀ k, Fin (n k) → Set X) (D : ∀ k, Fin (n k) → ℕ → Set N),
        (∀ k j, MeasurableSet (C k j)) → (∀ k j i, MeasurableSet (D k j i)) →
        (∀ k, Pairwise fun j l => Disjoint (C k j) (C k l)) →
        (∀ k, ∀ᶠ i in atTop, Pairwise fun j l => Disjoint (D k j i) (D k l i)) →
        Tendsto (fun k => ∑ j, μ.real (C k j)) atTop (𝓝 1) →
        (∀ k j, IntegrableOn (fun y => F y ^ 2) (C k j) μ) →
        let t (i : ℕ) : ℝ := (z i).time
        let x (i : ℕ) : N := (z i).point.val
        let K i := heatKernelOverOfLocallySmooth (P.metric (ι i)) ordConnected_Icc
          (P.ricciFlow (ι i)).locallySmooth
        let ν i := conjugateKernelMeasure (P.metric (ι i)) (K i) (t i) (x i) s
        let f i := kernelPotential (P.metric (ι i)) (K i) s (t i) (x i)
        (∀ k j, Tendsto (fun i => ∫ y in D k j i, f i y ^ 2 ∂ν i) atTop
          (𝓝 (∫ y in C k j, F y ^ 2 ∂μ))) →
        MemLp F 2 μ ∧ (∫ y, F y ^ 2 ∂μ) ≤ B := by
  obtain ⟨B, hb⟩ := P.original_window_kernel_potential_square_bound ha R
  refine ⟨B, ?_⟩
  intro s hs ι hι z age window X _ μ _ F meas n C D hC hD dis rows mass loc t x K ν f second
  have rowBound : ∀ᶠ i in atTop, Integrable (fun y => f i y ^ 2) (ν i) ∧
      (∫ y, f i y ^ 2 ∂ν i) ≤ B := by
    filter_upwards [hι.eventually hb, hι.eventually (P.original_band_kernel_potential_variance ha),
      window, age] with i hi var hz ht
    exact ⟨(var s (t i) hs ht (z i).time.2.2 (x i)).2.1.integrable_sq,
      hi (z i) hz s hs ht⟩
  obtain ⟨hF, budget, _⟩ := closedKernel_limit_mean_of_compact_square_tests μ F meas ν f
    n C D hC hD dis rows mass loc second rowBound
  exact ⟨hF, budget⟩

end RicciFlow.VolumeDichotomy
