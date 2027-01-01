/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMovingTimeNashCompactFamilies
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowPotentialMoment
import RicciFlow.VolumeDichotomy.ClosedCompactPotentialLimitMean

/-! # Full Nash convergence from local mass and both local potential moments -/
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

/-- At original poles in a common terminal window, mass and both compact
potential moments determine the full limit of the pointed Nash entropies.
A family of chart tests can change with the desired mass precision. -/
theorem ClosedNoncollapsedLimitPresentation.original_nash_limit_from_local_potential_moments
    {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
    (s : ℝ) (hs : s < h) (ι : ℕ → ℕ) (hι : Tendsto ι atTop atTop)
    (z : ∀ i, (P.poleRows (some (ι i))).flow.SpaceTime)
    (age : ∀ᶠ i in atTop, s < ((z i).time : ℝ)) (R : ℝ≥0)
    (window : ∀ᶠ i in atTop, z i ∈
      (P.poleRows (some (ι i))).flow.starBall (P.terminalRow (ι i)) R)
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (F : X → ℝ) (measF : AEStronglyMeasurable F μ)
    (n : ℕ → ℕ) (C : ∀ k, Fin (n k) → Set X) (D : ∀ k, Fin (n k) → ℕ → Set N)
    (hC : ∀ k j, MeasurableSet (C k j)) (hD : ∀ k j i, IsCompact (D k j i))
    (disj : ∀ k, Pairwise fun j l => Disjoint (C k j) (C k l))
    (rows : ∀ k, ∀ᶠ i in atTop, Pairwise fun j l => Disjoint (D k j i) (D k l i))
    (mass : Tendsto (fun k => ∑ j, μ.real (C k j)) atTop (𝓝 1))
    (loc : ∀ k j, IntegrableOn (fun y => F y ^ 2) (C k j) μ) :
    let t (i : ℕ) : ℝ := (z i).time
    let x (i : ℕ) : N := (z i).point.val
    let K i := heatKernelOverOfLocallySmooth (P.metric (ι i)) ordConnected_Icc
      (P.ricciFlow (ι i)).locallySmooth
    let ν i := conjugateKernelMeasure (P.metric (ι i)) (K i) (t i) (x i) s
    let f i := kernelPotential (P.metric (ι i)) (K i) s (t i) (x i)
    (∀ k j, Tendsto (fun i => (ν i).real (D k j i)) atTop (𝓝 (μ.real (C k j)))) →
    (∀ k j, Tendsto (fun i => ∫ y in D k j i, f i y ∂ν i) atTop
      (𝓝 (∫ y in C k j, F y ∂μ))) →
    (∀ k j, Tendsto (fun i => ∫ y in D k j i, f i y ^ 2 ∂ν i) atTop
      (𝓝 (∫ y in C k j, F y ^ 2 ∂μ))) →
    MemLp F 2 μ ∧ Tendsto (fun i => pointedNashEntropy (P.metric (ι i)) (K i) s (t i) (x i))
      atTop (𝓝 ((∫ y, F y ∂μ) - (Module.finrank ℝ E : ℝ) / 2)) := by
  intro t x K ν f masses first second
  obtain ⟨B, hb⟩ := P.original_window_kernel_potential_square_bound hs R
  have rowBound : ∀ᶠ i in atTop, Integrable (fun y => f i y ^ 2) (ν i) ∧
      (∫ y, f i y ^ 2 ∂ν i) ≤ B := by
    filter_upwards [hι.eventually hb, hι.eventually (P.original_band_kernel_potential_variance hs),
      window, age] with i hi var hz ht
    exact ⟨(var s (t i) le_rfl ht (z i).time.2.2 (x i)).2.1.integrable_sq,
      hi (z i) hz s le_rfl ht⟩
  obtain ⟨integrable, _, means⟩ := closedKernel_limit_mean_of_compact_square_tests μ F measF ν f
    n C D hC (fun k j i => (hD k j i).measurableSet) disj rows mass loc second rowBound
  exact ⟨integrable, P.original_nash_limit_of_moving_pole_compact_families hs ι hι t
    (age.mono fun i hi => ⟨hi, (z i).time.2.2⟩) x n D hD rows _ _ mass means masses first⟩

end RicciFlow.VolumeDichotomy
