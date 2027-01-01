/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedStrongLineKernelEvolution
import RicciFlow.VolumeDichotomy.ClosedOriginalHeatComparisonTrace

/-! # Heat commutation on the prescribed comparison embeddings

The compact mass test on the selected ancient limit turns original-row
integral decay into a pointwise equality at the chart center. The
compactness required of the two tested observables remains explicit.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open RicciFlow.Geometry RicciFlow.Geometry.Operator RicciFlow.Bamler.Structure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open RicciFlow.Bamler.Entropy
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

variable {j : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin j)) M]
  [IsManifold (𝓡 j) ∞ M] [T2Space M]

/-- On every regular-slice comparison of the prescribed presentation, the
locally uniform discrepancy between the two true propagated derivatives
vanishes at the center whenever each of its neighborhoods has positive
limit mass. Both subsequences are the ones in the given witnesses. -/
theorem closedStrongLine_actual_kernel_directional_eq_on_comparison
    {h : ℝ} (hh : 0 ≤ h) (g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : ∀ n, IsRicciFlowOn (g n) (closedPoleSlab n h hh).carrier)
    (p : ℕ → N) {δ : ℕ → ℝ} (hlim : Tendsto δ atTop (𝓝 0))
    (y : ℕ → Fin 1 → ℝ → N → ℝ) {s d : ℝ} (hsd : s ≤ d) (hd : d < h)
    (φ : ℕ → N → ℝ) (hφ : ∀ n, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (φ n)) (C L : ℝ)
    (X : AncientPoleLimit hh (bamlerHn (Module.finrank ℝ E))
      (fun n => closedPoleHeatPair hh n (g n) (hg n) (p n))) :
    let K (n : ℕ) := heatKernelOverOfLocallySmooth (g n) ordConnected_Icc (hg n).locallySmooth
    let ν (n : ℕ) (t : ℝ) := conjugateKernelMeasure (g n) (K n) h (p n) t
    let D (n : ℕ) (t : ℝ) (w : N → ℝ) (x : N) :=
      (g n t).inner x (gradientFun (g n t) (y n 0 t) x) (gradientFun (g n t) w x)
    let P (n : ℕ) := kernelEvolution (g n) (K n) s
    let diff (n : ℕ) (x : N) := P n (D n s (φ n)) d x - D n d (P n (φ n) d) x
    ∀ hN : ∀ᶠ n in atTop, L ≤ pointedNashEntropy (g n) (K n) (h - 1) h (p n),
    let S := X.closedNoncollapsedPresentation hh g hg p L hN
    (∀ᶠ n in atTop, IsStrongSplittingMap (g n) (K n) h
      (closedStrongLineAdmissibleDefect δ n) 1 (p n) (y n)) →
    (∀ᶠ n in atTop, (∫ x, normGradSqFun (g n s) (φ n) x ∂ν n s) ≤ C) →
    ∀ (g₀ : SmoothRiemannianMetric (𝓡 j) M) (z : M) (m : Set M → ℝ)
      (c : RegularSliceComparison g₀ z (fun i => S.metric i d) (S.sliceKernel d) m),
      (∀ B ∈ 𝓝 z, 0 < m B) → ∀ f : c.domain → ℝ, ContinuousAt f ⟨z, c.contains⟩ →
      TendstoLocallyUniformly (fun i x => diff (X.seq (c.seq i)) (c.embed i x)) f atTop →
      f ⟨z, c.contains⟩ = 0 := by
  intro K ν D P diff hN S hy hc g₀ z m c hm f hf ht
  obtain ⟨hi, hz⟩ := closedStrongLine_actual_kernel_directional_difference hh g hg p hlim y
    hsd hd φ hφ C hy hc
  exact c.zero_at_center_of_vanishing_integral_abs hm (fun i => diff (X.seq i)) f hf ht
    (X.seq_strict.tendsto_atTop.eventually hi) (hz.comp X.seq_strict.tendsto_atTop)

end RicciFlow.VolumeDichotomy
