/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedStrongLineKernelChartComparison
import RicciFlow.VolumeDichotomy.ClosedLinePrescribedSeedSequence

/-! # Directional heat comparison for every prescribed compact chart test

The initial and final charts are evaluated on the same extraction of the
original closed flows. A compact seed on the initial chart extends to the
whole closed row. Its uniform gradient-energy bound is supplied by smooth
metric comparison, and compact-mass convergence tests its evolution on
the later chart.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open RicciFlow.Geometry RicciFlow.Geometry.Operator RicciFlow.Bamler.Structure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open DifferentialGeometry.CheegerGromovCompactness Function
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

/-- Every smooth compact test on a prescribed earlier comparison has a sequence
of source tests realizing it. For this sequence every locally uniform limit of
the actual directional heat commutator vanishes at a point of positive mass. -/
theorem closedStrongLine_prescribed_seed_heat_comparison
    {h : ℝ} (hh : 0 ≤ h) (g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : ∀ n, IsRicciFlowOn (g n) (closedPoleSlab n h hh).carrier)
    (p : ℕ → N) {δ : ℕ → ℝ} (hlim : Tendsto δ atTop (𝓝 0))
    (y : ℕ → Fin 1 → ℝ → N → ℝ) {s d : ℝ} (hsd : s ≤ d) (hd : d < h) (L : ℝ)
    (X : AncientPoleLimit hh (bamlerHn (Module.finrank ℝ E))
      (fun n => closedPoleHeatPair hh n (g n) (hg n) (p n))) :
    let K (n : ℕ) := heatKernelOverOfLocallySmooth (g n) ordConnected_Icc (hg n).locallySmooth
    let D (n : ℕ) (t : ℝ) (w : N → ℝ) (x : N) :=
      (g n t).inner x (gradientFun (g n t) (y n 0 t) x) (gradientFun (g n t) w x)
    let P (n : ℕ) := kernelEvolution (g n) (K n) s
    ∀ hN : ∀ᶠ n in atTop, L ≤ pointedNashEntropy (g n) (K n) (h - 1) h (p n),
    let S := X.closedNoncollapsedPresentation hh g hg p L hN
    (∀ᶠ n in atTop, IsStrongSplittingMap (g n) (K n) h
      (closedStrongLineAdmissibleDefect δ n) 1 (p n) (y n)) →
    ∀ (g₀ : SmoothRiemannianMetric (𝓡 j) M) (z : M) (m : Set M → ℝ)
      (c : RegularSliceComparison g₀ z (fun i => S.metric i d) (S.sliceKernel d) m),
      (∀ B ∈ 𝓝 z, 0 < m B) →
      ∀ (g₁ : SmoothRiemannianMetric (𝓡 j) M) (e : ℕ → c.domain → N)
        (he : ∀ i, IsLocalDiffeomorph (𝓡 j) 𝓘(ℝ, E) ∞ (e i)), (∀ i, Injective (e i)) →
        MetricCInfConvergenceOnCompacts
          (fun i => localPullMetric (S.metric (c.seq i) s) (e i) (he i))
          (g₁.restrictOpen c.domain) (g₁.restrictOpen c.domain) →
      ∀ a : c.domain → ℝ, ContMDiff (𝓡 j) 𝓘(ℝ) ∞ a → HasCompactSupport a →
      ∃ ψ : ℕ → N → ℝ, (∀ i, ψ (X.seq (c.seq i)) = (e i).extend a 0) ∧
        (∀ n, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (ψ n)) ∧ ∀ f : c.domain → ℝ,
        ContinuousAt f ⟨z, c.contains⟩ →
        TendstoLocallyUniformly (fun i b =>
          let n := X.seq (c.seq i)
          P n (D n s (ψ n)) d (c.embed i b) - D n d (P n (ψ n) d) (c.embed i b)) f atTop →
        f ⟨z, c.contains⟩ = 0 := by
  intro K D P hN S hy g₀ z m c hm g₁ e he hin hmetric a ha hcompact
  let σ := X.seq ∘ c.seq
  obtain ⟨ψ, C, hψ, hret, _, hbound⟩ := closedLine_exists_prescribed_compact_seed_sequence
    (g₁.restrictOpen c.domain) (fun n => g n s) σ (X.seq_strict.comp c.strict)
    e he hin hmetric ha hcompact
  have hprob : ∀ᶠ n in atTop,
      IsProbabilityMeasure (conjugateKernelMeasure (g n) (K n) h (p n) s) := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (-s))]
      with n hn
    have hleft : -((n : ℝ) + 1) ≤ s := by linarith
    have htotal := hleft.trans (hsd.trans hd.le)
    have hK := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (g n) ordConnected_Icc
      (hg n).locallySmooth _ (left_mem_Icc.mpr htotal) h (right_mem_Icc.mpr htotal) htotal
    exact hK.isProbabilityMeasure_conjugate hleft (hsd.trans hd.le) le_rfl (p n)
  exact ⟨ψ, hret, hψ, closedStrongLine_actual_kernel_directional_eq_on_comparison hh g hg p
    hlim y hsd hd ψ hψ C L X hN hy (hbound _ hprob) g₀ z m c hm⟩

end RicciFlow.VolumeDichotomy
