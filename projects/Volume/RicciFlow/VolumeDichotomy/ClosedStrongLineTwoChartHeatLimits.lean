/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedStrongLineKernelChartComparison
import RicciFlow.VolumeDichotomy.ClosedLinePrescribedSeedSequence

/-! # Commutation for heat tests on two independent original slice charts

The initial compact test lives on the earlier chart. The later pole is
tested using the prescribed comparison and its actual compact masses.
Both use the same original closed rows, even for different chart carriers.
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

variable {k : ℕ} {A : Type*} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin k)) A]
  [IsManifold (𝓡 k) ∞ A] [T2Space A]

/-- The limits of the two original directional heat observables agree at the
later center. Both observables use the literal zero extension of the earlier
test on each selected row. The later comparison can have a different domain. -/
theorem closedStrongLine_two_chart_heat_limits_eq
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
      ∀ (g₁ : SmoothRiemannianMetric (𝓡 k) A) (e : ℕ → A → N)
        (he : ∀ i, IsLocalDiffeomorph (𝓡 k) 𝓘(ℝ, E) ∞ (e i)), (∀ i, Injective (e i)) →
        MetricCInfConvergenceOnCompacts
          (fun i => localPullMetric (S.metric (c.seq i) s) (e i) (he i)) g₁ g₁ →
      ∀ a : A → ℝ, ContMDiff (𝓡 k) 𝓘(ℝ) ∞ a → HasCompactSupport a →
        let ψ i := (e i).extend a 0
        ∀ U V : c.domain → ℝ, ContinuousAt U ⟨z, c.contains⟩ →
          ContinuousAt V ⟨z, c.contains⟩ →
          TendstoLocallyUniformly (fun i b =>
            let n := X.seq (c.seq i)
            P n (D n s (ψ i)) d (c.embed i b)) U atTop →
          TendstoLocallyUniformly (fun i b =>
            let n := X.seq (c.seq i)
            D n d (P n (ψ i) d) (c.embed i b)) V atTop →
          U ⟨z, c.contains⟩ = V ⟨z, c.contains⟩ := by
  intro K D P hN S hy g₀ z m c hm g₁ e he hin hmetric a ha hcompact ψ U V hU hV hleft hright
  let σ := X.seq ∘ c.seq
  obtain ⟨φ, C, hφ, hret, _, hbound⟩ := closedLine_exists_prescribed_compact_seed_sequence
    g₁ (fun n => g n s) σ (X.seq_strict.comp c.strict) e he hin hmetric ha hcompact
  have hprob : ∀ᶠ n in atTop,
      IsProbabilityMeasure (conjugateKernelMeasure (g n) (K n) h (p n) s) := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (-s))]
      with n hn
    have hleft : -((n : ℝ) + 1) ≤ s := by linarith
    have htotal := hleft.trans (hsd.trans hd.le)
    have hK := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (g n) ordConnected_Icc
      (hg n).locallySmooth _ (left_mem_Icc.mpr htotal) h (right_mem_Icc.mpr htotal) htotal
    exact hK.isProbabilityMeasure_conjugate hleft (hsd.trans hd.le) le_rfl (p n)
  have hzero := closedStrongLine_actual_kernel_directional_eq_on_comparison hh g hg p
    hlim y hsd hd φ hφ C L X hN hy (hbound _ hprob) g₀ z m c hm (U - V) (hU.sub hV)
  apply sub_eq_zero.mp
  apply hzero
  have hdiff := hleft.sub hright
  apply hdiff.congr
  intro i b
  dsimp only [Function.comp_apply, Pi.sub_apply]
  rw [show φ (X.seq (c.seq i)) = ψ i from hret i]

end RicciFlow.VolumeDichotomy
