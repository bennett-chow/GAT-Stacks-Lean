/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Compactness.MetricGramTimeJets
import RicciFlow.Analysis.Calculus.Compactness.MixedToFullJetConvergence
import RicciFlow.Analysis.Calculus.Compactness.CanonicalSmoothConvergence
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.ClosedRegularity

/-! # Full spacetime Gram convergence from intrinsic Ricci flow metric convergence -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Flow.Compactness
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Intrinsic spatial metric convergence for actual Ricci flows controls every
mixed time/spatial derivative of the actual scalar Gram coefficients, uniformly
on compact chart sets through the final time. -/
theorem tendstoUniformlyOn_mixed_chartGram_jets_closed_window
    {D : RealTimeInterval} (S : ℕ → SolutionOn (I := I) (M := M) D)
    (hS : ∀ n, IsSolutionOn (S n))
    (S₀ : SolutionOn (I := I) (M := M) D) (hS₀ : IsSolutionOn S₀)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hcarrier : D.carrier = Icc a b) (hreg : Ioo a b ⊆ D.regular)
    (R : SmoothRiemannianMetric I M)
    (hconv : ∀ Q : Set M, IsCompact Q → ∀ r : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc c b,
        metricDerivNormSupOn Q r ((S n).base.metric t) (S₀.base.metric t) R < ε)
    (p : M) (i j : Fin (Module.finrank ℝ E))
    {K : Set E} (hK : IsCompact K) (hKt : K ⊆ (extChartAt I p).target) (q r : ℕ) :
    TendstoUniformlyOn
      (fun n z => iteratedFDeriv ℝ r
        (fun y => iteratedDerivWithin q (fun s => chartGramOnE ((S n).base.metric s) p i j y)
          (Icc c b) z.1) z.2)
      (fun z => iteratedFDeriv ℝ r
        (fun y => iteratedDerivWithin q (fun s => chartGramOnE (S₀.base.metric s) p i j y)
          (Icc c b) z.1) z.2) atTop (Icc c b ×ˢ K) := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Fin.pos i)⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := uniform_ordinary_metric_jets_of_metric_convergence_on_closed_interval
    S hS S₀ hS₀ hac hcb hcarrier hreg isCompact_Icc Subset.rfl p
    (isOpen_extChartAt_target (I := I) p) Subset.rfl R hconv hK hKt r q ![i, j]
    (ε / 2) (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with n hn
  intro z hz
  have hh := hN n hn z.1 hz.1 z.2 hz.2
  simp_rw [← iteratedDerivWithin_chartGram_eq_metric_component
    (S n) (hS n) hac hcb hcarrier hreg p i j q hz.1,
    ← iteratedDerivWithin_chartGram_eq_metric_component
      S₀ hS₀ hac hcb hcarrier hreg p i j q hz.1] at hh
  rw [dist_comm, dist_eq_norm]
  exact hh.trans_lt (half_lt_self hε)

/-- The same intrinsic Ricci flow convergence gives every full spacetime
within-derivative on a relatively compact open chart set and closed time window. -/
theorem tendstoUniformlyOn_full_chartGram_jets_closed_window
    {D : RealTimeInterval} (S : ℕ → SolutionOn (I := I) (M := M) D)
    (hS : ∀ n, IsSolutionOn (S n))
    (S₀ : SolutionOn (I := I) (M := M) D) (hS₀ : IsSolutionOn S₀)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hcarrier : D.carrier = Icc a b) (hreg : Ioo a b ⊆ D.regular)
    (R : SmoothRiemannianMetric I M)
    (hconv : ∀ Q : Set M, IsCompact Q → ∀ r : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc c b,
        metricDerivNormSupOn Q r ((S n).base.metric t) (S₀.base.metric t) R < ε)
    (p : M) (i j : Fin (Module.finrank ℝ E))
    {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hUK : U ⊆ K)
    (hKt : K ⊆ (extChartAt I p).target) (q : ℕ) :
    TendstoUniformlyOn
      (fun n => iteratedFDerivWithin ℝ q
        (fun z : ℝ × E => chartGramOnE ((S n).base.metric z.1) p i j z.2) (Icc c b ×ˢ U))
      (iteratedFDerivWithin ℝ q
        (fun z : ℝ × E => chartGramOnE (S₀.base.metric z.1) p i j z.2) (Icc c b ×ˢ U))
      atTop (Icc c b ×ˢ U) := by
  have hs (T : SolutionOn (I := I) (M := M) D) (hT : IsSolutionOn T) :
      ContDiffOn ℝ ∞ (fun z : ℝ × E => chartGramOnE (T.base.metric z.1) p i j z.2)
        (Icc c b ×ˢ U) :=
    (chartGramOnE_joint_contDiffOn T.base.metric (Icc c b)
      (solution_metricCLMSection_contMDiffOn_closed T hT hac hcb (by rw [hcarrier]) hreg)
      p i j).mono (prod_mono_right (hUK.trans hKt))
  exact RicciFlow.Analysis.Calculus.Compactness.tendstoUniformlyOn_full_jets_of_mixed_jets
    (uniqueDiffOn_Icc hcb) (by rw [closure_interior_Icc hcb.ne]) hU
    (fun n t y => chartGramOnE ((S n).base.metric t) p i j y)
    (fun t y => chartGramOnE (S₀.base.metric t) p i j y)
    (Eventually.of_forall (fun n => hs (S n) (hS n))) (hs S₀ hS₀)
    (fun k r => (tendstoUniformlyOn_mixed_chartGram_jets_closed_window
      S hS S₀ hS₀ hac hcb hcarrier hreg R hconv p i j hK hKt k r).mono
        (prod_mono_right hUK)) q

/-- The actual spacetime Gram coefficients converge in the pinned compact
smooth-convergence predicate on the full interior time window and chart target. -/
theorem mapCInfConvergenceOnCompacts_spacetime_chartGram
    {D : RealTimeInterval} (S : ℕ → SolutionOn (I := I) (M := M) D)
    (hS : ∀ n, IsSolutionOn (S n))
    (S₀ : SolutionOn (I := I) (M := M) D) (hS₀ : IsSolutionOn S₀)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hcarrier : D.carrier = Icc a b) (hreg : Ioo a b ⊆ D.regular)
    (R : SmoothRiemannianMetric I M)
    (hconv : ∀ Q : Set M, IsCompact Q → ∀ r : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc c b,
        metricDerivNormSupOn Q r ((S n).base.metric t) (S₀.base.metric t) R < ε)
    (p : M) (i j : Fin (Module.finrank ℝ E)) :
    MapCInfConvergenceOnCompacts (Ioo c b ×ˢ (extChartAt I p).target)
      (fun n z => chartGramOnE ((S n).base.metric z.1) p i j z.2)
      (fun z => chartGramOnE (S₀.base.metric z.1) p i j z.2) := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  intro Q hQ hQt m ε hε
  have hK : IsCompact (Prod.snd '' Q) := hQ.image continuous_snd
  have hKt : Prod.snd '' Q ⊆ (extChartAt I p).target := by
    rintro y ⟨z, hz, rfl⟩
    exact (hQt hz).2
  obtain ⟨L, hL, hKL, hLt⟩ := exists_compact_between hK (isOpen_extChartAt_target p) hKt
  have hs (T : SolutionOn (I := I) (M := M) D) (hT : IsSolutionOn T) :
      ContDiffOn ℝ ∞ (fun z : ℝ × E => chartGramOnE (T.base.metric z.1) p i j z.2)
        (Icc c b ×ˢ interior L) :=
    (chartGramOnE_joint_contDiffOn T.base.metric (Icc c b)
      (solution_metricCLMSection_contMDiffOn_closed T hT hac hcb (by rw [hcarrier]) hreg)
      p i j).mono (prod_mono_right (interior_subset.trans hLt))
  have hh :=
    RicciFlow.Analysis.Calculus.Compactness.mapCInfConvergenceOnCompacts_interior_of_within_jets
      (Icc c b ×ˢ interior L)
      (fun n z => chartGramOnE ((S n).base.metric z.1) p i j z.2)
      (fun z => chartGramOnE (S₀.base.metric z.1) p i j z.2)
      (Eventually.of_forall (fun n => hs (S n) (hS n))) (hs S₀ hS₀)
      (fun q => tendstoUniformlyOn_full_chartGram_jets_closed_window
        S hS S₀ hS₀ hac hcb hcarrier hreg R hconv p i j isOpen_interior hL
        interior_subset hLt q)
  apply hh Q hQ _ m ε hε
  intro z hz
  rw [interior_prod_eq, interior_Icc, interior_interior]
  exact ⟨(hQt hz).1, hKL ⟨z, hz, rfl⟩⟩

end RicciFlow.Geometry.Flow.Compactness
