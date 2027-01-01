/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Compactness.MetricGramConvergence
import RicciFlow.Geometry.Metric.JointJetConvergence

/-! # Actual Ricci flow coordinate convergence in spacetime -/
set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Flow.Compactness
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private theorem gram_smooth_interior {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hcarrier : D.carrier = Icc a b) (hreg : Ioo a b ⊆ D.regular)
    (p : M) (i j : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E => chartGramOnE (S.base.metric z.1) p i j z.2)
      (Ioo c b ×ˢ (extChartAt I p).target) :=
  (chartGramOnE_joint_contDiffOn S.base.metric (Icc c b)
    (solution_metricCLMSection_contMDiffOn_closed S hS hac hcb (by rw [hcarrier]) hreg)
    p i j).mono (prod_mono_left Ioo_subset_Icc_self)

/-- Intrinsic Ricci flow metric convergence gives joint smooth convergence of actual
chartInvGram coordinates, without an independent time-derivative convergence assumption. -/
theorem mapCInfConvergenceOnCompacts_spacetime_chartInvGram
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
      (fun n z => chartInvGramOnE ((S n).base.metric z.1) p i j z.2)
      (fun z => chartInvGramOnE (S₀.base.metric z.1) p i j z.2) := by
  exact RicciFlow.Geometry.Metric.mapCInfConvergence_joint_chartInvGram
    (fun n => (S n).base.metric) S₀.base.metric p
    ((isOpen_Ioo).prod (isOpen_extChartAt_target p)) (fun _ hz => hz.2)
    (fun n => gram_smooth_interior (S n) (hS n) hac hcb hcarrier hreg p)
    (gram_smooth_interior S₀ hS₀ hac hcb hcarrier hreg p)
    (mapCInfConvergenceOnCompacts_spacetime_chartGram S hS S₀ hS₀
      hac hcb hcarrier hreg R hconv p) i j

/-- Intrinsic Ricci flow metric convergence gives joint smooth convergence of actual
chartChristoffel coordinates, without an independent time-derivative convergence assumption. -/
theorem mapCInfConvergenceOnCompacts_spacetime_chartChristoffel
    {D : RealTimeInterval} (S : ℕ → SolutionOn (I := I) (M := M) D)
    (hS : ∀ n, IsSolutionOn (S n))
    (S₀ : SolutionOn (I := I) (M := M) D) (hS₀ : IsSolutionOn S₀)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hcarrier : D.carrier = Icc a b) (hreg : Ioo a b ⊆ D.regular)
    (R : SmoothRiemannianMetric I M)
    (hconv : ∀ Q : Set M, IsCompact Q → ∀ r : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc c b,
        metricDerivNormSupOn Q r ((S n).base.metric t) (S₀.base.metric t) R < ε)
    (p : M) (i j k : Fin (Module.finrank ℝ E)) :
    MapCInfConvergenceOnCompacts (Ioo c b ×ˢ (extChartAt I p).target)
      (fun n z => chartChristoffel ((S n).base.metric z.1) p i j k z.2)
      (fun z => chartChristoffel (S₀.base.metric z.1) p i j k z.2) := by
  exact RicciFlow.Geometry.Metric.mapCInfConvergence_joint_chartChristoffel
    (fun n => (S n).base.metric) S₀.base.metric p
    ((isOpen_Ioo).prod (isOpen_extChartAt_target p)) (fun _ hz => hz.2)
    (fun n => gram_smooth_interior (S n) (hS n) hac hcb hcarrier hreg p)
    (gram_smooth_interior S₀ hS₀ hac hcb hcarrier hreg p)
    (mapCInfConvergenceOnCompacts_spacetime_chartGram S hS S₀ hS₀
      hac hcb hcarrier hreg R hconv p) i j k

/-- Intrinsic Ricci flow metric convergence gives joint smooth convergence of actual
chartRicci coordinates, without an independent time-derivative convergence assumption. -/
theorem mapCInfConvergenceOnCompacts_spacetime_chartRicci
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
      (fun n z => chartRicciTensor ((S n).base.metric z.1) p i j z.2)
      (fun z => chartRicciTensor (S₀.base.metric z.1) p i j z.2) := by
  exact RicciFlow.Geometry.Metric.mapCInfConvergence_joint_chartRicci
    (fun n => (S n).base.metric) S₀.base.metric p
    ((isOpen_Ioo).prod (isOpen_extChartAt_target p)) (fun _ hz => hz.2)
    (fun n => gram_smooth_interior (S n) (hS n) hac hcb hcarrier hreg p)
    (gram_smooth_interior S₀ hS₀ hac hcb hcarrier hreg p)
    (mapCInfConvergenceOnCompacts_spacetime_chartGram S hS S₀ hS₀
      hac hcb hcarrier hreg R hconv p) i j

/-- Intrinsic Ricci flow metric convergence gives joint smooth convergence of actual
metricScalar coordinates, without an independent time-derivative convergence assumption. -/
theorem mapCInfConvergenceOnCompacts_spacetime_metricScalar
    {D : RealTimeInterval} (S : ℕ → SolutionOn (I := I) (M := M) D)
    (hS : ∀ n, IsSolutionOn (S n))
    (S₀ : SolutionOn (I := I) (M := M) D) (hS₀ : IsSolutionOn S₀)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hcarrier : D.carrier = Icc a b) (hreg : Ioo a b ⊆ D.regular)
    (R : SmoothRiemannianMetric I M)
    (hconv : ∀ Q : Set M, IsCompact Q → ∀ r : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc c b,
        metricDerivNormSupOn Q r ((S n).base.metric t) (S₀.base.metric t) R < ε)
    (p : M) :
    MapCInfConvergenceOnCompacts (Ioo c b ×ˢ (extChartAt I p).target)
      (fun n z => metricScalarAt ((S n).base.metric z.1) ((extChartAt I p).symm z.2))
      (fun z => metricScalarAt (S₀.base.metric z.1) ((extChartAt I p).symm z.2)) := by
  exact RicciFlow.Geometry.Metric.mapCInfConvergence_joint_metricScalar
    (fun n => (S n).base.metric) S₀.base.metric p
    ((isOpen_Ioo).prod (isOpen_extChartAt_target p)) (fun _ hz => hz.2)
    (fun n => gram_smooth_interior (S n) (hS n) hac hcb hcarrier hreg p)
    (gram_smooth_interior S₀ hS₀ hac hcb hcarrier hreg p)
    (mapCInfConvergenceOnCompacts_spacetime_chartGram S hS S₀ hS₀
      hac hcb hcarrier hreg R hconv p)

end RicciFlow.Geometry.Flow.Compactness
