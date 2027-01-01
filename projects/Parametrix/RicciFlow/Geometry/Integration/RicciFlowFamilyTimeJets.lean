/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Integration.MetricFamilyTimeJets
import RicciFlow.Geometry.Integration.RicciFlow

/-!
# Finite time jets of compact Ricci-flow integrals in topological families

The actual solution supplies time smoothness of the original metric entries.
Their joint time jets and the original integrand's jets through order `N`
then supply literal Riemannian integral jets through that same order, by the
general metric integral theorem. No extra metric derivative is required.
The common open time domain remains an input, and the parameter is arbitrary
topological. No parameter derivatives or geometric coverage are asserted.
-/

noncomputable section
open Set Filter Topology Bundle MeasureTheory
open DifferentialGeometry DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open scoped ContDiff Manifold

namespace DifferentialGeometry.PDE.RicciFlow

variable {P E H M : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

private local instance instMeasurableSpaceFamily : MeasurableSpace M := borel M
private local instance instBorelSpaceFamily : BorelSpace M := ⟨rfl⟩

/-- Actual compact Ricci-flow integrals have jointly continuous time jets
through order `N` from original metric and integrand jets only through order `N`.
Metric time regularity is derived from the actual solution, and density jets
are derived internally without using a time derivative of scalar curvature. -/
theorem continuousOn_iteratedDeriv_riemannianIntegral_of_chartGramTimeJets_of_le
    (N : ℕ∞)
    {D : P → RealTimeInterval} (S : ∀ p, SolutionOn (I := I) (M := M) (D p))
    (hS : ∀ p, IsSolutionOn (S p)) {U : Set ℝ} (hU : IsOpen U)
    (hUD : ∀ p, U ⊆ (D p).regular)
    (hgj : ∀ α, ∀ i j : Fin (Module.finrank ℝ E), ∀ n : ℕ, (n : ℕ∞) ≤ N →
      ContinuousOn (fun z : (P × ℝ) × M =>
        iteratedDeriv n (fun t => chartGramMatrix ((S z.1.1).base.metric t) α z.2 i j)
          z.1.2) ((univ ×ˢ U) ×ˢ (trivializationAt E (TangentSpace I) α).baseSet))
    {f : P → ℝ → M → V}
    (hf : ∀ p x, ContDiffOn ℝ N (fun t => f p t x) U)
    (hfj : ∀ n : ℕ, (n : ℕ∞) ≤ N → ContinuousOn (fun z : (P × ℝ) × M =>
      iteratedDeriv n (fun t => f z.1.1 t z.2) z.1.2) ((univ ×ˢ U) ×ˢ univ))
    (n : ℕ) (hn : (n : ℕ∞) ≤ N) :
    ContinuousOn (fun z : P × ℝ => iteratedDeriv n
      (fun t => ∫ x, f z.1 t x ∂riemannianVolumeMeasure I M ((S z.1).base.metric t)) z.2)
      (univ ×ˢ U) := by
  have hgs (p : P) (α x : M)
      (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
      (i j : Fin (Module.finrank ℝ E)) :
      ContDiffOn ℝ N (fun t => chartGramMatrix ((S p).base.metric t) α x i j) U :=
    ((((hS p).smoothMetric.chartGramMatrix_contDiffOn (G := (S p).family)
      (hUD p) α i j).comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
        (fun _ ht => ⟨ht, hx⟩)).contDiffOn).of_le (by simp)
  exact Integral.Measure.continuousOn_iteratedDeriv_riemannianIntegral_of_chartGramTimeJets_of_le
    N hU hgs hgj hf hfj n hn

/-- Actual compact Ricci-flow integrals have jointly continuous time jets when
the original metric's chart Gram time jets and original integrand's time jets do.
This is the all-orders specialization of the shared finite-order theorem;
the arbitrary parameter and common open domain have the same interfaces. -/
theorem continuousOn_iteratedDeriv_riemannianIntegral_of_chartGramTimeJets
    {D : P → RealTimeInterval} (S : ∀ p, SolutionOn (I := I) (M := M) (D p))
    (hS : ∀ p, IsSolutionOn (S p)) {U : Set ℝ} (hU : IsOpen U)
    (hUD : ∀ p, U ⊆ (D p).regular)
    (hgj : ∀ α, ∀ i j : Fin (Module.finrank ℝ E), ∀ n,
      ContinuousOn (fun z : (P × ℝ) × M =>
        iteratedDeriv n (fun t => chartGramMatrix ((S z.1.1).base.metric t) α z.2 i j)
          z.1.2) ((univ ×ˢ U) ×ˢ (trivializationAt E (TangentSpace I) α).baseSet))
    {f : P → ℝ → M → V}
    (hf : ∀ p x, ContDiffOn ℝ ∞ (fun t => f p t x) U)
    (hfj : ∀ n, ContinuousOn (fun z : (P × ℝ) × M =>
      iteratedDeriv n (fun t => f z.1.1 t z.2) z.1.2) ((univ ×ˢ U) ×ˢ univ)) (n : ℕ) :
    ContinuousOn (fun z : P × ℝ => iteratedDeriv n
      (fun t => ∫ x, f z.1 t x ∂riemannianVolumeMeasure I M ((S z.1).base.metric t)) z.2)
      (univ ×ˢ U) := by
  exact continuousOn_iteratedDeriv_riemannianIntegral_of_chartGramTimeJets_of_le
    ⊤ S hS hU hUD (fun α i j k _ => hgj α i j k) hf
    (fun k _ => hfj k) n le_top

end DifferentialGeometry.PDE.RicciFlow
