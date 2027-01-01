/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CoreFullJetBound
import RicciFlow.Analysis.Heat.Evolving.CoreReverseParameterJets
import RicciFlow.Geometry.Operator.ForwardChartJetBound

/-! # Uniform later mixed jets of actual earlier full parameter jets -/

noncomputable section
universe u v w
open Set Metric Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Analysis.Schauder DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff NNReal ENNReal BigOperators
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- The actual full earlier within-jets of the same supplied core kernel have
uniform later mixed-jet bounds on separated compact cylinders. One bound precedes
the target geometry, kernel, core map, earlier point and unit parameter directions.
The original earliest earlier time and final later time remain available. -/
theorem exists_uniform_core_two_variable_jet_bound
    (g : ℝ → SmoothRiemannianMetric I M) {a b c c₁ d l l₁ h R r S s : ℝ}
    (hn : 0 < Module.finrank ℝ E) (hab : a < b)
    (hg : LocallySmoothOn g (Icc a b)) (had : a ≤ -d) (hcb : -c < b)
    (hr : 0 < r) (hR1 : R ≤ 1) (hcc : c < c₁) (hcd : c₁ < d) (hrR : r < R)
    (hcl : -c < l) (hll : l < l₁) (hlh : l₁ < h) (hhb : h ≤ b) (hsS : s < S)
    (U : TopologicalSpace.Opens M) (p q : U)
    (x₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
    (hball : closedBall x₀ R ⊆
      (toEuclidean (E := E)).symm ⁻¹' (extChartAt I q).target)
    (x₁ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
    (hlater : closedBall x₁ S ⊆
      (toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target) (n k m : ℕ) :
    ∃ B : ℝ≥0, ∀ (F : Type v) [NormedAddCommGroup F] [NormedSpace ℝ F]
      [FiniteDimensional ℝ F] (H' : Type w) [TopologicalSpace H']
      (J : ModelWithCorners ℝ F H') [J.Boundaryless]
      (N : Type u) [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
      [T2Space N] [CompactSpace N]
      (G : ℝ → SmoothRiemannianMetric J N) (K : KernelFunction N),
      LocallySmoothOn G (Icc a b) → IsEvolvingHeatKernel G a b K →
      ∀ (V : TopologicalSpace.Opens N) (Φ : Diffeomorph I J U V ∞),
        (∀ s ∈ Icc a b,
          Diffeomorph.pullbackMetricCross ((G s).restrictOpen V) Φ = (g s).restrictOpen U) →
        ∀ z ∈ Icc c₁ d ×ˢ closedBall x₀ r,
          ∀ v : Fin n → ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
            (∀ i, ‖v i‖ ≤ 1) → ∀ t ∈ Icc l₁ h, ∀ x ∈ closedBall x₁ s,
              ‖iteratedFDeriv ℝ m (fun y => iteratedDerivWithin k
                (fun T => iteratedFDerivWithin ℝ n
                  (fun w : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
                    K (Φ ((extChartAt I p).symm ((toEuclidean (E := E)).symm y))).val T
                      (Φ ((extChartAt I q).symm ((toEuclidean (E := E)).symm w.2))).val (-w.1))
                  (Icc c₁ d ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I q).target)) z v)
                (Icc l₁ h) t) x‖ ≤ B := by
  obtain ⟨M₀, hM₀⟩ := exists_uniform_earlier_core_chart_full_jet_bound
    g hn hab hg had hcb hr hR1 hcc hcd hrR U q x₀ hball n
  have htime : Icc l h ⊆ Icc a b := Icc_subset_Icc (by linarith) hhb
  have hlh' : l < h := hll.trans hlh
  obtain ⟨B, hB⟩ := RicciFlow.Geometry.Operator.exists_uniform_forward_chart_mixed_jet_bound
    (fun t => (g t).restrictOpen U) hlh' ((hg.restrictOpen hab U).mono htime)
    hll hlh hsS M₀.coe_nonneg p x₁ hlater k m
  refine ⟨B, ?_⟩
  intro F _ _ _ H' _ J _ N _ _ _ _ _ G K hG hK V Φ hmetric z hz v hv
  have hzU : z ∈ Icc c₁ d ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I q).target) :=
    ⟨hz.1, hball (closedBall_subset_closedBall hrR.le hz.2)⟩
  have hj := earlier_core_reverse_parameter_within_jets_forward_equation
    g G hab hcd had (show -c₁ < l by linarith) hlh' hhb hg hK U V Φ hmetric p q n v
  apply hB
  · exact hj.1.comp (f := fun y : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
      (y.1, (y.2, z)))
      (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
      (fun y hy => ⟨hy.1, hy.2, hzU⟩)
  · intro t ht x hx
    exact hj.2 t ht x (hlater (ball_subset_closedBall hx)) z hzU
  · intro t ht x hx
    have hb := hM₀ F H' J N G K hG hK V Φ hmetric t
      (show -c < t by linarith [ht.1]) (ht.2.trans hhb)
      (Φ ((extChartAt I p).symm ((toEuclidean (E := E)).symm x))).val z hz
    have hvprod : ∏ i, ‖v i‖ ≤ (1 : ℝ) := by
      exact (Finset.prod_le_prod₀ (fun i _ => norm_nonneg (v i)) (fun i _ => hv i)).trans
        (by simp)
    calc
      _ ≤ _ := (ContinuousMultilinearMap.le_opNorm _ v)
      _ ≤ M₀ := by
        calc
          _ ≤ M₀ * (1 : ℝ) := mul_le_mul hb hvprod
            (Finset.prod_nonneg (fun i _ => norm_nonneg (v i))) M₀.coe_nonneg
          _ = _ := mul_one _
end RicciFlow.Analysis.Heat.Evolving
