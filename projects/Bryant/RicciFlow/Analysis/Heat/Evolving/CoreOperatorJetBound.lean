/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CoreTwoVariableJetBound
import RicciFlow.Analysis.Heat.Evolving.CoreReverseJointChart
import RicciFlow.Analysis.Calculus.MixedJetEvaluation

/-! # Full operator norms of both-variable core kernel jets -/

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

/-- The later mixed jets of the actual earlier full jet field satisfy one
uniform operator-norm bound on separated compact cylinders. Both original time
faces are retained and no inner-product structure on the product norm is used. -/
theorem exists_uniform_core_two_variable_operator_jet_bound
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
          ∀ t ∈ Icc l₁ h, ∀ x ∈ closedBall x₁ s,
              ‖iteratedFDeriv ℝ m (fun y => iteratedDerivWithin k
                (fun T => iteratedFDerivWithin ℝ n
                  (fun w : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
                    K (Φ ((extChartAt I p).symm ((toEuclidean (E := E)).symm y))).val T
                      (Φ ((extChartAt I q).symm ((toEuclidean (E := E)).symm w.2))).val (-w.1))
                  (Icc c₁ d ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I q).target)) z)
                (Icc l₁ h) t) x‖ ≤ B := by
  obtain ⟨B, hB⟩ := exists_uniform_core_two_variable_jet_bound
    g hn hab hg had hcb hr hR1 hcc hcd hrR hcl hll hlh hhb hsS U p q x₀ hball x₁ hlater n k m
  refine ⟨B, ?_⟩
  intro F _ _ _ H' _ J _ N _ _ _ _ _ G K hG hK V Φ hmetric z hz t ht x hx
  have hp := (isOpen_extChartAt_target (I := I) p).preimage (toEuclidean (E := E)).symm.continuous
  have hzU : z ∈ Icc c₁ d ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I q).target) :=
    ⟨hz.1, hball (closedBall_subset_closedBall hrR.le hz.2)⟩
  have hj := core_reverse_parameter_within_jets_contDiffOn hK.smooth hlh hcd had
    (show -c₁ < l₁ by linarith) hhb U V Φ p q n
  have hf := hj.comp
    (s := Icc l₁ h ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target))
    (f := fun y : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
    (y.1, (y.2, z)))
    (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
    (fun y hy => ⟨hy.1, hy.2, hzU⟩)
  apply RicciFlow.Analysis.Calculus.norm_mixed_jet_le_of_evaluations
    (f := fun T y => iteratedFDerivWithin ℝ n
      (fun w : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        K (Φ ((extChartAt I p).symm ((toEuclidean (E := E)).symm y))).val T
          (Φ ((extChartAt I q).symm ((toEuclidean (E := E)).symm w.2))).val (-w.1))
      (Icc c₁ d ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I q).target)) z)
    (uniqueDiffOn_Icc hlh) hp hf k m ht
    (hlater (closedBall_subset_closedBall hsS.le hx)) B.coe_nonneg
  intro v hv
  exact hB F H' J N G K hG hK V Φ hmetric z hz v hv t ht x hx
end RicciFlow.Analysis.Heat.Evolving
