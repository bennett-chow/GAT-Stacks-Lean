/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CoreOperatorJetBound
import RicciFlow.Analysis.Heat.Evolving.CoreReverseJointChart
import RicciFlow.Analysis.Calculus.Compactness.CylinderParameterJetBounds

/-! # Uniform full joint jets of core kernels -/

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

/-- Every full joint spacetime derivative of the actual core kernel is bounded
uniformly over the closed target geometry. Both time intervals remain closed and
the constants precede the target manifold, kernel, and core isometry. -/
theorem exists_uniform_core_full_joint_jet_bound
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
      (toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target) (Njet : ℕ) :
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
        ∀ z ∈ (Icc l₁ h ×ˢ closedBall x₁ s) ×ˢ (Icc c₁ d ×ˢ closedBall x₀ r),
          ‖iteratedFDerivWithin ℝ Njet
            (fun w : (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ×
                (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) =>
              K (Φ ((extChartAt I p).symm ((toEuclidean (E := E)).symm w.1.2))).val w.1.1
                (Φ ((extChartAt I q).symm ((toEuclidean (E := E)).symm w.2.2))).val (-w.2.1))
            ((Icc l₁ h ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target)) ×ˢ
              (Icc c₁ d ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I q).target))) z‖ ≤ B := by
  classical
  choose B hB using fun n k m => exists_uniform_core_two_variable_operator_jet_bound
    g hn hab hg had hcb hr hR1 hcc hcd hrR hcl hll hlh hhb hsS U p q x₀ hball x₁ hlater n k m
  have hp := (isOpen_extChartAt_target (I := I) p).preimage (toEuclidean (E := E)).symm.continuous
  have hq := (isOpen_extChartAt_target (I := I) q).preimage (toEuclidean (E := E)).symm.continuous
  have hacc : Icc l₁ h ⊆ closure (interior (Icc l₁ h)) := by
    rw [closure_interior_Icc hlh.ne]
  have haccq : Icc c₁ d ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I q).target) ⊆
      closure (interior
        (Icc c₁ d ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I q).target))) := by
    rw [interior_prod_eq, hq.interior_eq, closure_prod_eq, interior_Icc, closure_Ioo hcd.ne]
    exact Set.prod_mono Subset.rfl subset_closure
  obtain ⟨C, hC⟩ :=
    RicciFlow.Analysis.Calculus.Compactness.exists_full_jet_bound_of_cylinder_parameter_envelope
      (F := ℝ) (uniqueDiffOn_Icc hlh) hacc hp
      ((uniqueDiffOn_Icc hcd).prod hq.uniqueDiffOn) haccq
      (Set.prod_mono (Subset.refl _) (fun x hx => hlater (closedBall_subset_closedBall hsS.le hx)))
      (Set.prod_mono (Subset.refl _) (fun x hx => hball (closedBall_subset_closedBall hrR.le hx)))
      B Njet
  refine ⟨C, ?_⟩
  intro F _ _ _ H' _ J _ N _ _ _ _ _ G K hG hK V Φ hmetric
  let f (w : (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ×
      (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) :=
    K (Φ ((extChartAt I p).symm ((toEuclidean (E := E)).symm w.1.2))).val w.1.1
      (Φ ((extChartAt I q).symm ((toEuclidean (E := E)).symm w.2.2))).val (-w.2.1)
  apply hC f
  · have hj := core_kernel_reverse_joint_chart_contDiffOn hK.smooth had
      (show -c₁ < l₁ by linarith) hhb U V Φ p q
    exact hj.comp
      ((contDiff_fst.comp contDiff_fst).prodMk
        ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)).contDiffOn
      (fun w hw => ⟨hw.1.1, hw.1.2, hw.2⟩)
  · intro n k m z hz w hw
    exact hB n k m F H' J N G K hG hK V Φ hmetric z hz w.1 hw.1 w.2 hw.2

end RicciFlow.Analysis.Heat.Evolving
