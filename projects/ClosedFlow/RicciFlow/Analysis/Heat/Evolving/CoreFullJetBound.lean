/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CoreMixedJetBound
import RicciFlow.Analysis.Calculus.Compactness.MixedToFullJetBounds

/-! # Full earlier spacetime within-jets uniformly over supplied closed kernels -/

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

/-- Every finite full earlier spacetime within-jet in reversed time has one
bound chosen before the target manifold, metric, supplied kernel, core map and
later pole. The full derivative is within the original closed earlier cylinder;
the original earliest-time face is included. -/
theorem exists_uniform_earlier_core_chart_full_jet_bound
    (g : ℝ → SmoothRiemannianMetric I M) {a b c c₁ d R r : ℝ}
    (hn : 0 < Module.finrank ℝ E) (hab : a < b)
    (hg : LocallySmoothOn g (Icc a b)) (had : a ≤ -d) (hcb : -c < b)
    (hr : 0 < r) (hR1 : R ≤ 1) (hcc : c < c₁) (hcd : c₁ < d) (hrR : r < R)
    (U : TopologicalSpace.Opens M) (p : U)
    (x₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
    (hball : closedBall x₀ R ⊆
      (toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target) (n : ℕ) :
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
        ∀ T : ℝ, -c < T → T ≤ b → ∀ x : N,
          ∀ z ∈ Icc c₁ d ×ˢ closedBall x₀ r,
            ‖iteratedFDerivWithin ℝ n
              (fun y : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
                K x T (Φ ((extChartAt I p).symm ((toEuclidean (E := E)).symm y.2))).val (-y.1))
              (Icc c₁ d ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target)) z‖ ≤ B := by
  classical
  let W := (toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target
  have hW : IsOpen W :=
    (isOpen_extChartAt_target (I := I) p).preimage (toEuclidean (E := E)).symm.continuous
  let M₀ (k m : ℕ) : ℝ≥0 := Classical.choose
    (exists_uniform_earlier_core_chart_mixed_jet_bound.{u, v, w}
      g hn hab hg had hcb hr hR1 hcc hcd hrR U p x₀ hball k m)
  have hM₀ (k m : ℕ) := Classical.choose_spec
    (exists_uniform_earlier_core_chart_mixed_jet_bound.{u, v, w}
      g hn hab hg had hcb hr hR1 hcc hcd hrR U p x₀ hball k m)
  let A₀ := {f : ℝ → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ //
    ContDiffOn ℝ ∞ (Function.uncurry f) (Icc c₁ d ×ˢ W) ∧
    ∀ k m, ∀ z ∈ Icc c₁ d ×ˢ closedBall x₀ r,
      ‖iteratedFDeriv ℝ m (fun y => iteratedDerivWithin k
        (fun t => f t y) (Icc c₁ d) z.1) z.2‖ ≤ M₀ k m}
  have hacc : Icc c₁ d ⊆ closure (interior (Icc c₁ d)) := by
    rw [interior_Icc, closure_Ioo hcd.ne]
  have hobs : Icc c₁ d ×ˢ closedBall x₀ r ⊆ Icc c₁ d ×ˢ W :=
    prod_mono Subset.rfl ((closedBall_subset_closedBall hrR.le).trans hball)
  obtain ⟨B, hB, hb⟩ :=
    RicciFlow.Analysis.Calculus.Compactness.exists_uniform_full_jet_bound_of_mixed
    (uniqueDiffOn_Icc hcd) hacc hW hobs (fun f : A₀ => f.val)
    (fun f => f.property.1)
    (fun k m => ⟨M₀ k m, (M₀ k m).coe_nonneg, fun f => f.property.2 k m⟩) n
  refine ⟨⟨B, hB⟩, ?_⟩
  intro F _ _ _ H' _ J _ N _ _ _ _ _ G K hG hK V Φ hmetric T hcT hT x z hz
  let f := fun t y => K x T
    (Φ ((extChartAt I p).symm ((toEuclidean (E := E)).symm y))).val (-t)
  have hc₁T : -c₁ < T := by linarith
  have hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Icc c₁ d ×ˢ W) :=
    RicciFlow.Geometry.Operator.contDiffOn_parabolicEuclideanChartRepresentation (I := I)
      (fun t y => K x T (Φ y).val (-t)) (Icc c₁ d) p
      (earlier_core_backward_contMDiffOn hK.smooth hT had hc₁T U V Φ x)
  have hfbound : ∀ k m, ∀ z ∈ Icc c₁ d ×ˢ closedBall x₀ r,
      ‖iteratedFDeriv ℝ m (fun y => iteratedDerivWithin k
        (fun t => f t y) (Icc c₁ d) z.1) z.2‖ ≤ M₀ k m := by
    intro k m z hz
    exact hM₀ k m F H' J N G K hG hK V Φ hmetric T hcT hT x z.1 hz.1 z.2 hz.2
  exact hb ⟨f, hf, hfbound⟩ z hz
end RicciFlow.Analysis.Heat.Evolving
