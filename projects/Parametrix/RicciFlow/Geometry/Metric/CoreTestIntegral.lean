/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.Manifold.CoreTestTransport
import RicciFlow.Geometry.Metric.CoreAnalyticTransport
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Canonical core transport of actual compact-test integrals -/

noncomputable section
open Set Function Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Metric
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩
private local instance (V : TopologicalSpace.Opens N) : MeasurableSpace V := borel V
private local instance (V : TopologicalSpace.Opens N) : BorelSpace V := ⟨rfl⟩

/-- The actual integral against a canonically transported compact test equals its
original core integral under the same diffeomorphism and canonical Riemannian
volumes. This is an exact transport law, with no kernel normalization assumption. -/
theorem integral_core_test_transport
    (g : SmoothRiemannianMetric I M) (G : SmoothRiemannianMetric J N)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞)
    (hmetric : Diffeomorph.pullbackMetricCross (G.restrictOpen V) Φ = g.restrictOpen U)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ U) (k : N → ℝ) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let q := (Subtype.val : V → N).extend (fun y : V => f (Φ.symm y).val) 0
    (∫ y, k y * q y ∂riemannianVolumeMeasure J N G) =
      ∫ x : U, k (Φ x).val * f x.val ∂riemannianVolumeMeasure I U (g.restrictOpen U) := by
  classical
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen J V.isOpen)
  dsimp only
  let q := (Subtype.val : V → N).extend (fun y : V => f (Φ.symm y).val) 0
  have hq := RicciFlow.Topology.Manifold.smooth_compact_core_test_transport U V Φ hf hc hs
  obtain ⟨hmap, _, hmapV⟩ := volume_core_eq_of_pullback_metric g G U V Φ hmetric
  have hopen : _root_.Topology.IsOpenEmbedding (Subtype.val : V → N) :=
    V.isOpen.isOpenEmbedding_subtypeVal
  have hemb : MeasurableEmbedding (Subtype.val : V → N) := hopen.measurableEmbedding
  have hΦ : MeasurableEmbedding (Φ.symm : V → U) :=
    Φ.symm.toHomeomorph.measurableEmbedding
  calc
    _ = ∫ y in (V : Set N), k y * q y ∂riemannianVolumeMeasure J N G := by
      apply (setIntegral_eq_integral_of_forall_compl_eq_zero _).symm
      intro y hy
      rw [hq.2.2.2.2 y hy, mul_zero]
    _ = ∫ y : V, k y.val * q y.val ∂riemannianVolumeMeasure J V (G.restrictOpen V) := by
      rw [← hmapV, hemb.integral_map]
    _ = ∫ y : V, k (Φ (Φ.symm y)).val * f (Φ.symm y).val
        ∂riemannianVolumeMeasure J V (G.restrictOpen V) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        simp only [Φ.apply_symm_apply, q, Subtype.val_injective.extend_apply]
    _ = _ := by
      rw [hmap, hΦ.integral_map]
end RicciFlow.Geometry.Metric
