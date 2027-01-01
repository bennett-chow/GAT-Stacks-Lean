/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.CanonicalEntropyScale
import RicciFlow.Bamler.Entropy.NashPullback
import RicciFlow.Analysis.Heat.Evolving.KernelPullback
import RicciFlow.Pseudolocality.CurvatureVolume.Pullback
import DifferentialGeometry.Topology.StandardModel
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Pullback

/-!
# A dimensional continuous entropy scale on arbitrary given models

The scale is chosen on the canonical Euclidean model before the caller's
finite-dimensional normed model, chart target, manifold or actual flow.
A genuine standard-model copy transports the supplied kernel, actual metric,
terminal ball and original-reference Nash entropies. The source time set is
unchanged; only its admitted physical closed window is used for the Ricci
equation. No inner-product structure is imposed on the caller's model.

This is the model-independent version of the normalized-scale conclusion
of Bamler I Theorem 10.4, arXiv:2008.07093v3, under the compact connected
analytic convention. It includes dimension zero through the canonical
all-dimensional theorem and its actual zero-entropy producer.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section

open Set Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology

namespace RicciFlow.Bamler.Regularity

universe u v w

/-- One jointly continuous dimensional scale is chosen before every given
finite normed model, chart target and original compact connected flow.
Both Nash entropies use the identical supplied original kernel. -/
theorem exists_continuous_entropy_small_scale_of_dimension (n : ℕ) :
    ∃ δ : C((Ioi (0 : ℝ)) × ℝ, ℝ),
      (∀ p, δ p ∈ Ioo 0 1) ∧
      ∀ (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] (H : Type w) [TopologicalSpace H]
        (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [T2Space M] [CompactSpace M] [ConnectedSpace M],
        Module.finrank ℝ E = n →
        ∀ (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ),
          RicciFlow.Geometry.Flow.IsRicciFlowOn g J →
          ∀ K : KernelFunction M, IsEvolvingHeatKernelOn g J K →
          ∀ (ε : Ioi (0 : ℝ)) (Y : ℝ) (x : M) (t r : ℝ),
            0 < r → Icc (t - r ^ 2) t ⊆ J →
            (∀ q ∈ Icc (t - r ^ 2) t,
              ∀ y ∈ riemannianBallOf (g t) x r,
                curvDerivNorm 0 (g q) y ≤ (r ^ 2)⁻¹) →
            -Y ≤ pointedNashEntropy g K (t - r ^ 2) t x →
            -(ε : ℝ) ≤ pointedNashEntropy g K (t - δ (ε, Y) * r ^ 2) t x := by
  obtain ⟨δ, hδ, hestimate⟩ := exists_canonical_continuous_entropy_small_scale.{u} n
  refine ⟨δ, hδ, ?_⟩
  intro E _ _ _ H _ I _ M _ _ _ _ _ _ hn g J hflow K hK ε Y x t r hr hwindow hRm hN
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.ofFinrankEq
      (by simpa only [finrank_euclideanSpace_fin] using hn)
  let c := Geometry.Topology.standardModelCopy (I := I) (M := M) e
  let : CompactSpace c.Q := c.equiv.toHomeomorph.compactSpace
  let : ConnectedSpace c.Q :=
    c.equiv.toHomeomorph.surjective.connectedSpace c.equiv.toHomeomorph.continuous
  let ĝ : ℝ → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) c.Q :=
    fun q => Diffeomorph.pullbackMetricCross (g q) c.equiv.symm
  let K' : KernelFunction c.Q := fun y q z s => K (c.equiv.symm y) q (c.equiv.symm z) s
  have hgap : t - r ^ 2 < t := by nlinarith [sq_pos_of_pos hr]
  have hflow' : RicciFlow.Geometry.Flow.IsRicciFlowOn ĝ (Icc (t - r ^ 2) t) :=
    RicciFlow.Pseudolocality.isRicciFlowOn_pullbackCross hgap
      (hflow.mono hwindow) c.equiv.symm
  have hK' : IsEvolvingHeatKernelOn ĝ (Icc (t - r ^ 2) t) K' :=
    (hK.pullbackCross hflow.metric_local_extension c.equiv.symm).mono hwindow
  have hRm' : ∀ q ∈ Icc (t - r ^ 2) t,
      ∀ y ∈ riemannianBallOf (ĝ t) (c.equiv x) r,
        curvDerivNorm 0 (ĝ q) y ≤ (r ^ 2)⁻¹ := by
    intro q hq y hy
    have hy' : c.equiv.symm y ∈ riemannianBallOf (g t) x r := by
      simpa only [ĝ, riemannianBallOf, mem_ofPred_eq,
        riemannianEDistOf_pullbackMetricCross, c.equiv.symm_apply_apply] using hy
    simpa only [ĝ, curvDerivNorm_pullbackMetricCross] using hRm q hq (c.equiv.symm y) hy'
  have hN' : -Y ≤ pointedNashEntropy ĝ K' (t - r ^ 2) t (c.equiv x) := by
    simpa only [ĝ, K', pointedNashEntropy_pullbackCross, c.equiv.symm_apply_apply] using hN
  have h := hestimate c.Q ĝ (Icc (t - r ^ 2) t) hflow' K' hK' ε Y (c.equiv x)
    t r hr (Subset.rfl) hRm' hN'
  simpa only [ĝ, K', pointedNashEntropy_pullbackCross, c.equiv.symm_apply_apply] using h

end RicciFlow.Bamler.Regularity
