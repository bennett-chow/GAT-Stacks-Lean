/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ExhaustingGeometricKernels
import RicciFlow.Geometry.Flow.RicciFlow.Interval
import RicciFlow.Geometry.Curvature.Bounds.RicciNorm
import RicciFlow.Analysis.Heat.Evolving.KernelPseudolocality
import RicciFlow.Geometry.Metric.Family.ExhaustingConnectedClosed

/-! # One retained sequence of actual closed kernels on exhausting cores -/
noncomputable section
open Set Manifold Bundle DifferentialGeometry
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry.Flow
open RicciFlow.Geometry.Metric.Family
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Heat.Evolving
universe uM
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]

attribute [local instance] ClosedKernelCore.topology ClosedKernelCore.charted
  ClosedKernelCore.smooth ClosedKernelCore.t2 ClosedKernelCore.compact ClosedKernelCore.connected

/-- The original full curvature bound and Ricci equation construct the actual
closed cores and their genuine kernels. Neither cap Ricci flow nor a supplied
kernel is an input. The same exhaustion covers every original compact set and retains its product
embeddings, unchanged sheets, and uniform temporal comparison. -/
theorem exists_geometric_closed_kernel_cores_of_bounded_ricci_flow
    (p : M) {a b B : ℝ} (hab : a < b) (hn : 0 < Module.finrank ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (hflow : IsRicciFlowOn g (Icc a b))
    (hB : 0 ≤ B)
    (hRm : ∀ t ∈ Icc a b, ∀ x : M,
      Real.sqrt (DifferentialGeometry.Tensor0SBundle.normSq0S (g t) x 4
        (metricRm04At (g t) x)) ≤ B) :
    let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
    let e : (Fin (Module.finrank ℝ E) → ℝ) ≃L[ℝ] F :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (Module.finrank ℝ E) => ℝ)).symm
    let J := (𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ)).transContinuousLinearEquiv e
    ∃ (L : ℕ → Set M)
      (A : ∀ i, ClosedKernelCore.{uM} J g a b (L i)
        ((Module.finrank ℝ E : ℝ) * (2 * ((Module.finrank ℝ E : ℝ) - 1) * B) / 2)),
      Monotone L ∧ (∀ i, IsCompact (L i) ∧ IsConnected (L i) ∧ p ∈ L i) ∧
      (∀ K : Set M, IsCompact K → ∃ n, ∀ i ≥ n, K ⊆ interior (L i)) ∧
      ∀ i, ∃ (j : (A i).N → M × ℝ)
        (hj : IsSmoothEmbedding J (I.prod 𝓘(ℝ, ℝ)) ∞ j) (c : ℝ),
        (∀ x : (A i).source, j ((A i).core x).val = (x.val, c)) ∧
        (∀ t, (A i).metric t = immersionInducedMetric
          ((g t).prod (euclideanMetric (E := ℝ))) hj.isImmersion) ∧
        ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ x : (A i).N, ∀ v : TangentSpace J x,
          Real.exp (-((2 * ((Module.finrank ℝ E : ℝ) - 1) * B) * (b - a))) *
            ((A i).metric t).inner x v v ≤
            ((A i).metric s).inner x v v ∧
          ((A i).metric s).inner x v v ≤
            Real.exp ((2 * ((Module.finrank ℝ E : ℝ) - 1) * B) * (b - a)) *
              ((A i).metric t).inner x v v := by
  let R : SolutionOn (I := I) (M := M) (RealTimeInterval.closed a b hab.le) :=
    { base := { metric := g } }
  have hR : IsSolutionOn R := hflow.isSolutionOn (uniqueDiffOn_Icc hab)
  have hn' : 0 ≤ (Module.finrank ℝ E : ℝ) - 1 := by
    exact sub_nonneg.mpr (by exact_mod_cast hn)
  have hric : ∀ t ∈ Icc a b, ∀ x : M, ∀ v : TangentSpace I x,
      |ricciTensor (g t) x v v| ≤ ((Module.finrank ℝ E : ℝ) - 1) * B *
        (g t).inner x v v := by
    intro t ht x v
    have hv : 0 ≤ (g t).inner x v v := by
      by_cases hv : v = 0
      · rw [hv]
        simp
      · exact ((g t).pos x v hv).le
    exact (RicciFlow.Geometry.Curvature.abs_ricciTensor_le_pred_mul_rmNorm (g t) x v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hRm t ht x) hn') hv)
  have hd : ∀ t ∈ Icc a b, ∀ x : M, ∀ v : TangentSpace I x,
      ∃ d : ℝ, HasDerivWithinAt (fun u => (g u).inner x v v) d (Icc a b) t ∧
        |d| ≤ (2 * ((Module.finrank ℝ E : ℝ) - 1) * B) * (g t).inner x v v := by
    intro t ht x v
    refine ⟨_, hflow.equation t ht x v v, ?_⟩
    rw [abs_mul, abs_neg, abs_two]
    nlinarith only [hric t ht x v]
  exact exists_exhausting_closed_kernel_cores_with_geometry p hab hn g hR.smoothMetric
    hflow.metric_local_extension (mul_nonneg (mul_nonneg (by norm_num) hn') hB) hd

end RicciFlow.Analysis.Heat.Evolving
