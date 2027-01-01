/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ExhaustingClosedKernels
import RicciFlow.Analysis.Heat.Evolving.KernelPseudolocality
import RicciFlow.Geometry.Metric.Family.ExhaustingConnectedClosed

/-! # Retain the actual embeddings and temporal geometry with the closed kernels -/
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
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

/-- The same kernel exhaustion retains the actual induced product embedding,
its unchanged sheet, and the uniform temporal comparison. These geometric
witnesses are needed to identify reference balls and volumes in Gaussian bounds. -/
theorem exists_exhausting_closed_kernel_cores_with_geometry
    (p : M) {a b : ℝ} (hab : a < b) (hn : 0 < Module.finrank ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M)
    (hg : MetricFamilySmoothOn (RealTimeInterval.closed a b hab.le) g)
    (hloc : LocallySmoothOn g (Icc a b)) {C : ℝ} (hC : 0 ≤ C)
    (hderiv : ∀ r ∈ Icc a b, ∀ x : M, ∀ v : TangentSpace I x,
      ∃ d : ℝ, HasDerivWithinAt (fun t => (g t).inner x v v) d (Icc a b) r ∧
        |d| ≤ C * (g r).inner x v v) :
    let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
    let e : (Fin (Module.finrank ℝ E) → ℝ) ≃L[ℝ] F :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (Module.finrank ℝ E) => ℝ)).symm
    let J := (𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ)).transContinuousLinearEquiv e
    ∃ (L : ℕ → Set M)
      (A : ∀ i, ClosedKernelCore.{uM} J g a b (L i) ((Module.finrank ℝ E : ℝ) * C / 2)),
      Monotone L ∧ (∀ i, IsCompact (L i) ∧ IsConnected (L i) ∧ p ∈ L i) ∧
      (∀ K : Set M, IsCompact K → ∃ n, ∀ i ≥ n, K ⊆ interior (L i)) ∧
      ∀ i, ∃ (j : (A i).N → M × ℝ)
        (hj : IsSmoothEmbedding J (I.prod 𝓘(ℝ, ℝ)) ∞ j) (c : ℝ),
        (∀ x : (A i).source, j ((A i).core x).val = (x.val, c)) ∧
        (∀ t, (A i).metric t = immersionInducedMetric
          ((g t).prod (euclideanMetric (E := ℝ))) hj.isImmersion) ∧
        ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ x : (A i).N, ∀ v : TangentSpace J x,
          Real.exp (-(C * (b - a))) * ((A i).metric t).inner x v v ≤
            ((A i).metric s).inner x v v ∧
          ((A i).metric s).inner x v v ≤
            Real.exp (C * (b - a)) * ((A i).metric t).inner x v v := by
  classical
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : (Fin (Module.finrank ℝ E) → ℝ) ≃L[ℝ] F :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (Module.finrank ℝ E) => ℝ)).symm
  let J := (𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ)).transContinuousLinearEquiv e
  let : J.Boundaryless := RicciFlow.Geometry.Metric.boundaryless_modelChange e
  let : NeZero (Module.finrank ℝ F) := ⟨by simpa [F] using ne_of_gt hn⟩
  obtain ⟨L, hmono, hcores, hcover, happrox⟩ :=
    exists_exhausting_connected_closed_metric_families p hab g hg hloc hC hderiv
  have hex (i : ℕ) : ∃ A : ClosedKernelCore.{uM} J g a b (L i)
      ((Module.finrank ℝ E : ℝ) * C / 2),
      ∃ (j : A.N → M × ℝ)
        (hj : IsSmoothEmbedding J (I.prod 𝓘(ℝ, ℝ)) ∞ j) (c : ℝ),
        (∀ x : A.source, j (A.core x).val = (x.val, c)) ∧
        (∀ t, A.metric t = immersionInducedMetric
          ((g t).prod (euclideanMetric (E := ℝ))) hj.isImmersion) ∧
        ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ x : A.N, ∀ v : TangentSpace J x,
          Real.exp (-(C * (b - a))) * (A.metric t).inner x v v ≤
            (A.metric s).inner x v v ∧
          (A.metric s).inner x v v ≤
            Real.exp (C * (b - a)) * (A.metric t).inner x v v := by
    obtain ⟨N, tN, cN, mN, hTN, hCN, hconn, j, hj, G,
      hGs, hGloc, hcomp, hvol, hcollar, hinduced, hGderiv,
      U, V, c, hLU, Φ, hgraph, hmetric, hlap, hvolume⟩ := happrox i
    let := tN
    let := cN
    let := mN
    let := hTN
    let := hCN
    let := hconn
    obtain ⟨K, hK, hA, huniq⟩ :=
      Pseudolocality.exists_unique_closed_kernel_for_pseudolocality G a b hab hGloc
    refine ⟨{
      N := N
      metric := G
      locallySmooth := hGloc
      volumeRateBound := hvol
      kernel := K
      isKernel := hK
      analytic := hA
      source := U
      target := V
      contains := hLU
      core := Φ
      pullback := hmetric }, j, hj, c, hgraph, hinduced, hcomp⟩
  choose A hA using hex
  exact ⟨L, A, hmono, hcores, hcover, hA⟩

end RicciFlow.Analysis.Heat.Evolving
