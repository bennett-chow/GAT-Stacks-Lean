/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.CollarMomentConvergence
import RicciFlow.Bamler.Entropy.RecentProduction

/-! # Uniform recent entropy production on a convergent collar

The completed geometric collar theorem supplies one moment bound for all
indices, target points and times, including the terminal slice. The entropy
source and its budget are the canonical quantities of each actual Ricci flow.
This conclusion does not bound the early homogeneous entropy term.
-/

set_option autoImplicit false
noncomputable section
open Set Filter TopologicalSpace Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped ContDiff Topology

namespace RicciFlow.Bamler.Regularity
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle
  PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.t2 PointedFlowData.sigmaCompact PointedFlowData.t2TangentBundle
variable {X : PointedFlowSeq.{u, uE, uH} I}
  {P : PointedRiemannianManifold.{u, uE, uH} I} {subseq : ℕ → ℕ}
  [PreconnectedSpace P.M] [∀ i, CompactSpace (X.term (subseq i)).M]
  [∀ i, PreconnectedSpace (X.term (subseq i)).M]
private local instance (i : ℕ) : MeasurableSpace (X.term (subseq i)).M :=
  borel (X.term (subseq i)).M
private local instance (i : ℕ) : BorelSpace (X.term (subseq i)).M := ⟨rfl⟩
private local instance (i : ℕ) : Nonempty (X.term (subseq i)).M :=
  ⟨(X.term (subseq i)).basepoint⟩
private local instance (i : ℕ) : ConnectedSpace (X.term (subseq i)).M := ⟨inferInstance⟩

/-- Vanishing terminal basepoint entropy forces recent production to vanish
uniformly on the entire compact collar cylinder. All geometric constants,
including the finite prefix, are derived from the supplied convergence. -/
theorem tendstoUniformlyOn_recentNashProduction_of_collar_convergence
    (Φ : PointedCGHMaps X P subseq) (R : SmoothRiemannianMetric I P.M)
    (G : ℝ → SmoothRiemannianMetric I P.M)
    (hc : SourceSpacetimeConvergenceData Φ (Φ.fixedReferenceMetricData R G))
    {a₀ b₀ σ θ b : ℝ} (ha : a₀ ≤ 0) (hσ : 0 < σ) (hσθ : σ < θ)
    (hgap : θ < b) (hb : b ≤ b₀)
    (hslab : Icc a₀ b₀ ⊆ X.D.carrier) (hreg : Ioo a₀ b₀ ⊆ X.D.regular)
    (hg : ∀ i, MetricFamilyLocallySmoothOn (X.term (subseq i)).S.family.metric a₀ b₀)
    (hG : tensor0SFamilyContinuousOnSet (I := I) (M := P.M) 2 (Icc θ b)
      (fun t x => metricTensorField (G t) x))
    (kernel : ∀ i, KernelFunction (X.term (subseq i)).M)
    (hkernel : ∀ i, IsEvolvingHeatKernel (X.term (subseq i)).S.family.metric a₀ b₀ (kernel i))
    {K : Set P.M} (hK : IsCompact K)
    (hentropy : Tendsto (fun i => -pointedNashEntropy (X.term (subseq i)).S.family.metric
      (kernel i) 0 b (X.term (subseq i)).basepoint) atTop (𝓝 0)) :
    TendstoUniformlyOn
      (fun i (p : ℝ × P.M) => recentNashProduction (X.term (subseq i)).S.family.metric
        (kernel i) 0 σ p.1 (Φ.map i p.2))
      (fun _ => 0) atTop (Icc θ b ×ˢ K) := by
  obtain ⟨M₀, _, hm⟩ := exists_uniform_kernel_secondMoment_bound_of_collar_convergence
    Φ R G hc hgap (ha.trans (hσ.le.trans hσθ.le)) hb hslab hreg hg hG kernel hkernel hK
  apply RicciFlow.Analysis.tendstoUniformlyOn_zero_of_recent_production_bound
    (C := (Module.finrank ℝ E : ℝ) / (2 * σ)) (L := b - σ)
    (M := M₀) (δ := θ - σ) (by positivity) (sub_pos.mpr hσθ) hentropy
  intro η hη i p hp
  exact recentNashProduction_bound (X.term (subseq i)).S (X.term (subseq i)).isSolution
    (hkernel i) (hg i) ha hσ hη.1 (by linarith [hη.2, hp.1.1]) hp.1.2 hb
    (fun r hr => hreg ⟨hr.1, hr.2.trans_le hb⟩)
    (fun r hr => hslab ⟨hr.1, hr.2.trans hb⟩)
    (X.term (subseq i)).basepoint (Φ.map i p.2) (hm i p.1 hp.1 p.2 hp.2)

end RicciFlow.Bamler.Regularity
