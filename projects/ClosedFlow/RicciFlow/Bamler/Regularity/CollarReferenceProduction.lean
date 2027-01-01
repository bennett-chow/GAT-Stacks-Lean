/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.CollarMomentConvergence
import RicciFlow.Bamler.Entropy.RecentProduction

/-! # Recent production on a collar with its original reference time

The actual geometric collar moment bound controls recent entropy production
for any admitted entropy reference. The same kernel, source volume and maps
are retained, including the terminal slice and finite prefix. This result
does not bound the early homogeneous entropy contribution.
-/
set_option autoImplicit false
noncomputable section
open Set Filter TopologicalSpace Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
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

/-- Original-reference basepoint entropy convergence makes recent production
vanish uniformly on each entire compact collar cylinder. No scalar, moment,
source-budget or local production estimate is a premise. -/
theorem tendstoUniformlyOn_recentNashProduction_of_collar_convergence_from_reference
    (Φ : PointedCGHMaps X P subseq) (R : SmoothRiemannianMetric I P.M)
    (G : ℝ → SmoothRiemannianMetric I P.M)
    (hc : SourceSpacetimeConvergenceData Φ (Φ.fixedReferenceMetricData R G))
    {a₀ b₀ s σ θ b : ℝ} (has : a₀ ≤ s) (hsσ : s < σ) (hσθ : σ < θ)
    (hgap : θ < b) (hb : b ≤ b₀)
    (hslab : Icc a₀ b₀ ⊆ X.D.carrier) (hreg : Ioo a₀ b₀ ⊆ X.D.regular)
    (hg : ∀ i, MetricFamilyLocallySmoothOn (X.term (subseq i)).S.family.metric a₀ b₀)
    (hG : tensor0SFamilyContinuousOnSet (I := I) (M := P.M) 2 (Icc θ b)
      (fun t x => metricTensorField (G t) x))
    (kernel : ∀ i, KernelFunction (X.term (subseq i)).M)
    (hkernel : ∀ i, IsEvolvingHeatKernel (X.term (subseq i)).S.family.metric a₀ b₀ (kernel i))
    {K : Set P.M} (hK : IsCompact K)
    (hentropy : Tendsto (fun i => pointedNashEntropy (X.term (subseq i)).S.family.metric
      (kernel i) s b (X.term (subseq i)).basepoint) atTop (𝓝 0)) :
    TendstoUniformlyOn
      (fun i (p : ℝ × P.M) => recentNashProduction (X.term (subseq i)).S.family.metric
        (kernel i) s σ p.1 (Φ.map i p.2))
      (fun _ => 0) atTop (Icc θ b ×ˢ K) := by
  have hσb : σ < b := hσθ.trans hgap
  obtain ⟨M₀, _, hm⟩ := exists_uniform_kernel_secondMoment_bound_of_collar_convergence
    Φ R G hc hgap (has.trans (hsσ.le.trans hσθ.le)) hb hslab hreg hg hG kernel hkernel hK
  have hneg : Tendsto (fun i => -pointedNashEntropy (X.term (subseq i)).S.family.metric
      (kernel i) s b (X.term (subseq i)).basepoint) atTop (𝓝 0) := by
    simpa only [neg_zero] using hentropy.neg
  apply RicciFlow.Analysis.tendstoUniformlyOn_zero_of_recent_production_bound
    (C := (Module.finrank ℝ E : ℝ) / (2 * (σ - s))) (L := b - σ)
    (M := M₀) (δ := θ - σ) (by positivity) (sub_pos.mpr hσθ) hneg
  intro η hη i p hp
  have hKr : IsEvolvingHeatKernel (X.term (subseq i)).S.family.metric a₀ b (kernel i) :=
    (hkernel i).restrict (hg i) le_rfl (has.trans_lt (hsσ.trans hσb)) hb
  have hgr : MetricFamilyLocallySmoothOn (X.term (subseq i)).S.family.metric a₀ b :=
    RicciFlow.Geometry.Metric.Family.LocallySmoothOn.mono (hg i) (Icc_subset_Icc le_rfl hb)
  have hSR (r : ℝ) (hr : r ∈ Ioo s b) (y : (X.term (subseq i)).M)
      (V : TangentSpace I y) :
      -2 * ricciTensor ((X.term (subseq i)).S.family.metric r) y V V ≤
        deriv (fun q => ((X.term (subseq i)).S.family.metric q).inner y V V) r := by
    have h := metricDerivAt (X.term (subseq i)).S (X.term (subseq i)).isSolution
      ⟨r, hreg ⟨has.trans_lt hr.1, hr.2.trans_le hb⟩⟩ y V V
    change HasDerivAt _
      (-2 * metricRicciAt ((X.term (subseq i)).S.base.metric r) y (vec2 V V)) r at h
    simpa only [DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor,
      SolutionOn.family_metric] using h.deriv.ge
  have hNσ (y : (X.term (subseq i)).M) :
      pointedNashEntropy (X.term (subseq i)).S.family.metric (kernel i) s σ y ≤ 0 := by
    have hn := pointedNashEntropy_nonpos (X.term (subseq i)).S
      (X.term (subseq i)).isSolution (hkernel i) (hg i) (hσb.le.trans hb)
      (fun r hr => hreg ⟨hr.1, hr.2.trans_le (hσb.le.trans hb)⟩)
      (fun r hr => hslab ⟨hr.1, hr.2.trans (hσb.le.trans hb)⟩)
      (τ := σ - s) ⟨sub_pos.mpr hsσ, sub_le_sub_left has σ⟩ y
    simpa only [sub_sub_cancel] using hn
  exact recentNashProduction_bound_of_nonpos hKr hgr has hsσ hη.1
    (by linarith [hη.2, hp.1.1]) hp.1.2 hSR hNσ
    (X.term (subseq i)).basepoint (Φ.map i p.2) (hm i p.1 hp.1 p.2 hp.2)

end RicciFlow.Bamler.Regularity
