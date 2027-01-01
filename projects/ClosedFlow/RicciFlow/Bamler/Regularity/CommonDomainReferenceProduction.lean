/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.CommonDomainCollarMoments
import RicciFlow.Bamler.Entropy.RecentProduction

/-! # Recent Nash production from a later common domain

The original analytic interval, kernel and entropy reference are retained.
Actual pullback convergence is needed only on the later geometric window.
An all-index moment engine feeds the quantitative recent-production estimate;
the geometric receiver derives its moments, including the terminal Dirac face
and finite prefix. No completeness or homogeneous-entropy conclusion is used.
-/
set_option autoImplicit false
noncomputable section
open Set Filter TopologicalSpace Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped ContDiff Topology
namespace RicciFlow.Bamler.Regularity
universe u uP uE uH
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
  {P : PointedRiemannianManifold.{uP, uE, uH} I} {subseq : ℕ → ℕ}
section Moments
variable [∀ i, CompactSpace (X.term (subseq i)).M]
  [∀ i, PreconnectedSpace (X.term (subseq i)).M]
private local instance (i : ℕ) : MeasurableSpace (X.term (subseq i)).M :=
  borel (X.term (subseq i)).M
private local instance (i : ℕ) : BorelSpace (X.term (subseq i)).M := ⟨rfl⟩
private local instance (i : ℕ) : Nonempty (X.term (subseq i)).M :=
  ⟨(X.term (subseq i)).basepoint⟩
private local instance (i : ℕ) : ConnectedSpace (X.term (subseq i)).M := ⟨inferInstance⟩

/-- An all-index actual kernel moment bound and vanishing original basepoint
entropy imply uniform recent-production convergence on a closed later cylinder.
The super-Ricci inequality and cutoff entropy sign are produced from the actual
Ricci solutions. The target set need not be compact for this moment engine. -/
theorem tendstoUniformlyOn_recentNashProduction_of_kernel_moments
    (Φ : PointedCGHMaps X P subseq)
    {a₀ b₀ s σ θ b : ℝ} (has : a₀ ≤ s) (hsσ : s < σ) (hσθ : σ < θ)
    (hgap : θ < b) (hb : b ≤ b₀)
    (hslab : Icc a₀ b₀ ⊆ X.D.carrier) (hreg : Ioo a₀ b₀ ⊆ X.D.regular)
    (hg : ∀ i, MetricFamilyLocallySmoothOn (X.term (subseq i)).S.family.metric a₀ b₀)
    (kernel : ∀ i, KernelFunction (X.term (subseq i)).M)
    (hkernel : ∀ i, IsEvolvingHeatKernel (X.term (subseq i)).S.family.metric a₀ b₀ (kernel i))
    {Q : Set P.M}
    (hmoment : ∃ M₀ : ℝ, ∀ i, ∀ t (ht : t ∈ Icc θ b), ∀ p ∈ Q,
      (∫ y, (riemannianEDistOf ((X.term (subseq i)).S.family.metric t)
        (Φ.map i p) y).toReal ^ 2
        ∂(conjugateKernelProbability (X.term (subseq i)).S.family.metric (kernel i)
          (hkernel i) (has.trans ((hsσ.le.trans hσθ.le).trans ht.1)) ht.2 hb
          (X.term (subseq i)).basepoint : Measure (X.term (subseq i)).M)) ≤ M₀)
    (hentropy : Tendsto (fun i => pointedNashEntropy (X.term (subseq i)).S.family.metric
      (kernel i) s b (X.term (subseq i)).basepoint) atTop (𝓝 0)) :
    TendstoUniformlyOn
      (fun i (p : ℝ × P.M) => recentNashProduction (X.term (subseq i)).S.family.metric
        (kernel i) s σ p.1 (Φ.map i p.2))
      (fun _ => 0) atTop (Icc θ b ×ˢ Q) := by
  have hσb : σ < b := hσθ.trans hgap
  obtain ⟨M₀, hm⟩ := hmoment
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

end Moments

variable [PreconnectedSpace P.M] [∀ i, CompactSpace (X.term i).M]
  [∀ i, PreconnectedSpace (X.term i).M]

/-- Actual common-domain convergence only on the later window `[a,b]` makes
recent production vanish uniformly on every compact closed later cylinder.
The original reference `s`, full kernel and sample volumes are unchanged.
No scalar, moment, production or homogeneous-entropy estimate is supplied. -/
theorem tendstoUniformlyOn_recentNashProduction_of_common_domain_convergence_from_reference
    {a₀ b₀ a b s σ θ : ℝ} (ha : a₀ ≤ a) (hb : b ≤ b₀)
    (has : a₀ ≤ s) (hsσ : s < σ) (hσθ : σ < θ) (haθ : a ≤ θ) (hθb : θ < b)
    (hcarrier : Icc a₀ b₀ ⊆ X.D.carrier) (hregular : Ioo a₀ b₀ ⊆ X.D.regular)
    (hg : ∀ i, MetricFamilyLocallySmoothOn (X.term i).S.family.metric a₀ b₀)
    (K : ∀ i, KernelFunction (X.term i).M)
    (hK : ∀ i, IsEvolvingHeatKernel (X.term i).S.family.metric a₀ b₀ (K i))
    (Psi : ∀ n, PartialDiffeomorph I I P.M (X.term (subseq n)).M ∞)
    (hsource : ∀ n, (Psi n).source = univ)
    (hbase : ∀ n, Psi n P.basepoint = (X.term (subseq n)).basepoint)
    (R : SmoothRiemannianMetric I P.M)
    (G : SolutionOn (I := I) (M := P.M)
      (RealTimeInterval.closed a b (haθ.trans hθb.le)))
    (hG : IsSolutionOn G) (A : ℕ → ℝ → SmoothRiemannianMetric I P.M)
    (hA : ∀ n t (x : P.M) (v w : TangentSpace I x),
      (A n t).inner x v w = ((X.term (subseq n)).S.family.metric t).inner (Psi n x)
        (mfderiv I I (Psi n) x v) (mfderiv I I (Psi n) x w))
    (hconv : ∀ Q : Set P.M, IsCompact Q → ∀ p : ℕ, ∀ epsilon : ℝ,
      0 < epsilon → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc a b,
        metricDerivNormSupOn Q p (A n t) (G.base.metric t) R < epsilon)
    (hentropy : Tendsto (fun n => pointedNashEntropy (X.term (subseq n)).S.family.metric
      (K (subseq n)) s b (X.term (subseq n)).basepoint) atTop (𝓝 0)) :
    ∀ Q : Set P.M, IsCompact Q → TendstoUniformlyOn
      (fun n (p : ℝ × P.M) => recentNashProduction (X.term (subseq n)).S.family.metric
        (K (subseq n)) s σ p.1 (Psi n p.2))
      (fun _ => 0) atTop (Icc θ b ×ˢ Q) := by
  intro Q hQ
  obtain ⟨M₀, _, hm⟩ := exists_uniform_kernel_secondMoment_bound_of_common_domain_convergence
    (haθ.trans_lt hθb) ha hb hcarrier hregular hg K hK Psi hsource hbase R G hG A hA hconv hQ
  let Phi : PointedCGHMaps X P subseq := PointedCGHMaps.ofCommonDomain Psi hsource hbase
  let : ∀ i, CompactSpace (X.term (subseq i)).M :=
    fun i => inferInstanceAs (CompactSpace (X.term (subseq i)).M)
  let : ∀ i, PreconnectedSpace (X.term (subseq i)).M :=
    fun i => inferInstanceAs (PreconnectedSpace (X.term (subseq i)).M)
  apply tendstoUniformlyOn_recentNashProduction_of_kernel_moments Phi has hsσ hσθ hθb hb
    hcarrier hregular (fun n => hg (subseq n)) (fun n => K (subseq n))
    (fun n => hK (subseq n)) ?_ hentropy
  exact ⟨M₀, fun n t ht p hp => hm n t ⟨haθ.trans ht.1, ht.2⟩ p hp⟩

end RicciFlow.Bamler.Regularity
