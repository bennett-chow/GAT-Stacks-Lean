/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.CommonDomainHomogeneousVanishing
import RicciFlow.Bamler.Regularity.CommonDomainReferenceProduction

/-!
# Fixed later-reference Nash vanishing on a common domain

The original-reference basepoint entropy supplies both terms of the exact Nash
Duhamel identity at one fixed later reference. Actual common-domain convergence
is needed only on the later geometric window. The entire selected sequence,
original kernels, sample volumes and closed terminal face are retained.

The lower geometric face has a strict smoothing margin. No completeness or
uniform passage back to the original entropy reference is asserted.
-/
set_option autoImplicit false
noncomputable section

open Set Filter TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped ContDiff Topology

namespace RicciFlow.Bamler.Regularity

universe u uP uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle
  PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.t2 PointedFlowData.sigmaCompact PointedFlowData.t2TangentBundle

variable {X : PointedFlowSeq.{u, uE, uH} I}
  {P : PointedRiemannianManifold.{uP, uE, uH} I} {nu : ℕ → ℕ}
  [ConnectedSpace P.M] [∀ i, CompactSpace (X.term i).M]
  [∀ i, PreconnectedSpace (X.term i).M]

/-- Original-reference basepoint Nash convergence and actual common-domain
Ricci convergence imply uniform vanishing at each fixed strictly later entropy
reference on compact closed later cylinders. The common manifold may be
incomplete. No moment, entropy bound, production estimate, heat limit or desired
convergence is supplied, and no further subsequence is taken. -/
theorem shiftedNashEntropy_tendstoUniformlyOn_zero_of_common_domain_convergence
    {a₀ b₀ α b ρ σ θ : ℝ} (ha : a₀ ≤ α) (hb : b ≤ b₀)
    (hρ : a₀ ≤ ρ) (hρσ : ρ < σ) (hσθ : σ < θ) (hαθ : α < θ) (hθb : θ < b)
    (hcarrier : Icc a₀ b₀ ⊆ X.D.carrier) (hregular : Ioo a₀ b₀ ⊆ X.D.regular)
    (hg : ∀ i, MetricFamilyLocallySmoothOn (X.term i).S.family.metric a₀ b₀)
    (K : ∀ i, KernelFunction (X.term i).M)
    (hK : ∀ i, IsEvolvingHeatKernel (X.term i).S.family.metric a₀ b₀ (K i))
    (Psi : ∀ n, PartialDiffeomorph I I P.M (X.term (nu n)).M ∞)
    (hsource : ∀ n, (Psi n).source = univ)
    (hbase : ∀ n, Psi n P.basepoint = (X.term (nu n)).basepoint)
    (gref : SmoothRiemannianMetric I P.M)
    (G : SolutionOn (I := I) (M := P.M)
      (RealTimeInterval.closed α b (hαθ.trans hθb).le))
    (hG : IsSolutionOn G) (A : ℕ → ℝ → SmoothRiemannianMetric I P.M)
    (hA : ∀ n t (x : P.M) (v w : TangentSpace I x),
      (A n t).inner x v w = ((X.term (nu n)).S.family.metric t).inner (Psi n x)
        (mfderiv I I (Psi n) x v) (mfderiv I I (Psi n) x w))
    (hconv : ∀ Q : Set P.M, IsCompact Q → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc α b,
        metricDerivNormSupOn Q m (A n t) (G.base.metric t) gref < ε)
    (hentropy : Tendsto (fun n => pointedNashEntropy (X.term (nu n)).S.family.metric
      (K (nu n)) ρ b (X.term (nu n)).basepoint) atTop (𝓝 0)) :
    ∀ Q : Set P.M, IsCompact Q → TendstoUniformlyOn
      (fun n (z : ℝ × P.M) => pointedNashEntropy (X.term (nu n)).S.family.metric
        (K (nu n)) σ z.1 (Psi n z.2)) (fun _ => 0) atTop (Icc θ b ×ˢ Q) := by
  have hσb : σ < b := hσθ.trans hθb
  have haσ : a₀ ≤ σ := hρ.trans hρσ.le
  obtain ⟨η, hηlo, hηθ⟩ := exists_between (max_lt hαθ hσθ)
  have hαη : α < η := (le_max_left α σ).trans_lt hηlo
  have hση : σ < η := (le_max_right α σ).trans_lt hηlo
  have hηb : η < b := hηθ.trans hθb
  have hshifted : Tendsto (fun n => pointedNashEntropy
      (X.term (nu n)).S.family.metric (K (nu n)) σ b
      (X.term (nu n)).basepoint) atTop (𝓝 0) := by
    have hnonpos (n : ℕ) : pointedNashEntropy (X.term (nu n)).S.family.metric
        (K (nu n)) σ b (X.term (nu n)).basepoint ≤ 0 := by
      have h := pointedNashEntropy_nonpos (X.term (nu n)).S (X.term (nu n)).isSolution
        (hK (nu n)) (hg (nu n)) hb
        (fun r hr => hregular ⟨hr.1, hr.2.trans_le hb⟩)
        (fun r hr => hcarrier ⟨hr.1, hr.2.trans hb⟩)
        (τ := b - σ) ⟨sub_pos.mpr hσb, sub_le_sub_left haσ b⟩
        (X.term (nu n)).basepoint
      simpa only [sub_sub_cancel] using h
    have hcompare (n : ℕ) : pointedNashEntropy (X.term (nu n)).S.family.metric
        (K (nu n)) ρ b (X.term (nu n)).basepoint ≤
          pointedNashEntropy (X.term (nu n)).S.family.metric
            (K (nu n)) σ b (X.term (nu n)).basepoint := by
      have hm := pointedNashEntropy_antitoneOn_scale (X.term (nu n)).S
        (X.term (nu n)).isSolution (hK (nu n)) (hg (nu n)) hb
        (fun r hr => hregular ⟨hr.1, hr.2.trans_le hb⟩)
        (fun r hr => hcarrier ⟨hr.1, hr.2.trans hb⟩)
        (Nat.pos_of_ne_zero (NeZero.ne _)) (X.term (nu n)).basepoint
      have hh := hm
        (show b - σ ∈ Ioc 0 (b - a₀) from
          ⟨sub_pos.mpr hσb, sub_le_sub_left haσ b⟩)
        (show b - ρ ∈ Ioc 0 (b - a₀) from
          ⟨sub_pos.mpr (hρσ.trans hσb), sub_le_sub_left hρ b⟩)
        (sub_le_sub_left hρσ.le b)
      simpa only [sub_sub_cancel] using hh
    have hh := squeeze_zero (fun n => neg_nonneg.mpr (hnonpos n))
      (fun n => neg_le_neg (hcompare n))
      (by simpa only [neg_zero] using hentropy.neg)
    simpa only [neg_neg, neg_zero] using hh.neg
  intro Q hQ
  have hrecent :=
    tendstoUniformlyOn_recentNashProduction_of_common_domain_convergence_from_reference
      (subseq := nu) ha hb haσ hση hηθ hαθ.le hθb hcarrier hregular hg K hK
      Psi hsource hbase gref G hG A hA hconv hshifted Q hQ
  have hhom := homogeneousNashEvolution_tendstoUniformlyOn_zero_of_common_domain_convergence
    (nu := nu) ha hb hρ hρσ hση le_rfl hαη.le hηb
    hcarrier hregular hg K hK Psi hsource hbase gref G hG A hA hconv hentropy
    (Icc θ b ×ˢ Q)
    (fun z hz => ⟨⟨hηθ.trans_le hz.1.1, hz.1.2⟩, mem_univ _⟩)
    (isCompact_Icc.prod hQ)
  have hSR (n : ℕ) (r : ℝ) (hr : r ∈ Ioo σ b) (y : (X.term (nu n)).M)
      (V : TangentSpace I y) :
      -2 * ricciTensor ((X.term (nu n)).S.family.metric r) y V V ≤
        deriv (fun q => ((X.term (nu n)).S.family.metric q).inner y V V) r := by
    have h := metricDerivAt (X.term (nu n)).S (X.term (nu n)).isSolution
      ⟨r, hregular ⟨haσ.trans_lt hr.1, hr.2.trans_le hb⟩⟩ y V V
    change HasDerivAt _
      (-2 * metricRicciAt ((X.term (nu n)).S.base.metric r) y (vec2 V V)) r at h
    simpa only [DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor,
      SolutionOn.family_metric] using h.deriv.ge
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hhom (ε / 2) (by linarith),
    Metric.tendstoUniformlyOn_iff.mp hrecent (ε / 2) (by linarith)] with n hn hr
  intro z hz
  have hd := neg_pointedNashEntropy_eq_heat_add_recent (hK (nu n)) (hg (nu n))
    haσ hση (hηθ.trans_le hz.1.1) (hz.1.2.trans hb)
    (fun r hrt y V => hSR n r ⟨hrt.1, hrt.2.trans_le hz.1.2⟩ y V) (Psi n z.2)
  have hn' := hn z hz
  have hr' := hr z hz
  simp only [Real.dist_eq, zero_sub, abs_neg] at hn' hr' ⊢
  calc
    |pointedNashEntropy (X.term (nu n)).S.family.metric (K (nu n)) σ z.1 (Psi n z.2)| =
        |-pointedNashEntropy (X.term (nu n)).S.family.metric
          (K (nu n)) σ z.1 (Psi n z.2)| := (abs_neg _).symm
    _ = |kernelEvolution (X.term (nu n)).S.family.metric (K (nu n)) η
        (fun y => -pointedNashEntropy (X.term (nu n)).S.family.metric (K (nu n)) σ η y)
        z.1 (Psi n z.2) + recentNashProduction (X.term (nu n)).S.family.metric
          (K (nu n)) σ η z.1 (Psi n z.2)| := congrArg abs hd
    _ ≤ |kernelEvolution (X.term (nu n)).S.family.metric (K (nu n)) η
        (fun y => -pointedNashEntropy (X.term (nu n)).S.family.metric (K (nu n)) σ η y)
        z.1 (Psi n z.2)| + |recentNashProduction (X.term (nu n)).S.family.metric
          (K (nu n)) σ η z.1 (Psi n z.2)| := abs_add_le _ _
    _ < ε := by linarith

end RicciFlow.Bamler.Regularity
