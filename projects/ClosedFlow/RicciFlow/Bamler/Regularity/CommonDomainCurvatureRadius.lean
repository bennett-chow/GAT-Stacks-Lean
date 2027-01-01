/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.CommonDomainShiftedNashVanishing
import RicciFlow.Bamler.Regularity.EntropyRegularityScaling

/-!
# Original-domain curvature neighborhoods from common-domain convergence

One entropy regularity constant is chosen before the sequence and its geometry.
Fixed later-reference Nash convergence then gives genuine two-sided curvature
neighborhoods of a uniform positive radius around every compact common-domain
cylinder. The actual neighborhoods use the ORIGINAL flow time carrier and the
entire source manifold, including points outside the common-domain image.

This is a curvature continuation input for Bamler I Theorem 10.3. It neither
proves original-reference entropy convergence nor performs a collar exhaustion.
-/

set_option autoImplicit false
noncomputable section

open Set Filter TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped ContDiff Topology ENNReal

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

/-- A universal model-dependent epsilon supplies genuine uniform curvature
neighborhoods on the original time carrier. The later entropy reference sigma
is fixed strictly after rho; the positive radius is half the lower bound for
the extended curvature radius, avoiding an unjustified supremum endpoint.
No curvature bound, shifted entropy convergence or radius conclusion is an input. -/
theorem exists_eventually_common_domain_curvatureRadius :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (X : PointedFlowSeq.{u, uE, uH} I)
        [∀ i, CompactSpace (X.term i).M] [∀ i, ConnectedSpace (X.term i).M]
        (P : PointedRiemannianManifold.{uP, uE, uH} I) [ConnectedSpace P.M]
        (nu : ℕ → ℕ),
        OrdConnected X.D.carrier →
        interior X.D.carrier ⊆ X.D.regular →
        (∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn
          (X.term i).S.base.metric X.D.carrier) →
        ∀ (a₀ b₀ α b ρ σ θ : ℝ), a₀ ≤ α → b ≤ b₀ → a₀ ≤ ρ →
          ρ < σ → σ < θ → α < θ → θ < b → Icc a₀ b₀ ⊆ X.D.carrier →
        ∀ (K : ∀ i, KernelFunction (X.term i).M),
          (∀ i, IsEvolvingHeatKernelOn (X.term i).S.base.metric X.D.carrier (K i)) →
        ∀ (Psi : ∀ n, PartialDiffeomorph I I P.M (X.term (nu n)).M ∞),
          (∀ n, (Psi n).source = univ) →
          (∀ n, Psi n P.basepoint = (X.term (nu n)).basepoint) →
        ∀ (gref : SmoothRiemannianMetric I P.M)
          (hαb : α ≤ b)
          (G : SolutionOn (I := I) (M := P.M) (RealTimeInterval.closed α b hαb)),
          IsSolutionOn G →
        ∀ (A : ℕ → ℝ → SmoothRiemannianMetric I P.M),
          (∀ n t (x : P.M) (v w : TangentSpace I x),
            (A n t).inner x v w = ((X.term (nu n)).S.family.metric t).inner (Psi n x)
              (mfderiv I I (Psi n) x v) (mfderiv I I (Psi n) x w)) →
          (∀ Q : Set P.M, IsCompact Q → ∀ m : ℕ, ∀ δ : ℝ, 0 < δ →
            ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc α b,
              metricDerivNormSupOn Q m (A n t) (G.base.metric t) gref < δ) →
          Tendsto (fun n => pointedNashEntropy (X.term (nu n)).S.family.metric
            (K (nu n)) ρ b (X.term (nu n)).basepoint) atTop (𝓝 0) →
          ∀ Q : Set P.M, IsCompact Q → ∀ᶠ n in atTop,
            ∀ t ∈ Icc θ b, ∀ x ∈ Q,
              ENNReal.ofReal (ε * Real.sqrt (θ - σ)) ≤
                curvatureRadius (X.term (nu n)).S (Psi n x) t ∧
              IsCurvatureRadius (X.term (nu n)).S (Psi n x) t
                (ε * Real.sqrt (θ - σ) / 2) := by
  obtain ⟨ε, hε, hbound⟩ := exists_entropy_regularity_scale.{u, uE, uH} (I := I)
  refine ⟨ε, hε, ?_⟩
  intro X _ _ P _ nu hinterval hregular hflow
    a₀ b₀ α b ρ σ θ ha hb hρ hρσ hσθ hαθ hθb hcarrier
    K hK Psi hsource hbase gref hαb G hG A hA hconv hentropy Q hQ
  have hab : a₀ < b₀ := ha.trans_lt ((hαθ.trans hθb).trans_le hb)
  have hg (i : ℕ) : MetricFamilyLocallySmoothOn
      (X.term i).S.family.metric a₀ b₀ :=
    (hflow i).metric_local_extension.mono hcarrier
  have hKslab (i : ℕ) : IsEvolvingHeatKernel
      (X.term i).S.family.metric a₀ b₀ (K i) := hK i a₀ b₀ hab hcarrier
  have hregularSlab : Ioo a₀ b₀ ⊆ X.D.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr
      (Ioo_subset_Icc_self.trans hcarrier)).trans hregular
  have hunif := shiftedNashEntropy_tendstoUniformlyOn_zero_of_common_domain_convergence
    (X := X) (P := P) (nu := nu) ha hb hρ hρσ hσθ hαθ hθb
    hcarrier hregularSlab hg K hKslab Psi hsource hbase gref G hG A hA hconv hentropy Q hQ
  have hR : 0 < ε * Real.sqrt (θ - σ) :=
    mul_pos hε (Real.sqrt_pos.mpr (sub_pos.mpr hσθ))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif ε hε] with n hn
  intro t ht x hx
  have hσt : σ < t := hσθ.trans_le ht.1
  have hsqrt : 0 < Real.sqrt (t - σ) := Real.sqrt_pos.mpr (sub_pos.mpr hσt)
  have hstart : t - Real.sqrt (t - σ) ^ 2 = σ := by
    rw [Real.sq_sqrt (sub_pos.mpr hσt).le]
    ring
  have hwindow : Icc (t - Real.sqrt (t - σ) ^ 2) t ⊆ X.D.carrier := by
    rw [hstart]
    exact (Icc_subset_Icc (hρ.trans hρσ.le) (ht.2.trans hb)).trans hcarrier
  have hNabs : |pointedNashEntropy (X.term (nu n)).S.family.metric
      (K (nu n)) σ t (Psi n x)| < ε := by
    simpa only [Real.dist_eq, zero_sub, abs_neg] using hn (t, x) ⟨ht, hx⟩
  have hN : -ε ≤ pointedNashEntropy (X.term (nu n)).S.base.metric
      (K (nu n)) (t - Real.sqrt (t - σ) ^ 2) t (Psi n x) := by
    simpa only [hstart, SolutionOn.family_metric] using (abs_lt.mp hNabs).1.le
  have hraw := hbound X.D (X.term (nu n)) hinterval hregular (hflow (nu n))
    (K (nu n)) (hK (nu n)) t (Real.sqrt (t - σ)) hsqrt hwindow (Psi n x) hN
  have hrad : ENNReal.ofReal (ε * Real.sqrt (θ - σ)) ≤
      curvatureRadius (X.term (nu n)).S (Psi n x) t :=
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (sub_le_sub_right ht.1 σ)) hε.le)).trans hraw
  refine ⟨hrad, isCurvatureRadius_of_lt (X.term (nu n)).S (half_pos hR) ?_⟩
  exact ((ENNReal.ofReal_lt_ofReal_iff hR).mpr (half_lt_self hR)).trans_le hrad

end RicciFlow.Bamler.Regularity
