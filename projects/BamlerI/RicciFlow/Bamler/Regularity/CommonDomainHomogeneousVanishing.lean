/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Heat.Evolving.CommonDomainForwardCompactness
import RicciFlow.Bamler.Regularity.CommonDomainNashBound
import RicciFlow.Analysis.Parabolic.LocalPositivity.SmoothMetric

/-!
# Homogeneous entropy vanishing on a connected common domain

Original-reference basepoint entropy convergence and actual pullback Ricci
convergence produce local scalar bounds for the fixed later-reference heat
evolution. Every analytic subsequence has a nonnegative smooth limit whose
terminal basepoint value is zero. The local terminal strong maximum principle
makes that limit zero on the connected, possibly incomplete common manifold.
The conclusion retains the entire geometrically selected sequence and the
original kernels, maps, source measure and closed terminal face.

No complete geometric limit or global heat bound is assumed. This theorem does
not control recent production or propagate the original entropy reference.
-/
set_option autoImplicit false
noncomputable section

open Bundle Set Filter TopologicalSpace Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Parabolic
open RicciFlow.Bamler.Entropy
open scoped ContDiff Topology NNReal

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

private theorem exists_homogeneousNash_subsequence_zero
    {a₀ b₀ α b ρ σ η cut : ℝ} (ha : a₀ ≤ α) (hb : b ≤ b₀)
    (hρ : a₀ ≤ ρ) (hρσ : ρ < σ) (hση : σ < η)
    (hηcut : η ≤ cut) (hαcut : α ≤ cut) (hcut : cut < b)
    (hcarrier : Icc a₀ b₀ ⊆ X.D.carrier) (hregular : Ioo a₀ b₀ ⊆ X.D.regular)
    (hg : ∀ i, MetricFamilyLocallySmoothOn (X.term i).S.family.metric a₀ b₀)
    (K : ∀ i, KernelFunction (X.term i).M)
    (hK : ∀ i, IsEvolvingHeatKernel (X.term i).S.family.metric a₀ b₀ (K i))
    (Psi : ∀ n, PartialDiffeomorph I I P.M (X.term (nu n)).M ∞)
    (hsource : ∀ n, (Psi n).source = univ)
    (hbase : ∀ n, Psi n P.basepoint = (X.term (nu n)).basepoint)
    (gref : SmoothRiemannianMetric I P.M)
    (G : SolutionOn (I := I) (M := P.M)
      (RealTimeInterval.closed α b (hαcut.trans hcut.le)))
    (hG : IsSolutionOn G) (A : ℕ → ℝ → SmoothRiemannianMetric I P.M)
    (hA : ∀ n t (x : P.M) (v w : TangentSpace I x),
      (A n t).inner x v w = ((X.term (nu n)).S.family.metric t).inner (Psi n x)
        (mfderiv I I (Psi n) x v) (mfderiv I I (Psi n) x w))
    (hconv : ∀ Q : Set P.M, IsCompact Q → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc α b,
        metricDerivNormSupOn Q m (A n t) (G.base.metric t) gref < ε)
    (hentropy : Tendsto (fun n => pointedNashEntropy (X.term (nu n)).S.family.metric
      (K (nu n)) ρ b (X.term (nu n)).basepoint) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ Q : Set (ℝ × P.M),
      Q ⊆ Ioc cut b ×ˢ univ → IsCompact Q → TendstoUniformlyOn
        (fun n z => kernelEvolution (X.term (nu (φ n))).S.family.metric (K (nu (φ n))) η
          (fun y => -pointedNashEntropy (X.term (nu (φ n))).S.family.metric
            (K (nu (φ n))) σ η y) z.1 (Psi (φ n) z.2))
        (fun _ => 0) atTop Q := by
  have hηb : η < b := hηcut.trans_lt hcut
  have haσ : a₀ ≤ σ := hρ.trans hρσ.le
  let : ∀ i, CompactSpace (X.term (nu i)).M :=
    fun i => inferInstanceAs (CompactSpace (X.term (nu i)).M)
  let : ∀ i, PreconnectedSpace (X.term (nu i)).M :=
    fun i => inferInstanceAs (PreconnectedSpace (X.term (nu i)).M)
  let f : ∀ i, (X.term i).M → ℝ := fun i y =>
    -pointedNashEntropy (X.term i).S.family.metric (K i) σ η y
  have hf (i : ℕ) : Continuous (f i) :=
    (pointedNashEntropy_contMDiff (hK i) haσ hση (hηb.le.trans hb)).continuous.neg
  have hf0 (i : ℕ) (y : (X.term i).M) : 0 ≤ f i y := by
    have h := pointedNashEntropy_nonpos (X.term i).S (X.term i).isSolution
      (hK i) (hg i) (hηb.le.trans hb)
      (fun q hq => hregular ⟨hq.1, hq.2.trans_le (hηb.le.trans hb)⟩)
      (fun q hq => hcarrier ⟨hq.1, hq.2.trans (hηb.le.trans hb)⟩)
      (τ := η - σ) ⟨sub_pos.mpr hση, by linarith only [haσ]⟩ y
    exact neg_nonneg.mpr (by simpa only [sub_sub_cancel] using! h)
  obtain ⟨B, hB⟩ := hentropy.bddBelow_range
  have hN : ∀ᶠ n in atTop, -(-B) ≤ pointedNashEntropy
      (X.term (nu n)).S.family.metric (K (nu n)) ρ b (X.term (nu n)).basepoint :=
    Eventually.of_forall fun n => by simpa only [neg_neg] using hB (mem_range_self n)
  have hbound : ∀ c, cut < c → c < b → ∀ Q : Set P.M, IsCompact Q →
      ∃ C : ℝ≥0, ∀ᶠ n in atTop, ∀ t ∈ Icc c b, ∀ x ∈ Q,
        |compactDataEvolution (X.term (nu n)).S.family.metric (K (nu n)) η
          (f (nu n)) t (Psi n x)| ≤ C := by
    intro c hcutc hcb Q hQ
    obtain ⟨C, hC, hNB⟩ := exists_uniform_shiftedNash_bound_of_common_domain_convergence
      ha hb hρ hρσ (hση.trans (hηcut.trans_lt hcutc))
      (hαcut.trans hcutc.le) hcb hcarrier hregular hg K hK Psi hsource hbase
      gref G hG A hA hconv hN Q hQ
    refine ⟨⟨C, hC⟩, Eventually.of_forall ?_⟩
    intro n t ht x hx
    have he := homogeneousNashEvolution_mem_Icc (X.term (nu n)).S
      (X.term (nu n)).isSolution (hK (nu n)) (hg (nu n)) haσ hση
      (hηcut.trans_lt (hcutc.trans_le ht.1)) (ht.2.trans hb)
      (fun q hq => hregular ⟨hq.1, hq.2.trans_le (ht.2.trans hb)⟩)
      (fun q hq => hcarrier ⟨hq.1, hq.2.trans (ht.2.trans hb)⟩) (Psi n x)
    change compactDataEvolution (X.term (nu n)).S.family.metric (K (nu n)) η
      (f (nu n)) t (Psi n x) ∈ Icc 0
        (-pointedNashEntropy (X.term (nu n)).S.family.metric (K (nu n)) σ t (Psi n x)) at he
    exact (abs_of_nonneg he.1).le.trans
      (he.2.trans (neg_le_of_neg_le (hNB n t ht x hx).1))
  have hcar : Icc α b ⊆ X.D.carrier := (Icc_subset_Icc ha hb).trans hcarrier
  have hreg : Ioo α b ⊆ X.D.regular := (Ioo_subset_Ioo ha hb).trans hregular
  obtain ⟨φ, v, hφ, hv, hlocal, hcompact, _, hpos, heq⟩ :=
    exists_compactDataEvolution_smooth_limit_of_common_domain_convergence
      hcar hreg hb (haσ.trans hση.le) hηcut hαcut hcut K hK Psi hsource
      gref G hG A hA hconv f hf hbound
  have hbaseT := homogeneousNashEvolution_base_tendsto_zero_from_reference
    (X := X) (subseq := nu) hρ hρσ hση hηb hb hcarrier hregular
    (fun n => hg (nu n)) (fun n => K (nu n)) (fun n => hK (nu n)) hentropy
  have hvbase := hlocal.tendsto_at (a := (b, P.basepoint))
    ⟨⟨hcut, le_rfl⟩, mem_univ _⟩
  have hzero : Tendsto (fun n => compactDataEvolution
      (X.term (nu (φ n))).S.family.metric (K (nu (φ n))) η (f (nu (φ n))) b
      (Psi (φ n) P.basepoint)) atTop (𝓝 0) := by
    simpa only [hbase, Function.comp_def] using! hbaseT.comp hφ.tendsto_atTop
  have hvbase0 : v (b, P.basepoint) = 0 := tendsto_nhds_unique hvbase hzero
  have hvnonneg := hpos hf0
  have hvzero : ∀ z ∈ Ioc cut b ×ˢ (univ : Set P.M), v z = 0 := by
    intro z hz
    let c : ℝ := (cut + z.1) / 2
    have hcutc : cut < c := by dsimp [c]; linarith [hz.1.1]
    have hcz : c ≤ z.1 := by dsimp [c]; linarith [hz.1.1]
    have hcb : c < b := by dsimp [c]; linarith [hcut, hz.1.2]
    have hαc : α < c := hαcut.trans_lt hcutc
    have hsub : Icc c b ×ˢ (univ : Set P.M) ⊆ Ioc cut b ×ˢ univ :=
      fun q hq => ⟨⟨hcutc.trans_le hq.1.1, hq.1.2⟩, hq.2⟩
    have hmetric := solution_metricCLMSection_contMDiffOn_closed
      G hG hαc hcb (Subset.refl _) (Subset.refl _)
    have hX : ContinuousOn (fun p : ℝ × P.M =>
        (⟨p.2, (0 : TangentSpace I p.2)⟩ : TangentBundle I P.M)) (Icc c b ×ˢ univ) :=
      ((continuous_zeroSection ℝ (F := E) (E := TangentSpace I)).comp
        continuous_snd).continuousOn
    have hsuper : ∀ t ∈ Ioc c b, ∀ x : P.M,
        (0 : ℝ) * v (t, x) ≤ derivWithin (fun q => v (q, x)) (Icc c b) t -
          (laplacian (LeviCivita (G.base.metric t)) (G.base.metric t) (fun y => v (t, y)) x +
            (G.base.metric t).inner x 0
              (gradientFun (G.base.metric t) (fun y => v (t, y)) x)) := by
      intro t ht x
      have hd := ((heq t ⟨hcutc.trans ht.1, ht.2⟩ x).mono
        (fun q hq => ⟨hcutc.le.trans hq.1, hq.2⟩)).derivWithin
          ((uniqueDiffOn_Icc hcb) t ⟨ht.1.le, ht.2⟩)
      rw [hd]
      simp only [zero_mul, map_zero, zero_apply, add_zero, sub_self, le_refl]
    have hvanish := (strong_maximum_principle_of_smooth_metric G.base.metric hcb hmetric
      (fun _ _ => 0) hX (fun t x => v (t, x)) (hv.continuousOn.mono hsub)
      (hv.mono (fun q hq => hsub ⟨⟨hq.1.1.le, hq.1.2⟩, hq.2⟩))
      (fun t ht x => hvnonneg (t, x) (hsub ⟨ht, mem_univ x⟩))
      (fun _ _ => 0) 0 (fun _ _ _ => le_rfl) hsuper).2.2 P.basepoint hvbase0
    exact hvanish z.1 ⟨hcz, hz.1.2⟩ z.2
  refine ⟨φ, hφ, fun Q hQ hQc => ?_⟩
  exact (hcompact Q hQ hQc).congr_right (fun z hz => hvzero z (hQ hz))

/-- Actual common-domain geometry propagates original-reference basepoint
entropy convergence into vanishing of the fixed later-reference homogeneous
heat evolution on every compact set through the terminal face. The common
manifold need only be connected; no completeness, heat bound, moment, PDE,
limit function, terminal-zero value or production estimate is assumed. -/
theorem homogeneousNashEvolution_tendstoUniformlyOn_zero_of_common_domain_convergence
    {a₀ b₀ α b ρ σ η cut : ℝ} (ha : a₀ ≤ α) (hb : b ≤ b₀)
    (hρ : a₀ ≤ ρ) (hρσ : ρ < σ) (hση : σ < η)
    (hηcut : η ≤ cut) (hαcut : α ≤ cut) (hcut : cut < b)
    (hcarrier : Icc a₀ b₀ ⊆ X.D.carrier) (hregular : Ioo a₀ b₀ ⊆ X.D.regular)
    (hg : ∀ i, MetricFamilyLocallySmoothOn (X.term i).S.family.metric a₀ b₀)
    (K : ∀ i, KernelFunction (X.term i).M)
    (hK : ∀ i, IsEvolvingHeatKernel (X.term i).S.family.metric a₀ b₀ (K i))
    (Psi : ∀ n, PartialDiffeomorph I I P.M (X.term (nu n)).M ∞)
    (hsource : ∀ n, (Psi n).source = univ)
    (hbase : ∀ n, Psi n P.basepoint = (X.term (nu n)).basepoint)
    (gref : SmoothRiemannianMetric I P.M)
    (G : SolutionOn (I := I) (M := P.M)
      (RealTimeInterval.closed α b (hαcut.trans hcut.le)))
    (hG : IsSolutionOn G) (A : ℕ → ℝ → SmoothRiemannianMetric I P.M)
    (hA : ∀ n t (x : P.M) (v w : TangentSpace I x),
      (A n t).inner x v w = ((X.term (nu n)).S.family.metric t).inner (Psi n x)
        (mfderiv I I (Psi n) x v) (mfderiv I I (Psi n) x w))
    (hconv : ∀ Q : Set P.M, IsCompact Q → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc α b,
        metricDerivNormSupOn Q m (A n t) (G.base.metric t) gref < ε)
    (hentropy : Tendsto (fun n => pointedNashEntropy (X.term (nu n)).S.family.metric
      (K (nu n)) ρ b (X.term (nu n)).basepoint) atTop (𝓝 0)) :
    ∀ Q : Set (ℝ × P.M), Q ⊆ Ioc cut b ×ˢ univ → IsCompact Q →
      TendstoUniformlyOn
        (fun n z => kernelEvolution (X.term (nu n)).S.family.metric (K (nu n)) η
          (fun y => -pointedNashEntropy (X.term (nu n)).S.family.metric
            (K (nu n)) σ η y) z.1 (Psi n z.2)) (fun _ => 0) atTop Q := by
  intro Q hQ hQc
  let F := fun n (z : ℝ × P.M) => kernelEvolution
    (X.term (nu n)).S.family.metric (K (nu n)) η
    (fun y => -pointedNashEntropy (X.term (nu n)).S.family.metric (K (nu n)) σ η y)
    z.1 (Psi n z.2)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  by_contra hnot
  obtain ⟨ψ, hψ, hbad⟩ := Filter.extraction_of_frequently_atTop (not_eventually.mp hnot)
  have hconv' : ∀ W : Set P.M, IsCompact W → ∀ m : ℕ, ∀ δ : ℝ, 0 < δ →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc α b,
        metricDerivNormSupOn W m (A (ψ n) t) (G.base.metric t) gref < δ := by
    intro W hW m δ hδ
    obtain ⟨N, hN⟩ := hconv W hW m δ hδ
    exact ⟨N, fun n hn t ht => hN (ψ n) (hn.trans (hψ.id_le n)) t ht⟩
  obtain ⟨φ, _, hclose⟩ := exists_homogeneousNash_subsequence_zero
    (nu := fun n => nu (ψ n)) ha hb hρ hρσ hση hηcut hαcut hcut
    hcarrier hregular hg K hK (fun n => Psi (ψ n))
    (fun n => hsource (ψ n)) (fun n => hbase (ψ n)) gref G hG
    (fun n => A (ψ n)) (fun n => hA (ψ n)) hconv'
    (hentropy.comp hψ.tendsto_atTop)
  have he := Metric.tendstoUniformlyOn_iff.mp (hclose Q hQ hQc) ε hε
  change ∀ᶠ n in atTop, ∀ z ∈ Q, dist (0 : ℝ) (F (ψ (φ n)) z) < ε at he
  obtain ⟨n, hn⟩ := he.exists
  exact hbad (φ n) hn

end RicciFlow.Bamler.Regularity
