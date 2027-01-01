/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Heat.Evolving.CommonDomainForwardEquation
import RicciFlow.Geometry.Manifold.CountableBufferedClosedCover
import RicciFlow.Analysis.Parabolic.LocalCylinder.SmoothChartLimits
import RicciFlow.Geometry.Flow.RicciFlow.Compactness.CoordinateEllipticity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.Defs
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction
import DifferentialGeometry.Geometry.Operator.Restriction

/-! # Closed-top forward compactness on an actual common domain

The given full-source maps and their actual pulled Ricci metrics produce the
coefficient and heat-equation inputs. Only scalar bounds on compact cylinders
are assumed. The common domain need not be complete. A single further analytic
subsequence retains the original kernels, sample measure and terminal face.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.Schauder
open RicciFlow.Analysis.Parabolic.LocalCylinder RicciFlow.Geometry.Manifold
open RicciFlow.Geometry.Flow.Compactness RicciFlow.Geometry.Operator
open scoped Manifold ContDiff Topology BigOperators NNReal

namespace RicciFlow.Analysis.Heat.Evolving

universe u uP uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
  PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.t2 PointedFlowData.sigmaCompact PointedFlowData.t2TangentBundle
variable {X : PointedFlowSeq.{u, uE, uH} I}
  [∀ i, CompactSpace (X.term i).M]
  {P : PointedRiemannianManifold.{uP, uE, uH} I} {nu : ℕ → ℕ}
private abbrev Ec := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- Actual common-domain metric convergence and local scalar bounds yield one
smooth limit of the original forward kernel evolutions. The terminal face is
retained in relative smoothness, compact convergence and the intrinsic
within-time heat law. The initial data may be signed. -/
theorem exists_compactDataEvolution_smooth_limit_of_common_domain_convergence
    {a₀ b₀ α b s cut : ℝ}
    (hcarrier : Icc α b ⊆ X.D.carrier) (hregular : Ioo α b ⊆ X.D.regular)
    (hb : b ≤ b₀) (hs : a₀ ≤ s) (hscut : s ≤ cut) (hαcut : α ≤ cut) (hcut : cut < b)
    (K : ∀ i, KernelFunction (X.term i).M)
    (hK : ∀ i, IsEvolvingHeatKernel (X.term i).S.family.metric a₀ b₀ (K i))
    (Psi : ∀ n, PartialDiffeomorph I I P.M (X.term (nu n)).M ∞)
    (hsource : ∀ n, (Psi n).source = univ)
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
    (f : ∀ i, (X.term i).M → ℝ) (hf : ∀ i, Continuous (f i))
    (hbound : ∀ c, cut < c → c < b → ∀ Q : Set P.M, IsCompact Q →
      ∃ C : ℝ≥0, ∀ᶠ n in atTop, ∀ t ∈ Icc c b, ∀ x ∈ Q,
        |compactDataEvolution (X.term (nu n)).S.family.metric (K (nu n)) s
          (f (nu n)) t (Psi n x)| ≤ C) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × P.M → ℝ), StrictMono φ ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ v (Ioc cut b ×ˢ univ) ∧
      TendstoLocallyUniformlyOn
        (fun n z => compactDataEvolution (X.term (nu (φ n))).S.family.metric
          (K (nu (φ n))) s (f (nu (φ n))) z.1 (Psi (φ n) z.2))
        v atTop (Ioc cut b ×ˢ univ) ∧
      (∀ Q, Q ⊆ Ioc cut b ×ˢ univ → IsCompact Q → TendstoUniformlyOn
        (fun n z => compactDataEvolution (X.term (nu (φ n))).S.family.metric
          (K (nu (φ n))) s (f (nu (φ n))) z.1 (Psi (φ n) z.2)) v atTop Q) ∧
      (∀ c : OpenPartialHomeomorph (ℝ × P.M) (ℝ × Ec (E := E)),
        ContMDiffOn 𝓘(ℝ, ℝ × Ec (E := E)) (𝓘(ℝ, ℝ).prod I) ∞ c.symm c.target →
        MapCInfConvergenceOnCompacts (c.target ∩ c.symm ⁻¹' interior (Ioc cut b ×ˢ univ))
          (fun n z => compactDataEvolution (X.term (nu (φ n))).S.family.metric
            (K (nu (φ n))) s (f (nu (φ n))) (c.symm z).1 (Psi (φ n) (c.symm z).2))
          (fun z => v (c.symm z))) ∧
      ((∀ i x, 0 ≤ f i x) → ∀ z ∈ Ioc cut b ×ˢ univ, 0 ≤ v z) ∧
      (∀ t ∈ Ioc cut b, ∀ x : P.M,
        HasDerivWithinAt (fun q => v (q, x))
          (laplacian (LeviCivita (G.base.metric t)) (G.base.metric t) (fun y => v (t, y)) x)
          (Icc cut b) t) := by
  classical
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology P.M := ChartedSpace.secondCountable_of_sigmaCompact H P.M
  have : Nonempty P.M := ⟨P.basepoint⟩
  let O : Opens P.M := ⊤
  let : SigmaCompactSpace O := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I O.isOpen)
  obtain ⟨_k, p, _a₁, a, a₂, r, R, _Rext, ht, hr, houter, hcover⟩ :=
    exists_countable_buffered_spacetime_cover_closed_top (I := I) (fun _ => O)
      (fun x => ⟨0, mem_univ x⟩) hcut
  let S : Set (ℝ × P.M) := Ioc cut b ×ˢ univ
  let F := fun n (z : ℝ × P.M) => compactDataEvolution
    (X.term (nu n)).S.family.metric (K (nu n)) s (f (nu n)) z.1 (Psi n z.2)
  let chart := fun i => openDomainSpacetimeChart I O (p i)
  let center := fun i => toEuclidean (extChartAt I (p i) (p i))
  let U := fun i => (toEuclidean (E := E)).symm ⁻¹' (extChartAt I (p i)).target
  let Ac := fun i n t y => Matrix.of (fun j l => parabolicChartPrincipalCoefficient
    (fun t => (A n t).restrictOpen O) (p i) j l (parabolicPoint t y))
  let Alim := fun i t y => Matrix.of (fun j l => parabolicChartPrincipalCoefficient
    (fun t => (G.base.metric t).restrictOpen O) (p i) j l (parabolicPoint t y))
  let Bc := fun i n t y => ∑ j, parabolicChartDriftCoefficient
    (fun t => (A n t).restrictOpen O) (p i) j (parabolicPoint t y) •
      EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ j
  let Blim := fun i t y => ∑ j, parabolicChartDriftCoefficient
    (fun t => (G.base.metric t).restrictOpen O) (p i) j (parabolicPoint t y) •
      EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ j
  have ha (i : ℕ) : cut < a i := (ht i).1.trans (ht i).2.1
  have hab (i : ℕ) : a i < b := (ht i).2.2.1.trans (ht i).2.2.2
  have hαa (i : ℕ) : α < a i := hαcut.trans_lt (ha i)
  have hsa (i : ℕ) : s < a i := hscut.trans_lt (ha i)
  have hU (i : ℕ) : IsOpen (U i) :=
    (isOpen_extChartAt_target (p i)).preimage (toEuclidean (E := E)).symm.continuous
  have hball (i : ℕ) : Metric.closedBall (center i) (R i) ⊆ U i :=
    (Metric.closedBall_subset_closedBall (hr i).2.2.1.le).trans (houter i)
  have hsmall (i : ℕ) : Metric.ball (center i) (R i) ⊆ U i :=
    Metric.ball_subset_closedBall.trans (hball i)
  let AP := fun n => ({ base.metric := A n } : SolutionOn (I := I) (M := P.M)
    (RealTimeInterval.closed α b (hαcut.trans hcut.le)))
  have hAP (n : ℕ) : IsSolutionOn (AP n) := by
    have hPsi : IsLocalDiffeomorph I I ∞ (Psi n : P.M → (X.term (nu n)).M) := fun x =>
      (Psi n).isLocalDiffeomorphAt I I ∞ (by rw [hsource]; trivial)
    have hm (t : ℝ) : A n t =
        localPullMetric ((X.term (nu n)).S.family.metric t) (Psi n) hPsi := by
      apply SmoothRiemannianMetric.ext_inner
      intro x v w
      exact (hA n t x v w).trans
        (localPullMetric_inner ((X.term (nu n)).S.family.metric t) (Psi n) hPsi x v w).symm
    have hp : IsSolutionOn (((X.term (nu n)).S.localPullback (Psi n) hPsi).timeRestrict
        (RealTimeInterval.closed α b (hαcut.trans hcut.le))) :=
      isSolutionOn_timeRestrict ((X.term (nu n)).isSolution.localPullback (Psi n) hPsi)
        hcarrier hregular
    exact hp.congr_metric (fun t _ => (hm t).symm)
  let Src := fun n => solutionOnRestrictOpen (AP n) O
  let Lim := solutionOnRestrictOpen G O
  have hSrc (n : ℕ) : IsSolutionOn (Src n) := isSolutionOn_restrictOpen _ (hAP n) O
  have hLim : IsSolutionOn Lim := isSolutionOn_restrictOpen G hG O
  have hc (i : ℕ) : ∀ Q : Set O, IsCompact Q → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc (a i) b,
        metricDerivNormSupOn Q m ((Src n).base.metric t) (Lim.base.metric t)
          (gref.restrictOpen O) < ε := by
    intro Q hQ m ε hε
    obtain ⟨N, hN⟩ := hconv (Subtype.val '' Q) (hQ.image continuous_subtype_val) m ε hε
    refine ⟨N, ?_⟩
    intro n hn t htt
    change metricDerivNormSupOn Q m ((A n t).restrictOpen O)
      ((G.base.metric t).restrictOpen O) (gref.restrictOpen O) < ε
    rw [metricDerivNormSupOn_restrictOpen]
    exact hN n hn t ⟨(hαa i).le.trans htt.1, htt.2⟩
  have hcs (i n : ℕ) := contDiffOn_forward_euclidean_heat_coefficients_closed_window
    (Src n) (hSrc n) (hαa i) (hab i) rfl Subset.rfl (p i)
  have hls (i : ℕ) := contDiffOn_forward_euclidean_heat_coefficients_closed_window
    Lim hLim (hαa i) (hab i) rfl Subset.rfl (p i)
  have hj (i q m : ℕ) :=
    tendstoUniformlyOn_mixed_forward_euclidean_heat_coefficient_jets_closed_window
      Src hSrc Lim hLim (hαa i) (hab i) rfl Subset.rfl
      (gref.restrictOpen O) (hc i) (p i)
      (isCompact_closedBall (center i) (R i)) (hball i) q m
  have hgeom (i : ℕ) : ∃ ell : ℝ, 0 < ell ∧ ∀ᶠ n in atTop,
      ∀ t ∈ Icc (a i) b, ∀ y ∈ Metric.closedBall (center i) (R i),
        (Ac i n t y).IsHermitian ∧ ∀ z : Fin (Module.finrank ℝ E) → ℝ,
          ell * (∑ j, z j ^ 2) ≤ ∑ j, ∑ l, Ac i n t y j l * z j * z l := by
    let Q := (toEuclidean (E := E)).symm '' Metric.closedBall (center i) (R i)
    have hQ : IsCompact Q := (isCompact_closedBall (center i) (R i)).image
      (toEuclidean (E := E)).symm.continuous
    have hQt : Q ⊆ (extChartAt I (p i)).target := image_subset_iff.mpr (hball i)
    obtain ⟨hsymm, ell, hell, he⟩ := exists_eventual_chart_ellipticity_closed_window
      Lim hLim (hαa i) (hab i) Subset.rfl Subset.rfl (fun n t => (A n t).restrictOpen O)
      (gref.restrictOpen O) (hc i) (p i) hQ hQt
    refine ⟨ell, hell, he.mono ?_⟩
    intro n hn t htt y hy
    have hh := hn t htt _ ⟨y, hy, rfl⟩
    have hs' := hsymm n t htt _ ⟨y, hy, rfl⟩
    simpa only [Ac, parabolicChartPrincipalCoefficient, euclideanChartPoint,
      parabolicPoint_time, parabolicPoint_space, chartInvGramOnE_def] using ⟨hs', hh⟩
  have hjoint (i n : ℕ) : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × O => F n (z.1, z.2.val)) (Icc (a i) b ×ˢ univ) := by
    have hu := compactDataEvolution_common_domain_contMDiffOn
      (X.term (nu n)).S.family.metric (K (nu n)) (hK (nu n)) (Psi n) (hsource n)
      (f (nu n)) (hf (nu n)) hs (hsa i) (hab i) hb
    exact hu.comp (contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)).contMDiffOn
      (fun z hz => ⟨hz.1, mem_univ _⟩)
  have hchartSmooth (i n : ℕ) := contDiffOn_parabolicEuclideanChartRepresentation
    (fun t (x : O) => F n (t, x.val)) (Icc (a i) b) (p i) (hjoint i n)
  have hchartEquation (i n : ℕ) : ∀ t ∈ Icc (a i) b, ∀ y ∈ U i,
      cylinderOperator (a i) b (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ)
        (Ac i n) (Bc i n) (fun t y => F n ((chart i).symm (t, y))) t y = 0 := by
    intro t htt y hy
    let q : O := euclideanChartPoint (I := I) (p i) (parabolicPoint t y)
    have hu := compactDataEvolution_common_domain_contMDiffOn
      (X.term (nu n)).S.family.metric (K (nu n)) (hK (nu n)) (Psi n) (hsource n)
      (f (nu n)) (hf (nu n)) hs (hsa i) (hab i) hb
    have hslice : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x : P.M => F n (t, x)) :=
      hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
        (fun x => ⟨htt, mem_univ x⟩)
    have ht := compactDataEvolution_common_domain_heat_equation
      (X.term (nu n)).S (X.term (nu n)).isSolution hcarrier hregular
      (hαa i) (hab i) le_rfl hb (K (nu n)) (hK (nu n)) (Psi n) (hsource n)
      (A n) (hA n) (f (nu n)) (hf (nu n)) hs (hsa i) htt q.val
    change HasDerivWithinAt (fun t => F n (t, q.val))
      (laplacian (LeviCivita (A n t)) (A n t) (fun x => F n (t, x)) q.val)
      (Icc (a i) b) t at ht
    rw [← laplacian_restrictOpen (A n t) O (fun x => F n (t, x)) hslice q] at ht
    have hid := cylinderOperator_euclideanChart_eq_intrinsic (a i) b
      (fun t => (A n t).restrictOpen O) (p i) (fun t (x : O) => F n (t, x.val))
      (parabolicPoint t y) (hslice.comp contMDiff_subtype_val) hy
    change cylinderOperator (a i) b _ (Ac i n) (Bc i n)
      (fun t y => F n ((chart i).symm (t, y))) t y = _ at hid
    rw [hid]
    exact sub_eq_zero.mpr (ht.derivWithin (uniqueDiffOn_Icc (hab i) t htt))
  have hscalar (i : ℕ) : ∃ C : ℝ≥0, ∀ᶠ n in atTop,
      ∀ t ∈ Icc (a i) b, ∀ y ∈ Metric.closedBall (center i) (R i),
        |F n ((chart i).symm (t, y))| ≤ C := by
    let ψ : Ec (E := E) → P.M := fun y =>
      ((extChartAt I (p i)).symm ((toEuclidean (E := E)).symm y)).val
    have hψ : ContinuousOn ψ (Metric.closedBall (center i) (R i)) :=
      continuous_subtype_val.continuousOn.comp
        ((continuousOn_extChartAt_symm (p i)).comp
          (toEuclidean (E := E)).symm.continuous.continuousOn (hball i))
        (fun _ _ => mem_univ _)
    obtain ⟨C, hC⟩ := hbound (a i) (ha i) (hab i)
      (ψ '' Metric.closedBall (center i) (R i))
      ((isCompact_closedBall (center i) (R i)).image_of_continuousOn hψ)
    refine ⟨C, hC.mono ?_⟩
    intro n hn t ht y hy
    exact hn t ht (ψ y) ⟨y, hy, rfl⟩
  have hcover' : ∀ z ∈ S, ∃ i, z ∈ (chart i).source ∧
      chart i z ∈ Icc (a₂ i) b ×ˢ Metric.ball (center i) (r i) ∧
      (chart i).source ∩ chart i ⁻¹'
        (Icc (a₂ i) b ×ˢ Metric.ball (center i) (r i)) ∈ 𝓝[S] z := by
    intro z hz
    obtain ⟨i, hi, hc, hn⟩ := hcover z hz
    exact ⟨i, hi, ⟨Ioc_subset_Icc_self hc.1, hc.2⟩, hn⟩
  obtain ⟨φ, v, hφ, hvsmooth, hvlocal, hvcompact, hvpatch, hvcharts, hvpos⟩ :=
    exists_smooth_chart_parabolic_limit F S chart
      (fun i => openDomainSpacetimeChart_contMDiffOn _ (p i)) a a₂ (fun _ => b) R r center
      (fun i => (ht i).2.2.1) (fun i => (ht i).2.2.2)
      (fun i => (hr i).1) (fun i => (hr i).2.1) U hU hball hcover'
      (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ)
      Ac Alim Bc Blim (fun _ _ _ _ => 0) (fun _ _ _ => 0)
      (fun i => Eventually.of_forall fun n => hchartSmooth i n)
      (fun i => Eventually.of_forall fun n j l =>
        ((hcs i n).1 j l).mono (prod_mono_right (hsmall i)))
      (fun i => Eventually.of_forall fun n =>
        (hcs i n).2.mono (prod_mono_right (hsmall i)))
      (fun _ => Eventually.of_forall fun _ => contDiffOn_const)
      (by
        intro i
        obtain ⟨ell, hell, he⟩ := hgeom i
        exact he.mono fun n hn t ht y hy => (hn t ht y (Metric.ball_subset_closedBall hy)).1)
      (by
        intro i
        obtain ⟨ell, hell, he⟩ := hgeom i
        exact ⟨ell, hell, he.mono fun n hn t ht y hy =>
          (hn t ht y (Metric.ball_subset_closedBall hy)).2⟩)
      hscalar
      (fun i => Eventually.of_forall fun n t ht y hy => by
        simpa only [zero_mul] using hchartEquation i n t ht y (hsmall i hy))
      (fun i j l => (hls i).1 j l) (fun i j l q m => (hj i q m).1 j l)
      (fun i => (hls i).2) (fun i q m => (hj i q m).2)
      (fun _ => contDiffOn_const) (by
        intro i q m
        apply Metric.tendstoUniformlyOn_iff.mpr
        intro ε hε
        exact Eventually.of_forall fun n z hz => by simpa only [dist_self] using hε)
  refine ⟨φ, v, hφ, hvsmooth, hvlocal, hvcompact, hvcharts, ?_, ?_⟩
  · intro hf0
    apply hvpos
    intro i
    apply Eventually.of_forall
    intro n z hz
    have hst : s < z.1 := (hsa i).trans_le ((ht i).2.2.1.le.trans hz.1.1)
    change 0 ≤ compactDataEvolution (X.term (nu n)).S.family.metric (K (nu n)) s
      (f (nu n)) z.1 (Psi n ((chart i).symm z).2)
    simp only [compactDataEvolution, ite_eq_right hst.ne']
    exact integral_nonneg fun y => mul_nonneg
      ((hK (nu n)).positive s z.1 hs hst (hz.1.2.trans hb) _ y).le (hf0 _ y)
  · intro t htt x
    obtain ⟨i, hi, hc, _⟩ := hcover (t, x) ⟨htt, mem_univ x⟩
    let y := (chart i (t, x)).2
    let q : O := (extChartAt I (p i)).symm ((toEuclidean (E := E)).symm y)
    have hqx : q.val = x := congrArg Prod.snd ((chart i).left_inv hi)
    have htc : t ∈ Ioc (a₂ i) b := hc.1
    have hy : y ∈ Metric.ball (center i) (r i) := hc.2
    have hyt : y ∈ (openDomainEuclideanChart I O (p i)).target :=
      ((chart i).map_source hi).2
    rw [openDomainEuclideanChart_target] at hyt
    have hslice : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun z : P.M => v (t, z)) :=
      hvsmooth.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
        (fun z => ⟨htt, mem_univ z⟩)
    have hsloc : ContMDiff I 𝓘(ℝ, ℝ) ∞
        (fun z : O => v (t, z.val)) := hslice.comp contMDiff_subtype_val
    have htime : ContDiffOn ℝ ∞ (fun s => v (s, q.val)) (Icc (a₂ i) b) :=
      ((hvsmooth.mono (prod_mono (fun s hs =>
        ⟨((ha i).trans (ht i).2.2.1).trans_le hs.1, hs.2⟩) Subset.rfl)).comp
        (contMDiff_id.prodMk contMDiff_const).contMDiffOn
        (fun s hs => ⟨hs, mem_univ _⟩)).contDiffOn
    have hdt := (htime t (Ioc_subset_Icc_self htc)).differentiableWithinAt (by simp)
    have heq := (hvpatch i).2.2.2.2 t (Ioc_subset_Icc_self htc) y hy
    have hheat := hasDerivWithinAt_heat_on_larger_interval_of_cylinder_equation
      ((ha i).trans (ht i).2.2.1).le
      (fun s => (G.base.metric s).restrictOpen O) (fun _ _ => 0)
      (p i) (fun s (z : O) => v (s, z.val)) (parabolicPoint t y)
      htc hsloc hdt hyt heq
    change HasDerivWithinAt (fun s => v (s, q.val))
      (laplacian (LeviCivita ((G.base.metric t).restrictOpen O))
        ((G.base.metric t).restrictOpen O) (fun z : O => v (t, z.val)) q +
        0 * v (t, q.val)) (Icc cut b) t at hheat
    rw [laplacian_restrictOpen _ _ _ hslice, hqx, zero_mul, add_zero] at hheat
    exact hheat

end RicciFlow.Analysis.Heat.Evolving
