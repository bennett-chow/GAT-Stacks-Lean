/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Heat.Evolving.PointedForwardEquation
import RicciFlow.Geometry.Manifold.CountableBufferedClosedCover
import RicciFlow.Analysis.Parabolic.LocalCylinder.SmoothChartLimits
import RicciFlow.Pseudolocality.Compactness.PointedCoordinateBounds
import DifferentialGeometry.Geometry.Operator.Restriction

/-! # A closed-top smooth limit of actual forward kernel evolutions

Only local scalar bounds on compact cylinders are supplied. The actual Ricci
metrics, unchanged pointed maps, and same full kernels produce all coefficient,
ellipticity, smoothness and heat-equation inputs. Time is not reversed, and the
original terminal face remains in both convergence and the within-time equation.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.Schauder
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Parabolic.LocalCylinder
open RicciFlow.Geometry.Manifold RicciFlow.Geometry.Flow.Compactness RicciFlow.Geometry.Operator
open scoped Manifold ContDiff Topology BigOperators NNReal
namespace RicciFlow.Pseudolocality.Compactness
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
variable {X : PointedRiemannianSeq.{u, uE, uH} I}
  [∀ i, CompactSpace (X.obj i).M]
  {g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M} {T : ℝ} {hT : 0 < T}
private local instance (L : ClosedPointedFlowLimit X g T hT) (k : ℕ) :
    SigmaCompactSpace (L.domain k) := isSigmaCompact_iff_sigmaCompactSpace.mp
  (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I (L.domain k).isOpen)
private abbrev Ec := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
namespace ClosedPointedFlowLimit

/-- Local scalar bounds for the original compact-data evolutions give one
smooth relative limit through time zero, with the actual intrinsic heat law.
The data may be signed; nonnegative data produce a nonnegative limit. -/
theorem exists_compactDataEvolution_smooth_limit
    (L : ClosedPointedFlowLimit X g T hT)
    (hg : ∀ i, IsSolutionOn ({ base.metric := g i } :
      SolutionOn (I := I) (M := (X.obj i).M)
        (RealTimeInterval.closed (-T) 0 (by linarith))))
    (K : ∀ i, KernelFunction (X.obj i).M)
    (hK : ∀ i, IsEvolvingHeatKernel (g i) (-T) 0 (K i))
    (f : ∀ i, (X.obj i).M → ℝ) (hf : ∀ i, Continuous (f i))
    {s cut : ℝ} (hs : -T ≤ s) (hscut : s ≤ cut) (hcut : cut < 0)
    (hbound : ∀ c, cut < c → c < 0 → ∀ Q : Set L.space.M, IsCompact Q →
      ∃ C : ℝ≥0, ∀ᶠ n in atTop, ∀ t ∈ Icc c 0, ∀ x ∈ Q,
        |compactDataEvolution (g (L.subseq n)) (K (L.subseq n)) s
          (f (L.subseq n)) t (L.maps.map n x)| ≤ C) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × L.space.M → ℝ), StrictMono φ ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ v (Ioc cut 0 ×ˢ univ) ∧
      TendstoLocallyUniformlyOn
        (fun n z => compactDataEvolution (g (L.subseq (φ n))) (K (L.subseq (φ n))) s
          (f (L.subseq (φ n))) z.1 (L.maps.map (φ n) z.2))
        v atTop (Ioc cut 0 ×ˢ univ) ∧
      (∀ Q, Q ⊆ Ioc cut 0 ×ˢ univ → IsCompact Q → TendstoUniformlyOn
        (fun n z => compactDataEvolution (g (L.subseq (φ n))) (K (L.subseq (φ n))) s
          (f (L.subseq (φ n))) z.1 (L.maps.map (φ n) z.2)) v atTop Q) ∧
      (∀ c : OpenPartialHomeomorph (ℝ × L.space.M) (ℝ × Ec (E := E)),
        ContMDiffOn 𝓘(ℝ, ℝ × Ec (E := E)) (𝓘(ℝ, ℝ).prod I) ∞ c.symm c.target →
        MapCInfConvergenceOnCompacts (c.target ∩ c.symm ⁻¹' interior (Ioc cut 0 ×ˢ univ))
          (fun n z => compactDataEvolution (g (L.subseq (φ n))) (K (L.subseq (φ n))) s
            (f (L.subseq (φ n))) (c.symm z).1 (L.maps.map (φ n) (c.symm z).2))
          (fun z => v (c.symm z))) ∧
      ((∀ i x, 0 ≤ f i x) → ∀ z ∈ Ioc cut 0 ×ˢ univ, 0 ≤ v z) ∧
      (∀ t ∈ Ioc cut 0, ∀ x : L.space.M,
        HasDerivWithinAt (fun q => v (q, x))
          (laplacian (LeviCivita (L.flow t)) (L.flow t) (fun y => v (t, y)) x)
          (Icc cut 0) t) := by
  classical
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology L.space.M :=
    ChartedSpace.secondCountable_of_sigmaCompact H L.space.M
  have : Nonempty L.space.M := ⟨L.space.basepoint⟩
  obtain ⟨k, p, a₀, a, a₁, r, R, Rext, ht, hr, houter, hcover⟩ :=
    exists_countable_buffered_spacetime_cover_closed_top (I := I) L.domain L.covers hcut
  let S : Set (ℝ × L.space.M) := Ioc cut 0 ×ˢ univ
  let F := fun n (z : ℝ × L.space.M) => compactDataEvolution (g (L.subseq n))
    (K (L.subseq n)) s (f (L.subseq n)) z.1 (L.maps.map n z.2)
  let chart := fun i => openDomainSpacetimeChart I (L.domain (k i)) (p i)
  let center := fun i => toEuclidean (extChartAt I (p i) (p i))
  let U := fun i => (toEuclidean (E := E)).symm ⁻¹' (extChartAt I (p i)).target
  let A := fun i n t y => Matrix.of (fun j l => parabolicChartPrincipalCoefficient
    (L.localMetric (k i) n) (p i) j l (parabolicPoint t y))
  let Alim := fun i t y => Matrix.of (fun j l => parabolicChartPrincipalCoefficient
    (fun t => (L.flow t).restrictOpen (L.domain (k i))) (p i) j l (parabolicPoint t y))
  let B := fun i n t y => ∑ j, parabolicChartDriftCoefficient
    (L.localMetric (k i) n) (p i) j (parabolicPoint t y) •
      EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ j
  let Blim := fun i t y => ∑ j, parabolicChartDriftCoefficient
    (fun t => (L.flow t).restrictOpen (L.domain (k i))) (p i) j (parabolicPoint t y) •
      EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ j
  have ha (i : ℕ) : cut < a i := (ht i).1.trans (ht i).2.1
  have ha0 (i : ℕ) : a i < 0 := (ht i).2.2.1.trans (ht i).2.2.2
  have hTa (i : ℕ) : -T < a i := (hs.trans hscut).trans_lt (ha i)
  have hsa (i : ℕ) : s < a i := hscut.trans_lt (ha i)
  have hU (i : ℕ) : IsOpen (U i) :=
    (isOpen_extChartAt_target (p i)).preimage (toEuclidean (E := E)).symm.continuous
  have hball (i : ℕ) : Metric.closedBall (center i) (R i) ⊆ U i :=
    (Metric.closedBall_subset_closedBall (hr i).2.2.1.le).trans (houter i)
  have hsmall (i : ℕ) : Metric.ball (center i) (R i) ⊆ U i :=
    Metric.ball_subset_closedBall.trans (hball i)
  let Src := fun i n => ({ base.metric := L.localMetric (k i) n } :
    SolutionOn (I := I) (M := L.domain (k i))
      (RealTimeInterval.closed (-T) 0 (by linarith)))
  let Lim := fun i => ({ base.metric := fun t => (L.flow t).restrictOpen (L.domain (k i)) } :
    SolutionOn (I := I) (M := L.domain (k i))
      (RealTimeInterval.closed (-T) 0 (by linarith)))
  have hSrc (i n : ℕ) : IsSolutionOn (Src i n) := L.localMetric_isSolutionOn hg (k i) n
  have hLim (i : ℕ) : IsSolutionOn (Lim i) := L.restricted_isSolutionOn (k i)
  have hconv (i : ℕ) : ∀ Q : Set (L.domain (k i)), IsCompact Q → ∀ m : ℕ,
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc (a i) 0,
        metricDerivNormSupOn Q m ((Src i n).base.metric t) ((Lim i).base.metric t)
          (L.space.metric.restrictOpen (L.domain (k i))) < ε := by
    intro Q hQ m ε hε
    obtain ⟨N, hN⟩ := L.localMetric_converges (k i) Q hQ m hε
    exact ⟨N, fun n hn t ht => hN n hn t ⟨(hTa i).le.trans ht.1, ht.2⟩⟩
  have hcs (i n : ℕ) := contDiffOn_forward_euclidean_heat_coefficients_closed_window
    (Src i n) (hSrc i n) (hTa i) (ha0 i) rfl Subset.rfl (p i)
  have hls (i : ℕ) := contDiffOn_forward_euclidean_heat_coefficients_closed_window
    (Lim i) (hLim i) (hTa i) (ha0 i) rfl Subset.rfl (p i)
  have hj (i q m : ℕ) :=
    tendstoUniformlyOn_mixed_forward_euclidean_heat_coefficient_jets_closed_window
      (Src i) (hSrc i) (Lim i) (hLim i) (hTa i) (ha0 i) rfl Subset.rfl
      (L.space.metric.restrictOpen (L.domain (k i))) (hconv i) (p i)
      (isCompact_closedBall (center i) (R i)) (hball i) q m
  have hgeom (i : ℕ) : ∃ ell : ℝ, 0 < ell ∧ ∀ᶠ n in atTop,
      ∀ t ∈ Icc (a i) 0, ∀ y ∈ Metric.closedBall (center i) (R i),
        (A i n t y).IsHermitian ∧ ∀ z : Fin (Module.finrank ℝ E) → ℝ,
          ell * (∑ j, z j ^ 2) ≤ ∑ j, ∑ l, A i n t y j l * z j * z l := by
    let Q := (toEuclidean (E := E)).symm '' Metric.closedBall (center i) (R i)
    have hQ : IsCompact Q := (isCompact_closedBall (center i) (R i)).image
      (toEuclidean (E := E)).symm.continuous
    have hQt : Q ⊆ (extChartAt I (p i)).target := image_subset_iff.mpr (hball i)
    obtain ⟨ell, δ, hell, _, N, htail, _, hN⟩ :=
      L.exists_eventual_coordinate_bounds (k i) (p i) (hTa i) (ha0 i) hQ hQt
    refine ⟨ell, hell, ?_⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    intro t ht y hy
    have hh := hN n hn (htail.trans hn) t ht _ ⟨y, hy, rfl⟩
    simpa only [A, L.localMetric_eq_pullback (k i) n (htail.trans hn),
      parabolicChartPrincipalCoefficient, euclideanChartPoint, parabolicPoint_time,
      parabolicPoint_space, chartInvGramOnE_def] using ⟨hh.1, hh.2.1⟩
  have hscalar (i : ℕ) : ∃ C : ℝ≥0, ∀ᶠ n in atTop,
      ∀ t ∈ Icc (a i) 0, ∀ y ∈ Metric.closedBall (center i) (R i),
        |F n ((chart i).symm (t, y))| ≤ C := by
    let ψ : Ec (E := E) → L.space.M := fun y =>
      ((extChartAt I (p i)).symm ((toEuclidean (E := E)).symm y)).val
    have hψ : ContinuousOn ψ (Metric.closedBall (center i) (R i)) :=
      continuous_subtype_val.continuousOn.comp
        ((continuousOn_extChartAt_symm (p i)).comp
          (toEuclidean (E := E)).symm.continuous.continuousOn (hball i))
        (fun _ _ => mem_univ _)
    obtain ⟨C, hC⟩ := hbound (a i) (ha i) (ha0 i)
      (ψ '' Metric.closedBall (center i) (R i))
      ((isCompact_closedBall (center i) (R i)).image_of_continuousOn hψ)
    refine ⟨C, hC.mono ?_⟩
    intro n hn t ht y hy
    exact hn t ht (ψ y) ⟨y, hy, rfl⟩
  have hcover' : ∀ z ∈ S, ∃ i, z ∈ (chart i).source ∧
      chart i z ∈ Icc (a₁ i) 0 ×ˢ Metric.ball (center i) (r i) ∧
      (chart i).source ∩ chart i ⁻¹'
        (Icc (a₁ i) 0 ×ˢ Metric.ball (center i) (r i)) ∈ 𝓝[S] z := by
    intro z hz
    obtain ⟨i, hi, hc, hn⟩ := hcover z hz
    exact ⟨i, hi, ⟨Ioc_subset_Icc_self hc.1, hc.2⟩, hn⟩
  obtain ⟨φ, v, hφ, hvsmooth, hvlocal, hvcompact, hvpatch, hvcharts, hvpos⟩ :=
    exists_smooth_chart_parabolic_limit F S chart
      (fun i => openDomainSpacetimeChart_contMDiffOn _ (p i)) a a₁ (fun _ => 0) R r center
      (fun i => (ht i).2.2.1) (fun i => (ht i).2.2.2)
      (fun i => (hr i).1) (fun i => (hr i).2.1) U hU hball hcover'
      (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ)
      A Alim B Blim (fun _ _ _ _ => 0) (fun _ _ _ => 0)
      (by
        intro i
        filter_upwards [eventually_ge_atTop (L.tail (k i))] with n hn
        exact L.compactDataEvolution_local_chart_contDiffOn K hK f hf
          hs (hsa i) (ha0 i) le_rfl (k i) n hn (p i))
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
      (by
        intro i
        filter_upwards [eventually_ge_atTop (L.tail (k i))] with n hn
        intro t ht y hy
        simpa only [zero_mul] using! L.compactDataEvolution_local_chart_equation hg
          K hK f hf hs (hsa i) (ha0 i) le_rfl (k i) n hn (p i) t ht y (hsmall i hy))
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
    change 0 ≤ compactDataEvolution (g (L.subseq n)) (K (L.subseq n)) s
      (f (L.subseq n)) z.1 (L.maps.map n ((chart i).symm z).2)
    simp only [compactDataEvolution, ite_eq_right hst.ne']
    exact integral_nonneg fun y => mul_nonneg
      ((hK (L.subseq n)).positive s z.1 hs hst hz.1.2 _ y).le (hf0 _ y)
  · intro t htt x
    obtain ⟨i, hi, hc, _⟩ := hcover (t, x) ⟨htt, mem_univ x⟩
    let y := (chart i (t, x)).2
    let q : L.domain (k i) := (extChartAt I (p i)).symm ((toEuclidean (E := E)).symm y)
    have hqx : q.val = x := congrArg Prod.snd ((chart i).left_inv hi)
    have htc : t ∈ Ioc (a₁ i) 0 := hc.1
    have hy : y ∈ Metric.ball (center i) (r i) := hc.2
    have hyt : y ∈ (openDomainEuclideanChart I (L.domain (k i)) (p i)).target :=
      ((chart i).map_source hi).2
    rw [openDomainEuclideanChart_target] at hyt
    have hslice : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun z : L.space.M => v (t, z)) :=
      hvsmooth.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
        (fun z => ⟨htt, mem_univ z⟩)
    have hsloc : ContMDiff I 𝓘(ℝ, ℝ) ∞
        (fun z : L.domain (k i) => v (t, z.val)) := hslice.comp contMDiff_subtype_val
    have htime : ContDiffOn ℝ ∞ (fun s => v (s, q.val)) (Icc (a₁ i) 0) :=
      ((hvsmooth.mono (prod_mono (fun s hs =>
        ⟨((ha i).trans (ht i).2.2.1).trans_le hs.1, hs.2⟩) Subset.rfl)).comp
        (contMDiff_id.prodMk contMDiff_const).contMDiffOn
        (fun s hs => ⟨hs, mem_univ _⟩)).contDiffOn
    have hdt := (htime t (Ioc_subset_Icc_self htc)).differentiableWithinAt (by simp)
    have heq := (hvpatch i).2.2.2.2 t (Ioc_subset_Icc_self htc) y hy
    have hheat := hasDerivWithinAt_heat_on_larger_interval_of_cylinder_equation
      ((ha i).trans (ht i).2.2.1).le
      (fun s => (L.flow s).restrictOpen (L.domain (k i))) (fun _ _ => 0)
      (p i) (fun s (z : L.domain (k i)) => v (s, z.val)) (parabolicPoint t y)
      htc hsloc hdt hyt heq
    change HasDerivWithinAt (fun s => v (s, q.val))
      (laplacian (LeviCivita ((L.flow t).restrictOpen (L.domain (k i))))
        ((L.flow t).restrictOpen (L.domain (k i))) (fun z : L.domain (k i) => v (t, z.val)) q +
        0 * v (t, q.val)) (Icc cut 0) t at hheat
    rw [laplacian_restrictOpen _ _ _ hslice, hqx, zero_mul, add_zero] at hheat
    exact hheat

end ClosedPointedFlowLimit
end RicciFlow.Pseudolocality.Compactness
