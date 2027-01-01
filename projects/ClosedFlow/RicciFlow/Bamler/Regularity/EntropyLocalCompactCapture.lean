/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Bamler.Volume.AllCenterNoncollapse
import RicciFlow.Geometry.Compactness.Pointed.LocalMetricCompactCapture
import DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius.Local
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.LocalTerminalConvergence
import RicciFlow.Geometry.Flow.RicciFlow.Shi.BufferedTerminalBall
import DifferentialGeometry.Geometry.Metric.Distance.MetricLocality

/-!
# Entropy-driven local flow extraction with compact capture

The original kernel entropy and actual curvature cylinder produce all-center
volume, injectivity and curvature jets. Nested terminal extraction retains
an outer convergence domain containing the compact closure of an inner domain.
The same maps capture the prescribed terminal ball inside that fixed compact
core. One composed subsequence carries both metric and flow convergence.

No limit, capture, volume, injectivity or derivative bound is a premise.
This is Section10 support, not an original-reference entropy propagation or
curvature-continuation theorem. Connected-component restriction is separate.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open scoped Manifold ContDiff Topology ENNReal

universe u uE
namespace RicciFlow.Bamler.Regularity
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

/-- Original-reference entropy and a closed curvature cylinder produce a
nested local flow limit on any strictly buffered time slab, with any prescribed
capture and outer image radii strictly inside the curvature radius. The same
single subsequence and fixed compact inverse core carry every conclusion. -/
theorem
  exists_buffered_local_flow_limit_with_compact_capture_of_curvature_and_pointedNashEntropy
    (X : PointedRiemannianSeq.{u, uE, uE} 𝓘(ℝ, E)) {D : RealTimeInterval}
    (S : ∀ j : ℕ, SolutionOn (I := 𝓘(ℝ, E)) (M := (X.obj j).M) D)
    (hS : ∀ j, IsSolutionOn (S j))
    (hcompact : ∀ j, CompactSpace (X.obj j).M)
    (hconn : ∀ j, ConnectedSpace (X.obj j).M)
    {a b s α t τ Rout Rmid r C Y : ℝ}
    (K : ∀ j, KernelFunction (X.obj j).M)
    (hK : ∀ j, letI : CompactSpace (X.obj j).M := hcompact j;
      IsEvolvingHeatKernel (S j).family.metric a b (K j))
    (hg : ∀ j, MetricFamilyLocallySmoothOn (S j).family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hsα : s < α) (hαt : α < t) (htb : t ≤ b)
    (hτ : 0 < τ) (hpast : a ≤ t - τ)
    (hr : 0 ≤ r) (hrR : r < Rmid) (hmidR : Rmid < Rout) (hC : 0 < C)
    (hterminal : ∀ j, (S j).base.metric t = (X.obj j).metric)
    (hcurv : ∀ᶠ j in atTop, ∀ v ∈ Icc s t,
      ∀ x ∈ riemannianClosedBallOf (X.obj j).metric (X.obj j).basepoint Rout,
        curvDerivNormSq 0 ((S j).base.metric v) x ≤ C ^ 2)
    (hN : ∀ᶠ j in atTop,
      letI : CompactSpace (X.obj j).M := hcompact j;
      -Y ≤ pointedNashEntropy (S j).family.metric (K j) (t - τ) t (X.obj j).basepoint) :
    ∃ nu : ℕ → ℕ, StrictMono nu ∧
      ∃ Q : Type uE, ∃ top : TopologicalSpace Q, letI := top
      ∃ charts : ChartedSpace E Q, letI := charts
      ∃ hman : IsManifold 𝓘(ℝ, E) ∞ Q, letI := hman
      ∃ hT2 : T2Space Q, letI := hT2
      ∃ hSecond : SecondCountableTopology Q, letI := hSecond
      ∃ (gQ : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
        (V U : TopologicalSpace.Opens Q) (q : Q)
        (Phi : ∀ n, PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) Q (X.obj (nu n)).M ∞)
        (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) U)
        (L : ℕ → SolutionOn (I := 𝓘(ℝ, E)) (M := U) D)
        (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) U),
        IsCompact (closure (V : Set Q)) ∧ IsCompact (closure (U : Set Q)) ∧
        closure (V : Set Q) ⊆ U ∧ q ∈ V ∧
        (∀ n, closure (U : Set Q) ⊆ (Phi n).source) ∧
        (∀ n, Phi n q = (X.obj (nu n)).basepoint) ∧
        (∀ n, riemannianClosedBallOf ((S (nu n)).base.metric t)
          (X.obj (nu n)).basepoint r ⊆ (Phi n) '' (V : Set Q)) ∧
        (∀ n, (Phi n) '' closure (U : Set Q) ⊆
          riemannianBallOf ((S (nu n)).base.metric t) (X.obj (nu n)).basepoint (Rmid)) ∧
        (∀ n (x : U) (v w : TangentSpace 𝓘(ℝ, E) x),
          (G n).inner x v w = ((S (nu n)).base.metric t).inner (Phi n x)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Phi n) (x : Q) v)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Phi n) (x : Q) w)) ∧
        MetricCInfConvergenceOnCompacts G (gQ.restrictOpen U) (gQ.restrictOpen U) ∧
        (∀ n, IsSolutionOn (L n)) ∧
        (∀ n v (x : U) (z w : TangentSpace 𝓘(ℝ, E) x),
          ((L n).base.metric v).inner x z w = ((S (nu n)).base.metric v).inner (Phi n x)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Phi n) (x : Q) z)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Phi n) (x : Q) w)) ∧
        (∀ n, (L n).base.metric t = G n) ∧ g t = gQ.restrictOpen U ∧
        IsSolutionOn ({ base.metric := g } : SolutionOn (I := 𝓘(ℝ, E)) (M := U)
          (RealTimeInterval.closed α t (by linarith))) ∧
        (∀ K : Set U, IsCompact K → ∀ m : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
          ∃ N : ℕ, ∀ n ≥ N, ∀ v ∈ Icc α t,
            metricDerivNormSupOn K m ((L n).base.metric v) (g v)
              (gQ.restrictOpen U) < epsilon) ∧
        IsCompact ((Subtype.val : U → Q) ⁻¹' closure (V : Set Q)) ∧
        ((Subtype.val : U → Q) ⁻¹' closure (V : Set Q)).Nonempty ∧
        ∀ n, ∀ y ∈ riemannianClosedBallOf ((S (nu n)).base.metric t)
            (X.obj (nu n)).basepoint r,
          y ∈ (Phi n).target ∧ (Phi n).symm y ∈ closure (V : Set Q) ∧
            Phi n ((Phi n).symm y) = y := by
  have hst : s < t := hsα.trans hαt
  let n := Module.finrank ℝ E
  let d : ℝ := ((n : ℝ) + 1) ^ 2 * (C + 1)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hunit : 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith only [hn0, sq_nonneg (n : ℝ)]
  have hnd : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith only [hn0]
  have hd : 0 < d := by dsimp only [d]; positivity
  have hd1 : 1 ≤ d := by
    calc
      1 = 1 * 1 := by ring
      _ ≤ ((n : ℝ) + 1) ^ 2 * (C + 1) :=
        mul_le_mul hunit (by linarith only [hC]) zero_le_one (sq_nonneg _)
  have hCd : C ≤ d := calc
    _ ≤ C + 1 := by linarith
    _ = 1 * (C + 1) := by ring
    _ ≤ d := mul_le_mul_of_nonneg_right hunit (by positivity)
  have hnCd : (n : ℝ) ^ 2 * C ≤ d := calc
    _ ≤ ((n : ℝ) + 1) ^ 2 * C := mul_le_mul_of_nonneg_right hnd hC.le
    _ ≤ d := mul_le_mul_of_nonneg_left (by linarith : C ≤ C + 1) (sq_nonneg _)
  let q₀ := min (Real.sqrt τ / 2) (min ((Rmid - r) / 2) (1 / d))
  have hq₀ : 0 < q₀ := by
    dsimp only [q₀]
    exact lt_min (half_pos (Real.sqrt_pos.mpr hτ))
      (lt_min (half_pos (sub_pos.mpr hrR)) (one_div_pos.mpr hd))
  have hqsmall : q₀ ≤ Real.sqrt τ / 2 := min_le_left _ _
  have hqgap : q₀ ≤ (Rmid - r) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hqd : q₀ ≤ 1 / d := (min_le_right _ _).trans (min_le_right _ _)
  have hqone : q₀ ≤ 1 := hqd.trans ((div_le_one hd).mpr hd1)
  have hqmul : q₀ * d ≤ 1 := (le_div_iff₀ hd).mp hqd
  have hqsq : q₀ ^ 2 ≤ q₀ := by nlinarith only [hq₀, hqone]
  have hcap : (n : ℝ) ^ 2 * C * q₀ ^ 2 ≤ 1 := calc
    _ ≤ d * q₀ ^ 2 := mul_le_mul_of_nonneg_right hnCd (sq_nonneg _)
    _ ≤ d * q₀ := mul_le_mul_of_nonneg_left hqsq hd.le
    _ = q₀ * d := mul_comm _ _
    _ ≤ 1 := hqmul
  have hqC : q₀ ^ 2 * C ≤ 1 := calc
    _ ≤ q₀ ^ 2 * d := mul_le_mul_of_nonneg_left hCd (sq_nonneg _)
    _ ≤ q₀ * d := mul_le_mul_of_nonneg_right hqsq hd.le
    _ ≤ 1 := hqmul
  have hac : q₀ ^ 4 * C ^ 2 ≤ 1 := by
    have hh := mul_le_mul hqC hqC (mul_nonneg (sq_nonneg _) hC.le) zero_le_one
    nlinarith only [hh]
  have hmargin : r + q₀ ≤ Rmid := by linarith only [hqgap, hrR]
  let κ := allCenterNoncollapseConstant n Y r τ
  have hκ : 0 < κ := allCenterNoncollapseConstant_pos n Y r τ
  have hvol : ∀ᶠ j in atTop, ∀ x ∈ riemannianClosedBallOf
      (X.obj j).metric (X.obj j).basepoint r,
      ENNReal.ofReal (κ * q₀ ^ n) ≤ riemannianVolumeMeasure 𝓘(ℝ, E) (X.obj j).M
        (X.obj j).metric (riemannianBallOf (X.obj j).metric x q₀) := by
    filter_upwards [hcurv, hN] with j hjcurv hjN
    let : CompactSpace (X.obj j).M := hcompact j
    let : ConnectedSpace (X.obj j).M := hconn j
    let : MeasurableSpace (X.obj j).M := borel (X.obj j).M
    let : BorelSpace (X.obj j).M := ⟨rfl⟩
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) (X.obj j).M (X.obj j).metric
    let : IsFiniteMeasure μ :=
      riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (X.obj j).metric
    have hterminalCurv : ∀ y ∈ riemannianBallOf ((S j).family.metric t)
        (X.obj j).basepoint (r + q₀), curvDerivNorm 0 ((S j).family.metric t) y ≤ C := by
      intro y hy
      have hyR : y ∈ riemannianClosedBallOf (X.obj j).metric (X.obj j).basepoint Rout := by
        change y ∈ riemannianBallOf ((S j).base.metric t)
          (X.obj j).basepoint (r + q₀) at hy
        rw [hterminal] at hy
        exact hy.le.trans (ENNReal.ofReal_le_ofReal (by linarith only [hmargin, hmidR]))
      exact Real.sqrt_le_iff.mpr ⟨hC.le, hjcurv t ⟨hst.le, le_rfl⟩ y hyR⟩
    intro x hx
    have hxS : x ∈ riemannianClosedBallOf ((S j).family.metric t)
        (X.obj j).basepoint r := by simpa only [SolutionOn.family_metric, hterminal] using hx
    have hv := volume_ball_ge_of_basepoint_entropy_and_curvature (S j) (hS j)
      (hK j) (hg j) hflow hcarrier hτ hr hq₀ hqsmall hC.le hcap hpast htb
      (NeZero.pos _) (X.obj j).basepoint hjN hterminalCurv x hxS q₀ hq₀ le_rfl
    apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mpr
    simpa only [κ, n, μ, Measure.real, sliceVolume, SolutionOn.family_metric,
      hterminal] using hv
  have hcomplete : SeqMetricComplete X := by
    constructor
    intro j
    let : CompactSpace (X.obj j).M := hcompact j
    unfold MetricComplete
    infer_instance
  obtain ⟨iota, hiota, hinjectivity⟩ :=
    Perelman.CanonicalNeighborhood.FiniteHorn.local_metric_injectivity
      (I := 𝓘(ℝ, E)) hκ
  have hinj : ∀ᶠ j in atTop, ∀ x : (X.obj j).M,
      riemannianEDistOf (X.obj j).metric (X.obj j).basepoint x ≤ ENNReal.ofReal r →
        HasInjRadiusAt (X.obj j) x (iota * q₀) := by
    filter_upwards [hcurv, hvol] with j hjcurv hjvol
    intro x hx
    let : CompactSpace (X.obj j).M := hcompact j
    have hcontrol : ∀ y ∈ riemannianBallOf (X.obj j).metric x q₀,
        q₀ ^ 4 * Tensor0SBundle.normSq0S (X.obj j).metric y 4
          (metricRm04At (X.obj j).metric y) ≤ 1 := by
      intro y hy
      have hyR : y ∈ riemannianClosedBallOf (X.obj j).metric (X.obj j).basepoint Rout :=
        riemannianClosedBallOf_subset_of_add_radius_le (X.obj j).metric
          hr hq₀.le (hmargin.trans hmidR.le) hx
          (show riemannianEDistOf (X.obj j).metric x y ≤ ENNReal.ofReal q₀ from
            le_of_lt hy)
      have hsq := hjcurv t ⟨hst.le, le_rfl⟩ y hyR
      rw [hterminal j] at hsq
      change Tensor0SBundle.normSq0S (X.obj j).metric y 4
        (metricRm04At (X.obj j).metric y) ≤ C ^ 2 at hsq
      exact (mul_le_mul_of_nonneg_left hsq (pow_nonneg hq₀.le 4)).trans hac
    exact hasInjRadiusAt_of_expMap_injOn (X.obj j) x (mul_pos hiota hq₀)
      (hinjectivity (X.obj j).M (X.obj j).metric
        (RiemannianMetricComplete.of_compact _) x q₀ hq₀ hcontrol (hjvol x hx))
  have hslab : Icc s t ⊆ D.carrier := (Icc_subset_Icc has htb).trans hcarrier
  have hregular : Ioo s t ⊆ D.regular := (Ioo_subset_Ioo has htb).trans hflow
  have hflowJets : ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ j in atTop,
      ∀ v ∈ Icc α t, ∀ x ∈ riemannianClosedBallOf
        (X.obj j).metric (X.obj j).basepoint (Rmid),
          curvDerivNorm m ((S j).base.metric v) x ≤ B := by
    intro m
    refine ⟨shiBufferedTerminalBound (Module.finrank ℝ E) m C (t - s) (α - s)
      (Rout - Rmid), shiBufferedTerminalBound_nonneg _ _ hC.le, ?_⟩
    filter_upwards [hcurv] with j hjcurv
    let : CompactSpace (X.obj j).M := hcompact j
    have hcurvS : ∀ v ∈ Icc s t, ∀ x ∈ riemannianClosedBallOf
        ((S j).base.metric t) (X.obj j).basepoint Rout,
        curvDerivNormSq 0 ((S j).base.metric v) x ≤ C ^ 2 := by
      simpa only [hterminal] using hjcurv
    have hh := shi_curvDerivNorm_on_buffered_terminal_ball (S j) (hS j)
      hsα hαt.le hC (hr.trans hrR.le) hmidR hslab hregular
      (X.obj j).basepoint hcurvS m
    simpa only [hterminal] using hh
  have hjets : ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ j in atTop,
      HasLocalCurvDerivBound (X.obj j) (X.obj j).basepoint (Rmid) m B := by
    intro m
    obtain ⟨B, hB, hb⟩ := hflowJets m
    refine ⟨B, hB, hb.mono ?_⟩
    intro j hj x hx
    have hh := hj t ⟨hαt.le, le_rfl⟩ x hx
    rwa [hterminal j] at hh
  obtain ⟨phi, hphi, Q, top, charts, hman, hT2, hSecond, gQ, V, U, q, Phi, G,
    hV, hU, hVU, hq, hsource, hbase, hcapture, hupper, hG, hconv⟩ :=
    exists_nested_pointed_metric_convergence_of_local_curvature_injectivity
      X hcomplete hconn hr hrR (mul_pos hiota hq₀) hjets hinj
  let _ := top
  let _ := charts
  let _ := hman
  let _ := hT2
  let _ := hSecond
  let _ : LocallyCompactSpace Q := ChartedSpace.locallyCompactSpace E Q
  let _ : SigmaCompactSpace Q := sigmaCompactSpace_of_locallyCompact_secondCountable
  have hsourceU (j : ℕ) : (U : Set Q) ⊆ (Phi j).source :=
    subset_closure.trans (hsource j)
  have hterminalMetric (j : ℕ) (x : U) (v w : TangentSpace 𝓘(ℝ, E) x) :
      (G j).inner x v w = ((S (phi j)).base.metric t).inner (Phi j x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Phi j) (x : Q) v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Phi j) (x : Q) w) := by
    rw [hterminal]
    exact hG j x v w
  have hlocalJets : ∀ K : Set U, IsCompact K → ∀ m : ℕ,
      ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ j in atTop, ∀ v ∈ Icc α t, ∀ x ∈ K,
        curvDerivNorm m ((S (phi j)).base.metric v) (Phi j x) ≤ B := by
    intro K _ m
    obtain ⟨B, hB, hb⟩ := hflowJets m
    refine ⟨B, hB, (hphi.tendsto_atTop.eventually hb).mono ?_⟩
    intro j hj v hv x _
    have hball : riemannianEDistOf (X.obj (phi j)).metric
        (X.obj (phi j)).basepoint (Phi j x) < ENNReal.ofReal (Rmid) :=
      hupper j ⟨x, subset_closure x.property, rfl⟩
    exact hj v hv (Phi j x) (le_of_lt hball)
  have hbufferedSlab : Icc α t ⊆ D.carrier :=
    (Icc_subset_Icc hsα.le le_rfl).trans hslab
  have hbufferedRegular : Ico α t ⊆ D.regular := by
    intro v hv
    exact hregular ⟨hsα.trans_le hv.1, hv.2⟩
  obtain ⟨L, hL, hmetricL, hterminalL, _, _, rho, hrho, g, hgt, hsol, hlimit⟩ :=
    exists_local_flow_subsequence_of_terminal_metric_convergence (X.subseq phi)
      (fun j => S (phi j)) (fun j => hS (phi j)) U Phi hsourceU G
      (gQ.restrictOpen U) hαt hbufferedSlab hbufferedRegular
      hterminalMetric hconv hlocalJets
  have hcore := fun j => (Phi j).compact_core_of_nested_image_capture V U hV hVU
    (hsourceU j) (hcapture j)
  refine ⟨phi ∘ rho, hphi.comp hrho, Q, top, charts, hman, hT2, hSecond,
    gQ, V, U, q, (fun j => Phi (rho j)), (fun j => G (rho j)),
    (fun j => L (rho j)), g, hV, hU, hVU, hq,
    (fun j => hsource (rho j)), (fun j => hbase (rho j)), ?_, ?_,
    (fun j => hterminalMetric (rho j)), hconv.comp_subseq hrho,
    (fun j => hL (rho j)), (fun j => hmetricL (rho j)),
    (fun j => hterminalL (rho j)), hgt, hsol, hlimit, (hcore 0).1, ?_, ?_⟩
  · intro j
    rw [hterminal]
    exact hcapture (rho j)
  · intro j
    rw [hterminal]
    exact hupper (rho j)
  · exact ⟨⟨q, hVU (subset_closure hq)⟩, subset_closure hq⟩
  · intro j y hy
    rw [hterminal] at hy
    exact (hcore (rho j)).2 y hy


/-- Actual original-reference entropy and a larger closed curvature cylinder
produce a nested local flow limit with a fixed nonempty compact inverse core.
The single final index is the composition of the terminal metric subsequence
and the local flow subsequence; every displayed map and tensor uses it. -/
theorem
  exists_local_flow_limit_with_compact_capture_of_curvature_bound_and_pointedNashEntropy_lower_bound
    (X : PointedRiemannianSeq.{u, uE, uE} 𝓘(ℝ, E)) {D : RealTimeInterval}
    (S : ∀ j : ℕ, SolutionOn (I := 𝓘(ℝ, E)) (M := (X.obj j).M) D)
    (hS : ∀ j, IsSolutionOn (S j))
    (hcompact : ∀ j, CompactSpace (X.obj j).M)
    (hconn : ∀ j, ConnectedSpace (X.obj j).M)
    {a b s t τ R r C Y : ℝ}
    (K : ∀ j, KernelFunction (X.obj j).M)
    (hK : ∀ j, letI : CompactSpace (X.obj j).M := hcompact j;
      IsEvolvingHeatKernel (S j).family.metric a b (K j))
    (hg : ∀ j, MetricFamilyLocallySmoothOn (S j).family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hτ : 0 < τ) (hpast : a ≤ t - τ)
    (hr : 0 ≤ r) (hrR : r < R / 4) (hC : 0 < C)
    (hterminal : ∀ j, (S j).base.metric t = (X.obj j).metric)
    (hcurv : ∀ᶠ j in atTop, ∀ v ∈ Icc s t,
      ∀ x ∈ riemannianClosedBallOf (X.obj j).metric (X.obj j).basepoint R,
        curvDerivNormSq 0 ((S j).base.metric v) x ≤ C ^ 2)
    (hN : ∀ᶠ j in atTop,
      letI : CompactSpace (X.obj j).M := hcompact j;
      -Y ≤ pointedNashEntropy (S j).family.metric (K j) (t - τ) t (X.obj j).basepoint) :
    ∃ nu : ℕ → ℕ, StrictMono nu ∧
      ∃ Q : Type uE, ∃ top : TopologicalSpace Q, letI := top
      ∃ charts : ChartedSpace E Q, letI := charts
      ∃ hman : IsManifold 𝓘(ℝ, E) ∞ Q, letI := hman
      ∃ hT2 : T2Space Q, letI := hT2
      ∃ hSecond : SecondCountableTopology Q, letI := hSecond
      ∃ (gQ : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
        (V U : TopologicalSpace.Opens Q) (q : Q)
        (Phi : ∀ n, PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) Q (X.obj (nu n)).M ∞)
        (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) U)
        (L : ℕ → SolutionOn (I := 𝓘(ℝ, E)) (M := U) D)
        (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) U),
        IsCompact (closure (V : Set Q)) ∧ IsCompact (closure (U : Set Q)) ∧
        closure (V : Set Q) ⊆ U ∧ q ∈ V ∧
        (∀ n, closure (U : Set Q) ⊆ (Phi n).source) ∧
        (∀ n, Phi n q = (X.obj (nu n)).basepoint) ∧
        (∀ n, riemannianClosedBallOf ((S (nu n)).base.metric t)
          (X.obj (nu n)).basepoint r ⊆ (Phi n) '' (V : Set Q)) ∧
        (∀ n, (Phi n) '' closure (U : Set Q) ⊆
          riemannianBallOf ((S (nu n)).base.metric t) (X.obj (nu n)).basepoint (R / 4)) ∧
        (∀ n (x : U) (v w : TangentSpace 𝓘(ℝ, E) x),
          (G n).inner x v w = ((S (nu n)).base.metric t).inner (Phi n x)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Phi n) (x : Q) v)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Phi n) (x : Q) w)) ∧
        MetricCInfConvergenceOnCompacts G (gQ.restrictOpen U) (gQ.restrictOpen U) ∧
        (∀ n, IsSolutionOn (L n)) ∧
        (∀ n v (x : U) (z w : TangentSpace 𝓘(ℝ, E) x),
          ((L n).base.metric v).inner x z w = ((S (nu n)).base.metric v).inner (Phi n x)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Phi n) (x : Q) z)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Phi n) (x : Q) w)) ∧
        (∀ n, (L n).base.metric t = G n) ∧ g t = gQ.restrictOpen U ∧
        IsSolutionOn ({ base.metric := g } : SolutionOn (I := 𝓘(ℝ, E)) (M := U)
          (RealTimeInterval.closed ((s + t) / 2) t (by linarith))) ∧
        (∀ K : Set U, IsCompact K → ∀ m : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
          ∃ N : ℕ, ∀ n ≥ N, ∀ v ∈ Icc ((s + t) / 2) t,
            metricDerivNormSupOn K m ((L n).base.metric v) (g v)
              (gQ.restrictOpen U) < epsilon) ∧
        IsCompact ((Subtype.val : U → Q) ⁻¹' closure (V : Set Q)) ∧
        ((Subtype.val : U → Q) ⁻¹' closure (V : Set Q)).Nonempty ∧
        ∀ n, ∀ y ∈ riemannianClosedBallOf ((S (nu n)).base.metric t)
            (X.obj (nu n)).basepoint r,
          y ∈ (Phi n).target ∧ (Phi n).symm y ∈ closure (V : Set Q) ∧
            Phi n ((Phi n).symm y) = y := by
  have hR : 0 < R := by linarith only [hr, hrR]
  exact exists_buffered_local_flow_limit_with_compact_capture_of_curvature_and_pointedNashEntropy
    X S hS hcompact hconn K hK hg hflow hcarrier has
    (by linarith only [hst] : s < (s + t) / 2)
    (by linarith only [hst] : (s + t) / 2 < t) htb hτ hpast hr hrR
    (by linarith only [hR] : R / 4 < R) hC hterminal hcurv hN

end RicciFlow.Bamler.Regularity
