/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Volume.AllCenterNoncollapse
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel
import RicciFlow.Geometry.Flow.RicciFlow.Compactness.EventualDerivatives
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.AncientPointedFlowLimit
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Restriction

/-!
# Ancient extraction from finite Ricci flows and basepoint entropy

Individual time domains may be finite and vary with the sequence index.
Every fixed backward window is eventually admitted. An original-reference
basepoint Nash bound supplies all-center terminal volume; actual local
curvature supplies all derivatives through closed time endpoints.

The existing pointed-exhaustion engine produces canonical convergence
maps and an actual ancient Ricci flow, with a complete terminal metric.
Earlier-time completeness, limit curvature, kernel/entropy convergence
and rigidity are separate obligations. This is geometric support for
Section 10 of Bamler I, arXiv:2008.07093v3, not a regularity headline.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open RicciFlow.Geometry.Flow.Compactness
open scoped Manifold ContDiff Topology ENNReal

universe u uE uH

namespace RicciFlow.Bamler.Regularity

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

/-- Actual local curvature and one original-reference Nash bound for finite
flows on expanding time domains produce an ancient pointed flow limit.
The complete metric in the conclusion is the terminal metric. All maps,
restricted metrics and convergences retain their actual geometric origins. -/
theorem exists_ancient_pointed_flow_limit_of_local_curvature_and_pointedNashEntropy
    (X : PointedRiemannianSeq.{u, uE, uH} I) (D : ℕ → RealTimeInterval)
    (S : ∀ j, SolutionOn (I := I) (M := (X.obj j).M) (D j))
    (hS : ∀ j, IsSolutionOn (S j))
    (hcompact : ∀ j, CompactSpace (X.obj j).M)
    (hconn : ∀ j, ConnectedSpace (X.obj j).M)
    (K : ∀ j, KernelFunction (X.obj j).M)
    (hK : ∀ j, letI : CompactSpace (X.obj j).M := hcompact j;
      IsEvolvingHeatKernelOn (S j).family.metric (D j).carrier (K j))
    (hg : ∀ j, RicciFlow.Geometry.Metric.Family.LocallySmoothOn
      (S j).family.metric (D j).carrier)
    (hterminal : ∀ j, (S j).base.metric 0 = (X.obj j).metric)
    (hwindow : ∀ T : ℝ, 0 < T → ∀ᶠ j in atTop,
      Icc (-T) 0 ⊆ (D j).carrier ∧ Ioo (-T) 0 ⊆ (D j).regular)
    (hcurv : ∀ R T : ℝ, 0 < R → 0 < T → ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop,
      ∀ v ∈ Icc (-T) 0,
      ∀ x ∈ riemannianClosedBallOf (X.obj j).metric (X.obj j).basepoint R,
        curvDerivNormSq 0 ((S j).base.metric v) x ≤ C ^ 2)
    {τ Y : ℝ} (hτ : 0 < τ)
    (hN : ∀ᶠ j in atTop,
      letI : CompactSpace (X.obj j).M := hcompact j;
      -Y ≤ pointedNashEntropy (S j).family.metric (K j) (-τ) 0 (X.obj j).basepoint) :
    let W : ∀ (_ : ℕ) (j : ℕ), Opens (X.obj j).M := fun _ _ => ⊤;
    let h : ∀ k j, ℝ → SmoothRiemannianMetric I (W k j) :=
      fun _ j t => ((S j).base.metric t).restrictOpen (⊤ : Opens (X.obj j).M);
    ∃ (f : ℕ → ℕ), StrictMono f ∧
      ∃ (P : PointedRiemannianManifold.{u, uE, uH} I) (F : PointedRiemannianConvergenceMaps X P f),
        (∃ C : MetricConvergenceData F,
          ∀ n, C.domain n = CanonicalMetricCompactness.canonicalSourceData F n) ∧
        MetricComplete P ∧ ConnectedSpace P.M ∧
        (∀ R : ℝ, 0 < R → ∀ᶠ n in atTop,
          riemannianClosedBallOf (X.obj (f n)).metric (X.obj (f n)).basepoint R ⊆ F.target n) ∧
        ∃ (V : ℕ → Opens P.M) (N : ℕ → ℕ),
          (∀ k, (V k : Set P.M) =
            riemannianBallOf P.metric P.basepoint (((k + 1 : ℕ) : ℝ) / 2)) ∧
          (∀ k j, N k ≤ j → (V k : Set P.M) ⊆ F.source j) ∧
          ∃ (φ : ∀ k j, N k ≤ j → V k → W k (f j))
            (hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph I I ∞ (φ k j hj)),
            (∀ k j (hj : N k ≤ j) (z : V k), ((φ k j hj z : W k (f j)) : (X.obj (f j)).M) =
              F.map j z) ∧
            ∃ G : ℝ → SmoothRiemannianMetric I P.M,
              G 0 = P.metric ∧
              IsSolutionOn ({ base.metric := G } : SolutionOn (I := I) (M := P.M)
                (RealTimeInterval.infiniteClosed 0 0 le_rfl)) ∧
              ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
                ∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
                  ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i, ∀ t ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0,
                    metricDerivNormSupOn K p
                      (localPullMetric (h k (f (ψ i)) t) (φ k (ψ i) hi) (hφ k (ψ i) hi))
                      ((G t).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η := by
  let n := Module.finrank ℝ E
  have hcompactBalls (R : ℝ) : ∀ᶠ j in atTop,
      IsCompact (riemannianClosedBallOf (X.obj j).metric (X.obj j).basepoint R) := by
    apply Filter.Eventually.of_forall
    intro j
    let : CompactSpace (X.obj j).M := hcompact j
    exact (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _).isCompact
  have hvol : ∀ r R : ℝ, 0 < r → r < R → ∀ Ccap : ℝ, 0 ≤ Ccap →
      ∃ q κ : ℝ, 0 < q ∧ 0 < κ ∧ r + q ≤ R ∧ q ^ 4 * Ccap ^ 2 ≤ 1 ∧
      ∀ᶠ j in atTop, ∀ x ∈ riemannianClosedBallOf
        (X.obj j).metric (X.obj j).basepoint r,
        ENNReal.ofReal (κ * q ^ n) ≤ riemannianVolumeMeasure I (X.obj j).M
          (X.obj j).metric (riemannianBallOf (X.obj j).metric x q) := by
    intro r R hr hrR Ccap hCcap
    obtain ⟨C, hC, hcylinder⟩ := hcurv R τ (hr.trans hrR) hτ
    let d : ℝ := ((n : ℝ) + 1) ^ 2 * (C + Ccap + 1)
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hunit : 1 ≤ ((n : ℝ) + 1) ^ 2 := by
      nlinarith only [hn0, sq_nonneg (n : ℝ)]
    have hnd : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith only [hn0]
    have hd : 0 < d := by dsimp only [d]; positivity
    have hd1 : 1 ≤ d := by
      calc
        1 = 1 * 1 := by ring
        _ ≤ ((n : ℝ) + 1) ^ 2 * (C + Ccap + 1) :=
          mul_le_mul hunit (by linarith only [hC, hCcap]) zero_le_one (sq_nonneg _)
    have hcapd : Ccap ≤ d := calc
      _ ≤ C + Ccap + 1 := by linarith only [hC]
      _ = 1 * (C + Ccap + 1) := by ring
      _ ≤ d := mul_le_mul_of_nonneg_right hunit (by positivity)
    have hnCd : (n : ℝ) ^ 2 * C ≤ d := calc
      _ ≤ ((n : ℝ) + 1) ^ 2 * C := mul_le_mul_of_nonneg_right hnd hC.le
      _ ≤ d := mul_le_mul_of_nonneg_left (by linarith only [hCcap]) (sq_nonneg _)
    let q := min (Real.sqrt τ / 2) (min ((R - r) / 2) (1 / d))
    have hq : 0 < q := by
      dsimp only [q]
      exact lt_min (half_pos (Real.sqrt_pos.mpr hτ))
        (lt_min (half_pos (sub_pos.mpr hrR)) (one_div_pos.mpr hd))
    have hqsmall : q ≤ Real.sqrt τ / 2 := min_le_left _ _
    have hqgap : q ≤ (R - r) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hqd : q ≤ 1 / d := (min_le_right _ _).trans (min_le_right _ _)
    have hqone : q ≤ 1 := hqd.trans ((div_le_one hd).mpr hd1)
    have hqmul : q * d ≤ 1 := (le_div_iff₀ hd).mp hqd
    have hqsq : q ^ 2 ≤ q := by nlinarith only [hq, hqone]
    have hcap : (n : ℝ) ^ 2 * C * q ^ 2 ≤ 1 := calc
      _ ≤ d * q ^ 2 := mul_le_mul_of_nonneg_right hnCd (sq_nonneg _)
      _ ≤ d * q := mul_le_mul_of_nonneg_left hqsq hd.le
      _ = q * d := mul_comm _ _
      _ ≤ 1 := hqmul
    have hqC : q ^ 2 * Ccap ≤ 1 := calc
      _ ≤ q ^ 2 * d := mul_le_mul_of_nonneg_left hcapd (sq_nonneg _)
      _ ≤ q * d := mul_le_mul_of_nonneg_right hqsq hd.le
      _ ≤ 1 := hqmul
    have hac : q ^ 4 * Ccap ^ 2 ≤ 1 := by
      have hh := mul_le_mul hqC hqC (mul_nonneg (sq_nonneg _) hCcap) zero_le_one
      nlinarith only [hh]
    have hmargin : r + q ≤ R := by linarith only [hqgap, hrR]
    let κ := allCenterNoncollapseConstant n Y r τ
    refine ⟨q, κ, hq, allCenterNoncollapseConstant_pos n Y r τ, hmargin, hac, ?_⟩
    filter_upwards [hwindow τ hτ, hcylinder, hN] with j hjwindow hjcurv hjN
    let : CompactSpace (X.obj j).M := hcompact j
    let : ConnectedSpace (X.obj j).M := hconn j
    let : MeasurableSpace (X.obj j).M := borel (X.obj j).M
    let : BorelSpace (X.obj j).M := ⟨rfl⟩
    let μ := riemannianVolumeMeasure I (X.obj j).M (X.obj j).metric
    let : IsFiniteMeasure μ :=
      riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (X.obj j).metric
    have hkernel := hK j (-τ) 0 (neg_neg_of_pos hτ) hjwindow.1
    have hmetric := metricFamilyLocallySmoothOn_of_locallySmoothOn (hg j) hjwindow.1
    have hterminalCurv : ∀ y ∈ riemannianBallOf ((S j).family.metric 0)
        (X.obj j).basepoint (r + q), curvDerivNorm 0 ((S j).family.metric 0) y ≤ C := by
      intro y hy
      have hyR : y ∈ riemannianClosedBallOf (X.obj j).metric (X.obj j).basepoint R := by
        change y ∈ riemannianBallOf ((S j).base.metric 0) (X.obj j).basepoint (r + q) at hy
        rw [hterminal] at hy
        exact hy.le.trans (ENNReal.ofReal_le_ofReal hmargin)
      exact Real.sqrt_le_iff.mpr
        ⟨hC.le, hjcurv 0 ⟨(neg_neg_of_pos hτ).le, le_rfl⟩ y hyR⟩
    intro x hx
    have hxS : x ∈ riemannianClosedBallOf ((S j).family.metric 0)
        (X.obj j).basepoint r := by simpa only [SolutionOn.family_metric, hterminal] using hx
    have hv := volume_ball_ge_of_basepoint_entropy_and_curvature (S j) (hS j)
      hkernel hmetric hjwindow.2 hjwindow.1 hτ hr.le hq hqsmall hC.le hcap
      (by simp only [zero_sub, le_refl]) le_rfl (NeZero.pos _) (X.obj j).basepoint
      (by simpa only [zero_sub] using hjN) hterminalCurv x hxS q hq le_rfl
    apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mpr
    simpa only [κ, n, μ, Measure.real, sliceVolume, SolutionOn.family_metric,
      hterminal] using hv
  let W : ∀ (_ : ℕ) (j : ℕ), Opens (X.obj j).M := fun _ _ => ⊤
  let h : ∀ k j, ℝ → SmoothRiemannianMetric I (W k j) :=
    fun _ j t => ((S j).base.metric t).restrictOpen (⊤ : Opens (X.obj j).M)
  have hSigma (k j : ℕ) : SigmaCompactSpace (W k j) :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I (W k j).isOpen)
  have hball : ∀ k : ℕ, ∀ᶠ j in atTop,
      riemannianClosedBallOf (X.obj j).metric (X.obj j).basepoint
        ((k + 1 : ℕ) : ℝ) ⊆ W k j :=
    fun _ => Filter.Eventually.of_forall fun _ => subset_univ _
  have hsol : ∀ k : ℕ, ∀ᶠ j in atTop, IsSolutionOn ({ base.metric := h k j } :
      SolutionOn (I := I) (M := W k j)
        (RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0
          (neg_nonpos.mpr (Nat.cast_nonneg _)))) := by
    intro k
    filter_upwards [hwindow ((k + 2 : ℕ) : ℝ) (by positivity)] with j hj
    let : SigmaCompactSpace (W k j) := hSigma k j
    let Dk := RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0
      (neg_nonpos.mpr (Nat.cast_nonneg _))
    have hs : IsSolutionOn ((S j).timeRestrict Dk) :=
      isSolutionOn_timeRestrict (hS j) hj.1 hj.2
    exact isSolutionOn_restrictOpen ((S j).timeRestrict Dk) hs (W k j)
  have hzero : ∀ k : ℕ, ∀ᶠ j in atTop,
      h k j 0 = (X.obj j).metric.restrictOpen (W k j) := by
    intro k
    exact Filter.Eventually.of_forall fun j => by dsimp only [h]; rw [hterminal]
  have hjets : ∀ k m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ j in atTop,
      ∀ v ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0, ∀ x : W k j,
        (x : (X.obj j).M) ∈ riemannianClosedBallOf (X.obj j).metric
          (X.obj j).basepoint ((k + 1 : ℕ) : ℝ) →
        curvDerivNorm m (h k j v) x ≤ B := by
    intro k m
    let L : ℝ := ((k + 1 : ℕ) : ℝ)
    have hL : 0 < L := by dsimp only [L]; positivity
    obtain ⟨C, hC, hbound⟩ := hcurv (4 * L) (2 * L) (by positivity) (by positivity)
    have hwin : ∀ᶠ j in atTop,
        Icc (-2 * L) 0 ⊆ (D j).carrier ∧ Ioo (-2 * L) 0 ⊆ (D j).regular := by
      simpa only [neg_mul] using hwindow (2 * L) (by positivity)
    have hbound' : ∀ᶠ j in atTop, ∀ v ∈ Icc (-2 * L) 0,
        ∀ x ∈ riemannianClosedBallOf (X.obj j).metric (X.obj j).basepoint (4 * L),
          curvDerivNormSq 0 ((S j).base.metric v) x ≤ C ^ 2 := by
      simpa only [neg_mul] using hbound
    obtain ⟨B, hB, hb⟩ := exists_eventual_curvDerivNorm_bound_on_terminal_cylinder
      X D S hS hL hL hC hterminal hwin (hcompactBalls (4 * L)) hbound' m
    refine ⟨B, hB, ?_⟩
    filter_upwards [hb] with j hj
    intro v hv x hx
    dsimp only [h]
    rw [curvDerivNorm_restrictOpen]
    exact hj v hv x hx
  have hcompat : ∀ k l : ℕ, ∀ᶠ j in atTop,
      ∀ v ∈ Icc (-((min k l + 1 : ℕ) : ℝ)) 0,
      (h k j v).restrictOpenOfSubset (inf_le_left : W k j ⊓ W l j ≤ W k j) =
        (h l j v).restrictOpenOfSubset (inf_le_right : W k j ⊓ W l j ≤ W l j) := by
    intro k l
    apply Filter.Eventually.of_forall
    intro j v _
    apply SmoothRiemannianMetric.ext_inner
    intro x w z
    rfl
  exact exists_ancient_pointed_flow_limit_of_local_solutions X
    (fun R _ => hcompactBalls R) hvol W h hball hsol hzero hjets hcompat

end RicciFlow.Bamler.Regularity
