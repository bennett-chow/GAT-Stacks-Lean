/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Volume.AllCenterNoncollapse
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.LocalMetricExtraction

/-!
# Local Ricci flow extraction from basepoint Nash entropy

One original-reference entropy lower bound per flow supplies all-center
terminal volume. Local curvature supplies the remaining geometric inputs
to the existing compactness engine, including positive injectivity and
all-order derivative bounds after spatial and temporal restriction.

The result captures a fixed terminal ball inside a larger controlled
cylinder. It gives an actual local Ricci flow limit through the terminal
time, with the precise pullback identities and convergence supplied by
local extraction. It does not produce a complete ancient exhaustion or
any heat-kernel or entropy limit. This is support for Section 10 of
Bamler I, arXiv:2008.07093v3, and is not a regularity headline.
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

/-- Original-reference basepoint entropy and curvature on an actual larger
closed cylinder produce a local smooth Ricci flow limit. The theorem
chooses its own small volume scale; no volume, injectivity, derivative or
kernel-convergence estimate is an input. The model and dimension are fixed. -/
theorem exists_local_flow_limit_of_curvature_bound_and_pointedNashEntropy_lower_bound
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
    ∃ phi : ℕ → ℕ, StrictMono phi ∧
      ∃ Q : Type uE, ∃ top : TopologicalSpace Q, letI := top
      ∃ charts : ChartedSpace E Q, letI := charts
      ∃ hman : IsManifold 𝓘(ℝ, E) ∞ Q, letI := hman
      ∃ hT2 : T2Space Q, letI := hT2
      ∃ hSecondCountable : SecondCountableTopology Q, letI := hSecondCountable
      ∃ (gQ : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
        (V : TopologicalSpace.Opens Q) (q : Q)
        (Phi : ∀ n, PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) Q (X.obj (phi n)).M ∞)
        (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) V),
        IsCompact (closure (V : Set Q)) ∧ q ∈ V ∧
        (∀ n, closure (V : Set Q) ⊆ (Phi n).source) ∧
        (∀ n, Phi n q = (X.obj (phi n)).basepoint) ∧
        (∀ n, riemannianClosedBallOf ((S (phi n)).base.metric t)
          (X.obj (phi n)).basepoint r ⊆ (Phi n) '' (V : Set Q)) ∧
        (∀ n, (Phi n) '' closure (V : Set Q) ⊆
          riemannianClosedBallOf ((S (phi n)).base.metric t) (X.obj (phi n)).basepoint (R / 4)) ∧
        (∀ n (x : V) (v w : TangentSpace 𝓘(ℝ, E) x),
          (G n).inner x v w = ((S (phi n)).base.metric t).inner (Phi n x)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Phi n) (x : Q) v)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Phi n) (x : Q) w)) ∧
        MetricCInfConvergenceOnCompacts G (gQ.restrictOpen V) (gQ.restrictOpen V) ∧
        ∃ L : ℕ → SolutionOn (I := 𝓘(ℝ, E)) (M := V) D,
          (∀ n, IsSolutionOn (L n)) ∧
          (∀ n t (x : V) (v w : TangentSpace 𝓘(ℝ, E) x),
            ((L n).base.metric t).inner x v w = ((S (phi n)).base.metric t).inner (Phi n x)
              (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Phi n) x v)
              (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Phi n) x w)) ∧
          (∀ n, (L n).base.metric t = G n) ∧
          ∃ rho : ℕ → ℕ, StrictMono rho ∧ ∃ g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) V,
            g t = gQ.restrictOpen V ∧
            IsSolutionOn ({ base.metric := g } : SolutionOn (I := 𝓘(ℝ, E)) (M := V)
              (RealTimeInterval.closed ((s + t) / 2) t (by linarith))) ∧
            ∀ K : Set V, IsCompact K → ∀ m : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
              ∃ N : ℕ, ∀ n ≥ N, ∀ v ∈ Icc ((s + t) / 2) t,
                metricDerivNormSupOn K m ((L (rho n)).base.metric v) (g v)
                  (gQ.restrictOpen V) < epsilon := by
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
  let q₀ := min (Real.sqrt τ / 2) (min ((R / 4 - r) / 2) (1 / d))
  have hq₀ : 0 < q₀ := by
    dsimp only [q₀]
    exact lt_min (half_pos (Real.sqrt_pos.mpr hτ))
      (lt_min (half_pos (sub_pos.mpr hrR)) (one_div_pos.mpr hd))
  have hqsmall : q₀ ≤ Real.sqrt τ / 2 := min_le_left _ _
  have hqgap : q₀ ≤ (R / 4 - r) / 2 := (min_le_right _ _).trans (min_le_left _ _)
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
  have hmargin : r + q₀ ≤ R / 4 := by linarith only [hqgap, hrR]
  have hR : 0 < R := by linarith only [hr, hrR]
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
      have hyR : y ∈ riemannianClosedBallOf (X.obj j).metric (X.obj j).basepoint R := by
        change y ∈ riemannianBallOf ((S j).base.metric t)
          (X.obj j).basepoint (r + q₀) at hy
        rw [hterminal] at hy
        exact hy.le.trans (ENNReal.ofReal_le_ofReal (by linarith only [hmargin, hR]))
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
  have hcompactBalls : ∀ᶠ j in atTop, IsCompact
      (riemannianClosedBallOf (X.obj j).metric (X.obj j).basepoint R) := by
    apply Filter.Eventually.of_forall
    intro j
    let : CompactSpace (X.obj j).M := hcompact j
    exact (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _).isCompact
  exact exists_local_flow_limit_of_curvature_bound_and_volume_lower_bound
    X S hS hconn hr hq₀ hmargin hκ hC hac hst
    ((Icc_subset_Icc has htb).trans hcarrier)
    ((Ioo_subset_Ioo has htb).trans hflow) hterminal hcompactBalls hcurv hvol

end RicciFlow.Bamler.Regularity
