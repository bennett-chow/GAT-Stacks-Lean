/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.CurvatureCylinderExhaustion
import RicciFlow.Pseudolocality.Compactness.ClosedPointedLimit
import RicciFlow.Geometry.Metric.Family.AffineTimeChange

/-!
# Complete closed-slab limits from original-reference entropy

An actual curvature cap on each fixed terminal ball, together with the original
basepoint entropy, produces all-center noncollapse and every curvature derivative.
The existing local compactness engine performs the common diagonal extraction,
glues the limit and proves completeness of every slice. Its actual maps and closed
slab convergence are retained in one `ClosedPointedFlowLimit`.

The canonical theorem constructs the original interval kernel and derives the
curvature caps from original basepoint Nash entropy tending to zero. No limit,
injectivity, derivative or propagated entropy hypothesis is supplied. This is a
curvature-side dependency for Theorem 10.3, not its entropy conclusion or rigidity.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open RicciFlow.Pseudolocality.Compactness
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Bamler.Regularity
universe u uE
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

/-- Original-reference entropy and one radius-independent curvature cap give
an actual complete limit on any strictly buffered closed time slab. Spatial
radii have separate eventual thresholds. The source metrics are translated
literally, and the original kernel and entropy reference remain unchanged. -/
theorem exists_closed_pointed_flow_limit_of_curvature_and_pointedNashEntropy
    (X : PointedRiemannianSeq.{u, uE, uE} 𝓘(ℝ, E)) {D : RealTimeInterval}
    (S : ∀ j, SolutionOn (I := 𝓘(ℝ, E)) (M := (X.obj j).M) D)
    (hS : ∀ j, IsSolutionOn (S j))
    (hcompact : ∀ j, CompactSpace (X.obj j).M)
    (hconn : ∀ j, ConnectedSpace (X.obj j).M)
    (hflow : ∀ j, RicciFlow.Geometry.Flow.IsRicciFlowOn (S j).base.metric D.carrier)
    {a b ρ s q t C Y : ℝ}
    (K : ∀ j, KernelFunction (X.obj j).M)
    (hK : ∀ j, letI : CompactSpace (X.obj j).M := hcompact j;
      IsEvolvingHeatKernelOn (S j).family.metric D.carrier (K j))
    (hcarrier : Icc a b ⊆ D.carrier) (hregular : Ioo a b ⊆ D.regular)
    (haρ : a ≤ ρ) (hρs : ρ < s) (hsq : s < q) (hqt : q < t) (htb : t ≤ b)
    (hC : 0 < C)
    (hterminal : ∀ j, (S j).base.metric t = (X.obj j).metric)
    (hcurv : ∀ R : ℝ, 0 ≤ R → ∀ᶠ j in atTop, ∀ v ∈ Icc s t,
      ∀ x ∈ riemannianClosedBallOf (X.obj j).metric (X.obj j).basepoint R,
        curvDerivNormSq 0 ((S j).base.metric v) x ≤ C ^ 2)
    (hN : ∀ᶠ j in atTop,
      letI : CompactSpace (X.obj j).M := hcompact j;
      -Y ≤ pointedNashEntropy (S j).family.metric (K j) ρ t (X.obj j).basepoint) :
    ∃ L : ClosedPointedFlowLimit X (fun j v => (S j).base.metric (v + t))
        (t - q) (sub_pos.mpr hqt),
      ∀ v ∈ Icc (-(t - q)) 0, ∀ x : L.space.M,
        curvDerivNorm 0 (L.flow v) x ≤ C := by
  let n := Module.finrank ℝ E
  have hst : s < t := hsq.trans hqt
  have hρt : ρ < t := hρs.trans hst
  have hτ : 0 < t - ρ := sub_pos.mpr hρt
  have hstCarrier : Icc s t ⊆ D.carrier :=
    (Icc_subset_Icc (haρ.trans hρs.le) htb).trans hcarrier
  have hstRegular : Ioo s t ⊆ D.regular :=
    (Ioo_subset_Ioo (haρ.trans hρs.le) htb).trans hregular
  have hcompactBalls (R : ℝ) : ∀ᶠ j in atTop,
      IsCompact (riemannianClosedBallOf (X.obj j).metric (X.obj j).basepoint R) := by
    apply Filter.Eventually.of_forall
    intro j
    let : CompactSpace (X.obj j).M := hcompact j
    exact (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _).isCompact
  have hvol : ∀ r R : ℝ, 0 < r → r < R → ∀ Ccap : ℝ, 0 ≤ Ccap →
      ∃ a κ : ℝ, 0 < a ∧ 0 < κ ∧ r + a ≤ R ∧ a ^ 4 * Ccap ^ 2 ≤ 1 ∧
      ∀ᶠ j in atTop, ∀ x ∈ riemannianClosedBallOf
        (X.obj j).metric (X.obj j).basepoint r,
        ENNReal.ofReal (κ * a ^ n) ≤ riemannianVolumeMeasure 𝓘(ℝ, E) (X.obj j).M
          (X.obj j).metric (riemannianBallOf (X.obj j).metric x a) := by
    intro r R hr hrR Ccap hCcap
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
    let r₀ := min (Real.sqrt (t - ρ) / 2) (min ((R - r) / 2) (1 / d))
    have hr₀ : 0 < r₀ := by
      dsimp only [r₀]
      exact lt_min (half_pos (Real.sqrt_pos.mpr hτ))
        (lt_min (half_pos (sub_pos.mpr hrR)) (one_div_pos.mpr hd))
    have hsmall : r₀ ≤ Real.sqrt (t - ρ) / 2 := min_le_left _ _
    have hgap : r₀ ≤ (R - r) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hrd : r₀ ≤ 1 / d := (min_le_right _ _).trans (min_le_right _ _)
    have hrone : r₀ ≤ 1 := hrd.trans ((div_le_one hd).mpr hd1)
    have hrmul : r₀ * d ≤ 1 := (le_div_iff₀ hd).mp hrd
    have hrsq : r₀ ^ 2 ≤ r₀ := by nlinarith only [hr₀, hrone]
    have hcap : (n : ℝ) ^ 2 * C * r₀ ^ 2 ≤ 1 := calc
      _ ≤ d * r₀ ^ 2 := mul_le_mul_of_nonneg_right hnCd (sq_nonneg _)
      _ ≤ d * r₀ := mul_le_mul_of_nonneg_left hrsq hd.le
      _ = r₀ * d := mul_comm _ _
      _ ≤ 1 := hrmul
    have hrC : r₀ ^ 2 * Ccap ≤ 1 := calc
      _ ≤ r₀ ^ 2 * d := mul_le_mul_of_nonneg_left hcapd (sq_nonneg _)
      _ ≤ r₀ * d := mul_le_mul_of_nonneg_right hrsq hd.le
      _ ≤ 1 := hrmul
    have hac : r₀ ^ 4 * Ccap ^ 2 ≤ 1 := by
      have hh := mul_le_mul hrC hrC (mul_nonneg (sq_nonneg _) hCcap) zero_le_one
      nlinarith only [hh]
    have hmargin : r + r₀ ≤ R := by linarith only [hgap, hrR]
    let κ := allCenterNoncollapseConstant n Y r (t - ρ)
    refine ⟨r₀, κ, hr₀, allCenterNoncollapseConstant_pos n Y r (t - ρ), hmargin, hac, ?_⟩
    filter_upwards [hcurv R (hr.trans hrR).le, hN] with j hjcurv hjN
    let : CompactSpace (X.obj j).M := hcompact j
    let : ConnectedSpace (X.obj j).M := hconn j
    let : MeasurableSpace (X.obj j).M := borel (X.obj j).M
    let : BorelSpace (X.obj j).M := ⟨rfl⟩
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) (X.obj j).M (X.obj j).metric
    let : IsFiniteMeasure μ :=
      riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (X.obj j).metric
    have hab : a < b := lt_of_le_of_lt haρ (hρt.trans_le htb)
    have hkernel := hK j a b hab hcarrier
    have hmetric := metricFamilyLocallySmoothOn_of_locallySmoothOn
      (hflow j).metric_local_extension hcarrier
    have hterminalCurv : ∀ y ∈ riemannianBallOf ((S j).family.metric t)
        (X.obj j).basepoint (r + r₀), curvDerivNorm 0 ((S j).family.metric t) y ≤ C := by
      intro y hy
      have hyR : y ∈ riemannianClosedBallOf (X.obj j).metric (X.obj j).basepoint R := by
        change y ∈ riemannianBallOf ((S j).base.metric t) (X.obj j).basepoint (r + r₀) at hy
        rw [hterminal] at hy
        exact hy.le.trans (ENNReal.ofReal_le_ofReal hmargin)
      exact Real.sqrt_le_iff.mpr ⟨hC.le, hjcurv t ⟨hst.le, le_rfl⟩ y hyR⟩
    intro x hx
    have hxS : x ∈ riemannianClosedBallOf ((S j).family.metric t)
        (X.obj j).basepoint r := by simpa only [SolutionOn.family_metric, hterminal] using hx
    have hv := volume_ball_ge_of_basepoint_entropy_and_curvature (S j) (hS j)
      hkernel hmetric hregular hcarrier hτ hr.le hr₀ hsmall hC.le hcap
      (by simpa only [sub_sub_cancel] using haρ) htb (NeZero.pos _) (X.obj j).basepoint
      (by simpa only [sub_sub_cancel] using hjN) hterminalCurv x hxS r₀ hr₀ le_rfl
    apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mpr
    simpa only [κ, n, μ, Measure.real, sliceVolume, SolutionOn.family_metric,
      hterminal] using hv
  let g : ∀ j, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (X.obj j).M :=
    fun j v => (S j).base.metric (v + t)
  have hg (j : ℕ) : RicciFlow.Geometry.Flow.IsRicciFlowOn (g j) (Icc (-(t-s)) 0) := by
    have hmap : MapsTo (fun v : ℝ => v + t) (Icc (-(t-s)) 0) D.carrier := by
      intro v hv
      apply hstCarrier
      constructor <;> linarith [hv.1, hv.2]
    refine ⟨?_, ?_⟩
    · have hh := (hflow j).metric_local_extension.comp_affine 1 t
      simp only [one_mul] at hh
      exact hh.mono hmap
    · intro v hv x z w
      have he := (hflow j).equation (v + t) (hmap hv) x z w
      simpa only [g, Function.comp_def, id_eq, mul_one] using
        he.comp v ((hasDerivAt_id v).add_const t).hasDerivWithinAt hmap
  have hzero (j : ℕ) : g j 0 = (X.obj j).metric := by
    simpa only [g, zero_add] using hterminal j
  have hjets : ∀ k m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ j in atTop,
      ∀ v ∈ Icc (-(t-q)) 0,
      ∀ x ∈ riemannianClosedBallOf (X.obj j).metric (X.obj j).basepoint ((k+1 : ℕ) : ℝ),
        curvDerivNorm m (g j v) x ≤ B := by
    intro k m
    let Rin : ℝ := ((k+1 : ℕ) : ℝ)
    let Rout : ℝ := ((k+2 : ℕ) : ℝ)
    let B := shiBufferedTerminalBound n m C (t-s) (q-s) (Rout-Rin)
    refine ⟨B, shiBufferedTerminalBound_nonneg n m hC.le, ?_⟩
    filter_upwards [hcurv Rout (by dsimp only [Rout]; positivity)] with j hj
    let : CompactSpace (X.obj j).M := hcompact j
    have hb := shi_curvDerivNorm_on_buffered_terminal_ball (S j) (hS j)
      hsq hqt.le hC (show 0 ≤ Rin by dsimp only [Rin]; positivity)
      (show Rin < Rout by dsimp only [Rin, Rout]; push_cast; linarith)
      hstCarrier hstRegular (X.obj j).basepoint
      (by simpa only [hterminal] using hj) m
    intro v hv x hx
    exact hb (v+t) ⟨by linarith [hv.1], by linarith [hv.2]⟩ x
      (by simpa only [hterminal] using hx)
  have hbound (k : ℕ) : ∀ᶠ j in atTop, ∀ v ∈ Icc (-(t-q)) 0,
      ∀ x ∈ riemannianClosedBallOf (X.obj j).metric (X.obj j).basepoint ((k+1 : ℕ) : ℝ),
        curvDerivNorm 0 (g j v) x ≤ C := by
    filter_upwards [hcurv ((k+1 : ℕ) : ℝ) (by positivity)] with j hj
    intro v hv x hx
    exact Real.sqrt_le_iff.mpr ⟨hC.le,
      hj (v+t) ⟨by linarith [hv.1], by linarith [hv.2]⟩ x hx⟩
  obtain ⟨f, hf, P, F, ⟨Cmetric, hcanonical⟩, hcomplete, hconnected, htarget,
    V, N, hV, hmono, hcover, hsrc, φ, hφ, hmap, G, hG0, hGsol, hGcomplete, hGbound, hconv⟩ :=
    exists_complete_bounded_limit_of_actual_flows X (fun R _ => hcompactBalls R) hvol
      (sub_pos.mpr hqt) (show t-q < t-s by linarith) g hg hzero hjets hbound
  let L : ClosedPointedFlowLimit X g (t-q) (sub_pos.mpr hqt) := {
    subseq := f
    strictMono := hf
    space := P
    maps := F
    metricConvergence := Cmetric
    canonical := hcanonical
    complete := hcomplete
    connected := hconnected
    captures := htarget
    domain := V
    tail := N
    domain_eq_ball := hV
    monotone := hmono
    covers := hcover
    in_source := hsrc
    localMap := φ
    localDiffeomorph := hφ
    localMap_eq := hmap
    flow := G
    terminal := hG0
    solution := hGsol
    slice_complete := hGcomplete
    converges := hconv }
  exact ⟨L, hGbound⟩

/-- A coefficient chosen before geometry bounds an actual complete closed-slab
limit produced solely from raw Ricci flows and original-reference basepoint Nash
entropy tending to zero. The kernel is the original full-interval canonical
kernel, selected before the scalar window. Every target radius is captured by
the same limit maps, and the entire requested closed slab survives extraction. -/
theorem exists_canonical_closed_pointed_flow_limit :
    ∃ C : ℝ → ℝ → ℝ → ℝ,
      ∀ (ρ q t : ℝ) (_ : ρ < q) (hqt : q < t), 0 < C ρ q t ∧
        ∀ (X : PointedRiemannianSeq.{u, uE, uE} 𝓘(ℝ, E)) {D : RealTimeInterval}
          (S : ∀ j, SolutionOn (I := 𝓘(ℝ, E)) (M := (X.obj j).M) D)
          (_ : ∀ j, IsSolutionOn (S j))
          (hcompact : ∀ j, CompactSpace (X.obj j).M)
          (hconn : ∀ j, ConnectedSpace (X.obj j).M)
          (hinterval : OrdConnected D.carrier),
          interior D.carrier ⊆ D.regular →
          ∀ (hflow : ∀ j, RicciFlow.Geometry.Flow.IsRicciFlowOn
            (S j).base.metric D.carrier),
          let K : ∀ j, KernelFunction (X.obj j).M := fun j =>
            let : CompactSpace (X.obj j).M := hcompact j
            let : ConnectedSpace (X.obj j).M := hconn j
            intervalHeatKernel (S j).base.metric hinterval (hflow j).metric_local_extension
          ∀ (a b : ℝ), Icc a b ⊆ D.carrier → a ≤ ρ → t ≤ b →
            (∀ j, (S j).base.metric t = (X.obj j).metric) →
            Tendsto (fun j =>
              let : CompactSpace (X.obj j).M := hcompact j
              pointedNashEntropy (S j).family.metric (K j) ρ t (X.obj j).basepoint)
              atTop (𝓝 0) →
            ∃ L : ClosedPointedFlowLimit X (fun j v => (S j).base.metric (v+t))
                (t-q) (sub_pos.mpr hqt),
              ∀ v ∈ Icc (-(t-q)) 0, ∀ x : L.space.M,
                curvDerivNorm 0 (L.flow v) x ≤ C ρ q t := by
  obtain ⟨C, hC⟩ := exists_canonical_curvature_cylinder_exhaustion.{u, uE} (E := E)
  refine ⟨fun ρ q t => C ρ ((ρ+q)/2) t, ?_⟩
  intro ρ q t hρq hqt
  let s := (ρ+q)/2
  have hρs : ρ < s := by dsimp only [s]; linarith
  have hsq : s < q := by dsimp only [s]; linarith
  obtain ⟨hCpos, hcap⟩ := hC ρ s t hρs (hsq.trans hqt)
  refine ⟨hCpos, ?_⟩
  intro X D S hS hcompact hconn hinterval hregular hflow K
    a b hcarrier haρ htb hterminal hN
  have hK (j : ℕ) : letI : CompactSpace (X.obj j).M := hcompact j;
      IsEvolvingHeatKernelOn (S j).family.metric D.carrier (K j) := by
    let : CompactSpace (X.obj j).M := hcompact j
    let : ConnectedSpace (X.obj j).M := hconn j
    exact isEvolvingHeatKernelOn_intervalHeatKernel (S j).base.metric hinterval
      (hflow j).metric_local_extension
  have hcurv := hcap X S hS hcompact hconn hinterval hregular hflow
    a b hcarrier haρ htb hterminal hN
  have hNlower : ∀ᶠ j in atTop,
      letI : CompactSpace (X.obj j).M := hcompact j;
      -(1 : ℝ) ≤ pointedNashEntropy (S j).family.metric (K j) ρ t (X.obj j).basepoint := by
    filter_upwards [hN.eventually (lt_mem_nhds (by norm_num : -(1 : ℝ) < 0))] with j hj
    exact hj.le
  have habRegular : Ioo a b ⊆ D.regular := by
    apply subset_trans _ hregular
    exact isOpen_Ioo.subset_interior_iff.mpr ((Ioo_subset_Icc_self).trans hcarrier)
  exact exists_closed_pointed_flow_limit_of_curvature_and_pointedNashEntropy
    X S hS hcompact hconn hflow K hK hcarrier habRegular haρ hρs hsq hqt htb hCpos
    hterminal (fun R hR => (hcurv R hR).mono fun j hj v hv x hx => (hj v hv x hx).2)
    hNlower

end RicciFlow.Bamler.Regularity
