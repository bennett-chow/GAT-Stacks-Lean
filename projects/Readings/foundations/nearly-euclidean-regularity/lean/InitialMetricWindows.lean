import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.A12Enhanced
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.L862KL82R_O79
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.L862KappaCert_O28
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.SeedsKL82ClaimMain_O36
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.SeedsKL84Pinch_O16
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.SeedsKL84GlueKappa_O22
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.W2Assembly_CX2
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.ParabolicTerminalBall
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullback
import DifferentialGeometry.Geometry.Curvature.Metric.DerivativeNormCompatibility
import DifferentialGeometry.Geometry.Curvature.Metric.DerivativeNormScaling
import DifferentialGeometry.Geometry.Collapse.ScaleInvariance
import DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius.Local
import DifferentialGeometry.Geometry.Comparison.Volume.InteriorBallLowerBound
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.InjectivityRadius

/-!
# A common backward Ricci flow at the original thick point
Standalone companion to the Ricci Flow Stacks Project. Builds in the geometrization
paper checkout bafefb7ce5ce7e40417641d67e6e95727b7bba1f, Lean 4.35.0-rc3.
-/

set_option autoImplicit false
noncomputable section

open Set TopologicalSpace Manifold DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
open GC.LongTime GC.LongTime.Ch12
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Book.OriginalMark

universe u

/-- A common spatial domain at all times of one backward window, with actual
local maps to every stage, agreement at every event, and the pulled-back flow equation. -/
structure BackwardChart (H : ObservedHistory.{u}) (t : Icc (0:ℝ) H.horizon)
    (p : (H.stageAt t).Carrier) (r τ C : ℝ) where
  start : Icc (0:ℝ) H.horizon
  start_le : start ≤ t
  start_eq : start.val = t.val - τ*r^2
  domain : Opens (H.stageAt t).Carrier
  domain_eq : (domain : Set (H.stageAt t).Carrier) =
    riemannianBallOf (H.stageMetric (H.activeStage t) t) p (2*r)
  stageMap : (j : H.StageInterval (H.activeStage start) (H.activeStage t)) →
    domain → (H.stage j.val).Carrier
  localDiffeomorph : ∀ j, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (stageMap j)
  injective : ∀ j, Function.Injective (stageMap j)
  crosses : ∀ (i : Fin H.eventCount) (hi : H.activeStage start ≤ i.castSucc)
    (hl : i.succ ≤ H.activeStage t), ∀ x : domain,
    (H.event i).RegularCrossing
      (stageMap ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ x)
      (stageMap ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ x)
  terminal_map : ∀ x : domain, stageMap ⟨H.activeStage t, H.activeStage_mono start_le, le_rfl⟩ x = x.val
  flow : SolutionOn (I := ThreeModel) (M := domain) (RealTimeInterval.closed start.val t.val start_le)
  equation : IsSolutionOn flow
  pullback : ∀ j : H.StageInterval (H.activeStage start) (H.activeStage t), ∀ v ∈ Icc start.val t.val,
    v ∈ H.stageDomain j.val →
    flow.base.metric v = localPullMetric (H.stageMetric j.val v) (stageMap j) (localDiffeomorph j)
  terminal_metric : flow.base.metric t = (H.stageMetric (H.activeStage t) t).restrictOpen domain
  rm_bound : ∀ v ∈ Icc start.val t.val, ∀ x : domain,
    normSq0S (flow.base.metric v) x 4 (flow.base.rm04 v x) ≤ (C/r^2)^2

/-- A geometric traced ball produces an actual common smooth flow through surgery times. -/
theorem backward_chart_of_traced_ball {H : ObservedHistory.{u}} {t : Icc (0:ℝ) H.horizon}
    {p : (H.stageAt t).Carrier} {r τ C : ℝ}
    (htr : H.isTracedRegion t p (2*r) (τ*r^2) (C/r^2)) :
    Nonempty (BackwardChart H t p r τ C) := by
  obtain ⟨a, hat, ha, U, hU, f, hf, hinj, hcross, htop, S, hS, hpull, hbound, hterm, _⟩ :=
    H.exists_common_flow_with_compact_neighborhood_of_isTracedRegion t p htr
  exact ⟨⟨a, hat, ha, U, hU, f, hf, hinj, hcross, htop, S, hS, hpull,
    hterm t ⟨hat, le_rfl⟩ (H.activeStage_mem t), hbound⟩⟩

/-- One constant for every point of the inner material ball and every time in
the final half of the normalized backward interval. -/
def windowShiConstant (τ C : ℝ) (m : ℕ) : ℝ :=
  shiLocalUniformBound 3 m (C*(τ/4))
    (((1/2:ℝ)/(4*Real.exp (9*C*τ))) * Real.sqrt C /
      (4*Real.exp (9*C*(τ/4)))) * C / Real.sqrt (τ/4)^m

/-- Apply local Shi on an actual, common smooth domain, recentered at each point
of the terminal r-ball. The point stays fixed in the material domain. In
the normalized metric, derivatives are uniform even at the terminal time. -/
theorem normalized_shi_on_material_ball {H : ObservedHistory.{u}} {t : Icc (0:ℝ) H.horizon}
    {p : (H.stageAt t).Carrier} {r τ C : ℝ} (W : BackwardChart H t p r τ C)
    (hr : 0 < r) (hτ : 0 < τ) (hC : 0 < C) :
    let Q := (r^2)⁻¹
    let normalized := W.flow.parabolicClosedWindow t.val Q τ (inv_pos.mpr (sq_pos_of_pos hr)) hτ.le
    IsSolutionOn normalized ∧
      ∀ (m : ℕ) (s : ℝ), s ∈ Icc (-(τ/2)) 0 → ∀ x : W.domain,
        x.val ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p r →
        curvDerivNorm m (normalized.base.metric s) x ≤ windowShiConstant τ C m := by
  intro Q normalized
  let : SigmaCompactSpace W.domain := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen ThreeModel W.domain.isOpen)
  have hQ : 0 < Q := inv_pos.mpr (sq_pos_of_pos hr)
  have hsQ : Real.sqrt Q = r⁻¹ := by
    dsimp [Q]; rw [Real.sqrt_inv, Real.sqrt_sq hr.le]
  have hwidth : τ/Q = τ*r^2 := by simp [Q, div_eq_mul_inv]
  have hrad : (1/2:ℝ)/Real.sqrt Q = r/2 := by rw [hsQ, div_inv_eq_mul]; ring
  have carrier : Icc (t.val-τ/Q) t.val ⊆
      (RealTimeInterval.closed W.start.val t.val W.start_le).carrier := by
    intro v hv
    exact ⟨by rw [W.start_eq, ← hwidth]; exact hv.1, hv.2⟩
  have regular : Ioo (t.val-τ/Q) t.val ⊆
      (RealTimeInterval.closed W.start.val t.val W.start_le).regular := by
    intro v hv
    exact ⟨by rw [W.start_eq, ← hwidth]; exact hv.1, hv.2⟩
  have shi_at (x : W.domain) :=
    fun (hcompact : IsCompact (riemannianClosedBallOf (W.flow.base.metric t) x
      ((1/2:ℝ)/Real.sqrt Q))) =>
      shi_curvDerivNorm_parabolicClosedWindow_on_terminal_ball W.flow W.equation
        hQ hτ hC (show 0 < (1/2 : ℝ) by norm_num) carrier regular x hcompact
        (fun v hv y _ => by
          rw [FILL910.curvDerivNormSq_zero_eq_normSq0S_metricRm04At]
          have bound := W.rm_bound v (carrier hv) y
          have hrm : (W.flow.base.rm04 v) y = metricRm04At (W.flow.base.metric v) y :=
            metricRm04_apply (W.flow.base.metric v) y
          simpa only [Q, div_eq_mul_inv, hrm] using bound)
  have compact_at (x : W.domain)
      (hx : x.val ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p r) :
      IsCompact (riemannianClosedBallOf (W.flow.base.metric t) x ((1/2:ℝ)/Real.sqrt Q)) := by
    rw [hrad, W.terminal_metric]
    apply FILL910.isCompact_riemannianClosedBallOf_restrictOpen_of_subset
    intro y hy
    rw [W.domain_eq]
    change riemannianEDistOf _ p y < ENNReal.ofReal (2*r)
    calc riemannianEDistOf _ p y ≤ riemannianEDistOf _ p x.val + riemannianEDistOf _ x.val y :=
        riemannianEDistOf_triangle _ p x.val y
      _ ≤ ENNReal.ofReal r + ENNReal.ofReal (r/2) := add_le_add hx.le hy
      _ = ENNReal.ofReal (r+r/2) := (ENNReal.ofReal_add hr.le (by positivity)).symm
      _ < ENNReal.ofReal (2*r) := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  have hp : p ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p r := by
    change riemannianEDistOf _ p p < ENNReal.ofReal r
    rw [riemannianEDistOf_self]; exact ENNReal.ofReal_pos.mpr hr
  have hpU : p ∈ W.domain := by
    rw [← SetLike.mem_coe, W.domain_eq]
    exact riemannianBallOf_mono _ _ (by linarith : r ≤ 2*r) hp
  let pU : W.domain := ⟨p,hpU⟩
  refine ⟨(shi_at pU (compact_at pU hp)).1, ?_⟩
  intro m s hs x hx
  have hbound := (shi_at x (compact_at x hx)).2.2.2 m s hs x
  have hxself : x ∈ riemannianClosedBallOf (normalized.base.metric 0) x ((1/2:ℝ)/4) := by
    change riemannianEDistOf _ x x ≤ _
    rw [riemannianEDistOf_self]; exact bot_le
  simpa only [windowShiConstant, finrank_euclideanSpace_fin, Nat.cast_ofNat,
    show (3:ℝ)^2 = 9 by norm_num] using hbound hxself

/-- The derivative norms of the common flow are those of the actual stage at
the corresponding worldline points, on every stage where the time is regular. -/
theorem derivative_on_stage {H : ObservedHistory.{u}} {t : Icc (0:ℝ) H.horizon}
    {p : (H.stageAt t).Carrier} {r τ C : ℝ} (W : BackwardChart H t p r τ C)
    (j : H.StageInterval (H.activeStage W.start) (H.activeStage t)) (v : ℝ)
    (hv : v ∈ Icc W.start.val t.val) (hj : v ∈ H.stageDomain j.val)
    (m : ℕ) (x : W.domain) :
    curvDerivNorm m (W.flow.base.metric v) x = curvDerivNorm m (H.stageMetric j.val v) (W.stageMap j x) := by
  rw [W.pullback j v hv hj]
  exact curvDerivNorm_localPullMetric _ _ _ m x


/-- Return the normalized bound to physical units at every material point of
the terminal r-ball, throughout the final half of the backward time interval. -/
theorem physical_shi_on_material_ball {H : ObservedHistory.{u}} {t : Icc (0:ℝ) H.horizon}
    {p : (H.stageAt t).Carrier} {r τ C : ℝ} (W : BackwardChart H t p r τ C)
    (hr : 0 < r) (hτ : 0 < τ) (hC : 0 < C)
    (m : ℕ) {v : ℝ} (hv : v ∈ Icc (t.val-(τ/2)*r^2) t.val) (x : W.domain)
    (hx : x.val ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p r) :
    curvDerivNorm m (W.flow.base.metric v) x ≤ windowShiConstant τ C m/r^(m+2) := by
  let Q := (r^2)⁻¹
  have hQ : 0 < Q := inv_pos.mpr (sq_pos_of_pos hr)
  let s := (v-t.val)*Q
  have hs : s ∈ Icc (-(τ/2)) 0 := by
    constructor
    · apply (le_mul_inv_iff₀ (sq_pos_of_pos hr)).mpr
      linarith [hv.1]
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv.2) hQ.le
  have hh := (normalized_shi_on_material_ball W hr hτ hC).2 m s hs x hx
  change curvDerivNorm m (scaleMetric Q hQ (W.flow.base.metric (t.val+s/Q))) x ≤ _ at hh
  have hre : t.val+s/Q = v := by
    rw [show s = (v-t.val)*Q by rfl, mul_div_cancel_right₀ _ hQ.ne']; ring
  rw [hre, curvDerivNorm_scaleMetric] at hh
  have bound := (div_le_iff₀ (mul_pos hQ (pow_pos (Real.sqrt_pos.mpr hQ) m))).mp hh
  have hpower : Q*(Real.sqrt Q)^m = (r^(m+2))⁻¹ := by
    have hsQ : Real.sqrt Q = r⁻¹ := by dsimp [Q]; rw [Real.sqrt_inv, Real.sqrt_sq hr.le]
    rw [hsQ, inv_pow, show Q = (r^2)⁻¹ by rfl, ← mul_inv, pow_add]
    ring
  simpa only [hpower, div_eq_mul_inv] using bound


set_option maxHeartbeats 2000000 in
/-- The volume-to-regularity assertion at the original mark on a regular late
observation of a surgical flow. One terminal ball with a sectional lower bound
and volume ≥ w r³ produces an actual common Ricci flow on the doubled ball,
and uniform derivative bounds at its physical stage points throughout the last
half of the time window. Crossings of surgery events use the recorded retained maps. -/
theorem backward_smooth_flow_at_original_mark
    {P : OrientedThreeStage.{u}} {g : P.Metric} {F : GC.Interface.RawSurgery P g} {δ : ℝ → ℝ}
    (E : Ch11.EnhancedSurgeryProfile_C11E F δ)
    (hdec : ∀ e : ℝ, 0 < e → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < e) {w : ℝ} (hw : 0 < w) :
    ∃ T L b τ C : ℝ, 0 < T ∧ 1 ≤ L ∧ 0 < b ∧ 0 < τ ∧ 0 < C ∧ τ*b^2 < 1/2 ∧
      ∀ (s : RegularSlice F.observation), T ≤ s.time →
      ∀ (p : (s.history.stageAt (sliceTop_S8 s)).Carrier) (r : ℝ), 0 < r →
      r ≤ b*Real.sqrt s.time →
      let gT := s.history.stageMetric (s.history.activeStage (sliceTop_S8 s)) s.time
      (∀ x ∈ riemannianBallOf gT p r, SectionalBoundedBelowAt gT x (-(r^2)⁻¹)) →
      ENNReal.ofReal (w*r^3) ≤ DifferentialGeometry.Geometry.Collapse.ballVolume gT p r →
      (∀ n (i : Fin (F.tower.history n).eventCount),
        (F.tower.history n).time i.succ ∈ Icc (s.time/2) s.time →
        ∀ h, L*(E.toAnalyticSurgeryProfile.records n i).nominalRadius h ≤ r) →
      ∃ W : BackwardChart s.history (sliceTop_S8 s) p r τ C,
        ∀ (m : ℕ) (v : ℝ), v ∈ Icc (s.time-(τ/2)*r^2) s.time →
          ∀ (j : s.history.StageInterval (s.history.activeStage W.start)
            (s.history.activeStage (sliceTop_S8 s))), v ∈ s.history.stageDomain j.val →
          ∀ x : W.domain, x.val ∈ riemannianBallOf gT p r →
            curvDerivNorm m (s.history.stageMetric j.val v) (W.stageMap j x) ≤
              windowShiConstant τ C m/r^(m+2) := by
  let Hp := E.toAnalyticSurgeryProfile
  have nearlyEuclidean := hG2c_R_closed_O79 Hp hdec E.time_derivative E.model_constraints
  have backwardSeeds := hG2_of_kl82_kappa_O22 Hp hdec kl82_1_O36.{u} (hpinchS_O16 Hp)
    (hG2c_kappa_of_cert_O28 Hp nearlyEuclidean)
  obtain ⟨T, L, b, τ, C, hT, hL, hb, hτ, hC, hfitting, region⟩ :=
    W2_of_G2_CX2 Hp hdec backwardSeeds w hw
  refine ⟨T, L, b, τ, C, hT, hL, hb, hτ, hC, hfitting, ?_⟩
  intro s hs p r hr hrb gT hsec hvol hcut
  obtain ⟨W⟩ := backward_chart_of_traced_ball (region s hs p r hr hrb hsec hvol hcut)
  refine ⟨W, ?_⟩
  intro m v hv j hj x hx
  have hstart : v ∈ Icc W.start.val s.time := by
    refine ⟨?_, hv.2⟩
    rw [W.start_eq]
    change s.time - τ*r^2 ≤ v
    nlinarith [hv.1, mul_nonneg hτ.le (sq_nonneg r)]
  rw [← derivative_on_stage W j v hstart hj m x]
  exact physical_shi_on_material_ball W hr hτ hC m hv x hx



section TerminalInjectivity

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Regard a closed surgery stage and its given smooth metric as a pointed
Riemannian manifold, including any components disjoint from the basepoint. -/
def pointedStage (P : OrientedThreeStage.{u}) (g : P.Metric) (p : P.Carrier) :
    PointedRiemannianManifold.{u} ThreeModel where
  M := P.Carrier
  basepoint := p
  metric := g

/-- A sectional lower bound, one measured volume and a full curvature bound
on the same terminal ball give injectivity on its inner quarter. The lower
radius is a fixed multiple of the measured radius at every one of these centers. -/
theorem injectivity_on_inner_quarter {w A : ℝ} (hw : 0 < w) (hA : 0 < A) :
    ∃ ι : ℝ, 0 < ι ∧ ∀ (P : OrientedThreeStage.{u}) (g : P.Metric) (p : P.Carrier)
      (r : ℝ), 0 < r →
      (∀ y ∈ riemannianBallOf g p r, SectionalBoundedBelowAt g y (-(r^2)⁻¹)) →
      ENNReal.ofReal (w*r^3) ≤ DifferentialGeometry.Geometry.Collapse.ballVolume g p r →
      (∀ y ∈ riemannianBallOf g p r, Real.sqrt (normSq0S g y 4 (metricRm04At g y)) ≤ A/r^2) →
      ∀ x ∈ riemannianBallOf g p (r/4), HasInjRadiusAt (pointedStage P g p) x (ι*r) := by
  let δ := min (1/8 : ℝ) (1/(1+A))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδeighth : δ ≤ 1/8 := min_le_left _ _
  have hδhalf : δ ≤ 1/2 := by linarith
  have hδA : δ^2*A ≤ 1 := by
    have hprod := (le_div_iff₀ (show 0 < 1+A by positivity)).mp
      (show δ ≤ 1/(1+A) from min_le_right _ _)
    calc δ^2*A = δ*(δ*A) := by ring
      _ ≤ δ*1 := mul_le_mul_of_nonneg_left (by linarith only [hprod,hδ]) hδ.le
      _ ≤ 1 := by linarith
  let κ := w*Real.exp (-3)/8^3
  have hκ : 0 < κ := by dsimp [κ]; positivity
  obtain ⟨η,hη,localInj⟩ :=
    DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn.local_metric_injectivity
      (I := ThreeModel) hκ
  refine ⟨η*δ, mul_pos hη hδ, ?_⟩
  intro P g p r hr sec volume curvature x hx
  have dim : Module.finrank ℝ ThreeSpace = 3 := by simp
  have ht := mul_pos hδ hr
  have ht' : δ*r ≤ r/2 := by linarith only [mul_le_mul_of_nonneg_right hδhalf hr.le]
  have complete := RiemannianMetricComplete.of_compact g
  have vol := VolumeComparison.riemannianBallOf_volume_lower_of_nearby_center
    g complete p x hr ht ht' hx sec (by simpa only [dim,DifferentialGeometry.Geometry.Collapse.ballVolume] using volume)
  have vol' : ENNReal.ofReal (κ*(δ*r)^Module.finrank ℝ ThreeSpace) ≤
      DifferentialGeometry.Geometry.Collapse.ballVolume g x (δ*r) := by
    norm_num only [dim, Nat.reduceSub, Nat.cast_ofNat, show -3*(2:ℝ)/2 = -3 by norm_num] at vol ⊢
    simpa only [DifferentialGeometry.Geometry.Collapse.ballVolume,κ, show (8:ℝ)^3 = 512 by norm_num] using vol
  have normOnFive : ∀ y ∈ riemannianBallOf g x (5*(δ*r)),
      (δ*r)^4 * normSq0S g y 4 (metricRm04At g y) ≤ 1 := by
    intro y hy
    have hy' : y ∈ riemannianBallOf g p r := by
      change riemannianEDistOf g p y < ENNReal.ofReal r
      calc riemannianEDistOf g p y ≤ riemannianEDistOf g p x + riemannianEDistOf g x y :=
          riemannianEDistOf_triangle g p x y
        _ < ENNReal.ofReal (r/4) + ENNReal.ofReal (5*(δ*r)) := ENNReal.add_lt_add hx hy
        _ ≤ ENNReal.ofReal r := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by linarith only [mul_le_mul_of_nonneg_right hδeighth hr.le,hr])
    have hnorm := curvature y hy'
    have hN := normSq0S_nonneg g y 4 (metricRm04At g y)
    have htest : (δ*r)^2*Real.sqrt (normSq0S g y 4 (metricRm04At g y)) ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left hnorm (sq_nonneg _)).trans ?_
      rw [mul_pow]
      calc δ^2*r^2*(A/r^2) = δ^2*A := by field_simp
        _ ≤ 1 := hδA
    have hsquare := pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)) htest 2
    rw [mul_pow,Real.sq_sqrt hN] at hsquare
    convert hsquare using 1 <;> ring
  have norm y (hy : y ∈ riemannianBallOf g x (δ*r)) :=
    normOnFive y (riemannianBallOf_mono g x (by linarith only [ht] : δ*r ≤ 5*(δ*r)) hy)
  apply hasInjRadiusAt_of_expMap_injOn (pointedStage P g p) x (mul_pos (mul_pos hη hδ) hr)
  rw [mul_assoc]
  with_unfolding_all exact localInj P.Carrier g complete x (δ*r) ht norm vol'

end TerminalInjectivity

/-- The terminal stage has the same curvature bound as the common material
flow everywhere on its doubled domain. This uses metric pullback at the top
time and the identity of its stage map. -/
theorem terminal_curvature_on_domain {H : ObservedHistory.{u}} {t : Icc (0:ℝ) H.horizon}
    {p : (H.stageAt t).Carrier} {r τ C : ℝ} (W : BackwardChart H t p r τ C)
    (hC : 0 < C) (x : W.domain) :
    curvDerivNorm 0 (H.stageMetric (H.activeStage t) t) x.val ≤ C/r^2 := by
  let j : H.StageInterval (H.activeStage W.start) (H.activeStage t) :=
    ⟨H.activeStage t, H.activeStage_mono W.start_le, le_rfl⟩
  have ht : t.val ∈ Icc W.start.val t.val := ⟨W.start_le,le_rfl⟩
  have hcmp := derivative_on_stage W j t ht (H.activeStage_mem t) 0 x
  change curvDerivNorm 0 (W.flow.base.metric t) x =
    curvDerivNorm 0 (H.stageMetric (H.activeStage t) t) (W.stageMap j x) at hcmp
  rw [show W.stageMap j x = x.val from W.terminal_map x] at hcmp
  rw [← hcmp, curvDerivNorm, FILL910.curvDerivNormSq_zero_eq_normSq0S_metricRm04At,
    Real.sqrt_le_left (div_nonneg hC.le (sq_nonneg r))]
  have bound := W.rm_bound t ht x
  have heq : W.flow.base.rm04 t x = metricRm04At (W.flow.base.metric t) x :=
    metricRm04_apply (W.flow.base.metric t) x
  simpa only [heq] using bound

/-- A fixed positive normalized radius eventually exceeds every recent cutoff by
the required factor. The relative radius estimate remains valid even at times
when several components were cut. -/
private theorem recent_cutoffs_at_fixed_radius {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : GC.Interface.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    {L α : ℝ} (hL : 0 < L) (hα : 0 < α) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      ∀ n (i : Fin (F.tower.history n).eventCount),
        (F.tower.history n).time i.succ ∈ Icc (T/2) T →
        ∀ h, L * (Hp.records n i).nominalRadius h ≤ α * Real.sqrt T := by
  let D := Hp.parameters.neckRadius 0
  have hD : 0 < D := Hp.parameters.neckRadius_pos 0 le_rfl
  let η := α/(L*D)
  obtain ⟨B, _, cut⟩ := Hp.recent_cutoff_smallness η (div_pos hα (mul_pos hL hD))
  refine ⟨max B 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro T hT n i hi h
  have hone : 1 ≤ T := (le_max_right _ _).trans hT
  have hT₀ := zero_le_one.trans hone
  have hrad : Hp.parameters.neckRadius T ≤ D :=
    Hp.radius_antitone (mem_Ici.mpr (le_refl (0:ℝ))) (mem_Ici.mpr hT₀) hT₀
  have hbound := cut T ((le_max_left _ _).trans hT) n i hi h
  calc L*(Hp.records n i).nominalRadius h ≤ L*(η*D) :=
      mul_le_mul_of_nonneg_left (hbound.trans (mul_le_mul_of_nonneg_left hrad
        (div_pos hα (mul_pos hL hD)).le)) hL.le
    _ = α := by dsimp [η]; field_simp
    _ ≤ α*Real.sqrt T := le_mul_of_one_le_right hα.le (by simpa using Real.sqrt_le_sqrt hone)

/-- At fixed radius α in the late normalized metric, curvature and one measured
volume on the terminal ball suffice. In translated normalized time the common
flow is smooth on [-τ α²,0]. In time u=v/T, all corresponding stage points
have uniform normalized curvature derivatives on [1−τ α²/2,1]. -/
theorem normalized_original_mark_window
    {P : OrientedThreeStage.{u}} {g : P.Metric} {F : GC.Interface.RawSurgery P g} {δ : ℝ → ℝ}
    (E : Ch11.EnhancedSurgeryProfile_C11E F δ)
    (hdec : ∀ e : ℝ, 0 < e → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < e) {w : ℝ} (hw : 0 < w) :
    ∃ b τ C ι : ℝ, ∃ hτ : 0 < τ, 0 < b ∧ 0 < C ∧ 0 < ι ∧ τ*b^2 < 1/2 ∧
      ∀ α : ℝ, 0 < α → α ≤ b → ∃ T₀ : ℝ, 0 < T₀ ∧
      ∀ (s : RegularSlice F.observation), T₀ ≤ s.time →
      ∀ p : (s.history.stageAt (sliceTop_S8 s)).Carrier,
        let gT := s.history.stageMetric (s.history.activeStage (sliceTop_S8 s)) s.time
        let gN := scaleMetric s.time⁻¹ (inv_pos.mpr s.positive) gT
        (∀ x ∈ riemannianBallOf gN p α, SectionalBoundedBelowAt gN x (-(α^2)⁻¹)) →
        ENNReal.ofReal (w*α^3) ≤ DifferentialGeometry.Geometry.Collapse.ballVolume gN p α →
        ∃ W : BackwardChart s.history (sliceTop_S8 s) p (α*Real.sqrt s.time) τ C,
          (W.domain : Set _) = riemannianBallOf gN p (2*α) ∧
          IsSolutionOn (W.flow.parabolicClosedWindow s.time s.time⁻¹ (τ*α^2)
            (inv_pos.mpr s.positive) (mul_nonneg hτ.le (sq_nonneg α))) ∧
          (∀ x ∈ riemannianBallOf gN p (α/4),
            HasInjRadiusAt (pointedStage (s.history.stageAt (sliceTop_S8 s)) gN p) x (ι*α)) ∧
          ∀ (m : ℕ) (u : ℝ), u ∈ Icc (1-τ*α^2/2) 1 →
            ∀ (j : s.history.StageInterval (s.history.activeStage W.start)
              (s.history.activeStage (sliceTop_S8 s))), s.time*u ∈ s.history.stageDomain j.val →
            ∀ x : W.domain, x.val ∈ riemannianBallOf gN p α →
              curvDerivNorm m (scaleMetric s.time⁻¹ (inv_pos.mpr s.positive)
                (s.history.stageMetric j.val (s.time*u))) (W.stageMap j x) ≤
                windowShiConstant τ C m/α^(m+2) := by
  obtain ⟨T, L, b, τ, C, hT, hL, hb, hτ, hC, hfit, regular⟩ :=
    backward_smooth_flow_at_original_mark E hdec hw
  obtain ⟨ι, hι, interiorInjectivity⟩ := injectivity_on_inner_quarter.{u} hw hC
  refine ⟨b, τ, C, ι, hτ, hb, hC, hι, hfit, ?_⟩
  intro α hα hαb
  obtain ⟨Tcut, _, hcut⟩ := recent_cutoffs_at_fixed_radius E.toAnalyticSurgeryProfile
    (zero_lt_one.trans_le hL) hα
  refine ⟨max T Tcut, hT.trans_le (le_max_left _ _), ?_⟩
  intro s hs p gT gN lower volume
  let r := α*Real.sqrt s.time
  have hTpos := s.positive
  have hroot := Real.sqrt_pos.mpr hTpos
  have hr : 0 < r := mul_pos hα hroot
  have hr2 : r^2 = α^2*s.time := by dsimp [r]; rw [mul_pow, Real.sq_sqrt hTpos.le]
  have hscale (c : ℝ) : Real.sqrt s.time⁻¹ * (c*Real.sqrt s.time) = c := by
    rw [Real.sqrt_inv]; field_simp
  have ball (c : ℝ) : riemannianBallOf gN p c = riemannianBallOf gT p (c*Real.sqrt s.time) := by
    simpa only [hscale c] using
      riemannianBallOf_scaleMetric s.time⁻¹ (inv_pos.mpr hTpos) gT p (c*Real.sqrt s.time)
  have physicalLower : ∀ x ∈ riemannianBallOf gT p r, SectionalBoundedBelowAt gT x (-(r^2)⁻¹) := by
    intro x hx
    have hx' : x ∈ riemannianBallOf gN p α := by rwa [ball α]
    have bounds := (DifferentialGeometry.Geometry.Collapse.sectionalBoundedBelowAt_scaleMetric_iff
      (inv_pos.mpr hTpos)).mp (lower x hx')
    convert bounds using 1
    rw [hr2,mul_inv_rev]; ring
  have physicalVolume : ENNReal.ofReal (w*r^3) ≤ DifferentialGeometry.Geometry.Collapse.ballVolume gT p r := by
    apply (DifferentialGeometry.Geometry.Collapse.le_ballVolume_scaleMetric_iff
      (show Module.finrank ℝ ThreeSpace = 3 by simp) s.time⁻¹ (inv_pos.mpr hTpos)).mp
    simpa only [r, hscale α] using volume
  obtain ⟨W, derivatives⟩ := regular s ((le_max_left _ _).trans hs) p r hr
    (mul_le_mul_of_nonneg_right hαb hroot.le) physicalLower physicalVolume
    (hcut s.time ((le_max_right _ _).trans hs))
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · rw [W.domain_eq,ball]
    congr 1
    dsimp [r]; ring
  · apply isSolutionOn_parabolicClosedWindow W.flow W.equation
    · intro v hv
      refine ⟨?_,hv.2⟩
      rw [W.start_eq]
      change s.time-τ*r^2 ≤ v
      simpa only [hr2, div_inv_eq_mul, mul_assoc] using hv.1
    · intro v hv
      refine ⟨?_,hv.2⟩
      rw [W.start_eq]
      change s.time-τ*r^2 < v
      simpa only [hr2, div_inv_eq_mul, mul_assoc] using hv.1
  · apply interiorInjectivity _ gN p α hα lower volume
    intro y hy
    have hyU : y ∈ W.domain := by
      rw [← SetLike.mem_coe,W.domain_eq]
      exact riemannianBallOf_mono _ _ (by linarith : r ≤ 2*r) ((ball α) ▸ hy)
    rw [← FILL910.curvDerivNormSq_zero_eq_normSq0S_metricRm04At, ← curvDerivNorm]
    have phys := terminal_curvature_on_domain W hC ⟨y,hyU⟩
    change curvDerivNorm 0 gT y ≤ C/r^2 at phys
    rw [← curvatureDerivativeNorm_eq_curvDerivNorm] at phys ⊢
    rw [curvatureDerivativeNorm_scaleMetric_inv _ s.time s.positive]
    refine (mul_le_mul_of_nonneg_left phys (pow_nonneg hroot.le _)).trans_eq ?_
    change Real.sqrt s.time^2*(C/r^2) = C/α^2
    rw [Real.sq_sqrt hTpos.le,hr2]
    field_simp [hTpos.ne',hα.ne']
  · intro m u hu j hj x hx
    have hv : s.time*u ∈ Icc (s.time-(τ/2)*r^2) s.time := by
      constructor
      · have h := mul_le_mul_of_nonneg_left hu.1 hTpos.le
        rw [hr2]; linarith only [h]
      · simpa only [mul_one] using mul_le_mul_of_nonneg_left hu.2 hTpos.le
    have hphys := derivatives m (s.time*u) hv j hj x ((ball α) ▸ hx)
    rw [← curvatureDerivativeNorm_eq_curvDerivNorm] at hphys ⊢
    rw [curvatureDerivativeNorm_scaleMetric_inv _ s.time s.positive]
    refine (mul_le_mul_of_nonneg_left hphys (pow_nonneg hroot.le _)).trans_eq ?_
    dsimp [r]
    rw [mul_pow]; field_simp [hroot.ne', hα.ne']

/-- Choose the surgical flow from an initial metric on a closed oriented
three-stage. The chosen flow works simultaneously for all volume fractions w.
The radius, time threshold and spatial regularity constants are then chosen
in the order stated. This is an existence assertion for flows through surgery. -/
theorem normalized_windows_from_initial_metric (P : OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ (δ : ℝ → ℝ) (F : GC.Interface.RawSurgery P g),
      AntitoneOn δ (Ici 0) ∧
      (∀ e : ℝ, 0 < e → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < e) ∧
      ∀ w : ℝ, 0 < w →
    ∃ b τ C ι : ℝ, ∃ hτ : 0 < τ, 0 < b ∧ 0 < C ∧ 0 < ι ∧ τ*b^2 < 1/2 ∧
      ∀ α : ℝ, 0 < α → α ≤ b → ∃ T₀ : ℝ, 0 < T₀ ∧
      ∀ (s : RegularSlice F.observation), T₀ ≤ s.time →
      ∀ p : (s.history.stageAt (sliceTop_S8 s)).Carrier,
        let gT := s.history.stageMetric (s.history.activeStage (sliceTop_S8 s)) s.time
        let gN := scaleMetric s.time⁻¹ (inv_pos.mpr s.positive) gT
        (∀ x ∈ riemannianBallOf gN p α, SectionalBoundedBelowAt gN x (-(α^2)⁻¹)) →
        ENNReal.ofReal (w*α^3) ≤ DifferentialGeometry.Geometry.Collapse.ballVolume gN p α →
        ∃ W : BackwardChart s.history (sliceTop_S8 s) p (α*Real.sqrt s.time) τ C,
          (W.domain : Set _) = riemannianBallOf gN p (2*α) ∧
          IsSolutionOn (W.flow.parabolicClosedWindow s.time s.time⁻¹ (τ*α^2)
            (inv_pos.mpr s.positive) (mul_nonneg hτ.le (sq_nonneg α))) ∧
          (∀ x ∈ riemannianBallOf gN p (α/4),
            HasInjRadiusAt (pointedStage (s.history.stageAt (sliceTop_S8 s)) gN p) x (ι*α)) ∧
          ∀ (m : ℕ) (u : ℝ), u ∈ Icc (1-τ*α^2/2) 1 →
            ∀ (j : s.history.StageInterval (s.history.activeStage W.start)
              (s.history.activeStage (sliceTop_S8 s))), s.time*u ∈ s.history.stageDomain j.val →
            ∀ x : W.domain, x.val ∈ riemannianBallOf gN p α →
              curvDerivNorm m (scaleMetric s.time⁻¹ (inv_pos.mpr s.positive)
                (s.history.stageMetric j.val (s.time*u))) (W.stageMap j x) ≤
                windowShiConstant τ C m/α^(m+2) := by
  obtain ⟨δ,F,anti,dec,⟨E⟩⟩ := Ch11.a12EnhancedConclusion_of_full_C11F
    (exists_surgery_with_decaying_accuracy_enhanced P g)
  exact ⟨δ,F,anti,dec,fun _ hw => normalized_original_mark_window E dec hw⟩

end RicciFlow.Book.OriginalMark
