/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupRadiusAtlas
import RicciFlow.Bamler.Volume.NoncollapseInterval
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.TerminalBall
import DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius.Local
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.InjectivityRadius

/-! # Local curvature and injectivity bounds from actual first-blowup radii -/

noncomputable section
open Set Filter Function MeasureTheory Bamler Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler.MetricFlow Bamler.MetricFlow.Correspondence Bamler.MetricFlow.SmoothConvergence
open Bamler.MetricFlowPair Bamler.SmoothFlow RicciFlow.Bamler.Structure RicciFlow.Bamler.Volume
open RicciFlow.Bamler.Regularity
open Metric DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Integral.Measure RicciFlow.Bamler.Volume
open scoped Topology NNReal ENNReal ContDiff Manifold
universe u
namespace BryantBlueprint.FirstBlowupSlab
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)}
  {l : ℕ → ℝ≥0} [∀ n, NeZero (l n)] {a b : ℝ} (B : FirstBlowupSlab S t p l a b)
private local instance : NeZero (Module.finrank ℝ (Euc 4)) := ⟨by simp [Euc]⟩

/-- The pointed finite-stage spatial metric uses the original four-manifold. -/
def pointedMetric (n : ℕ) (s : ℝ) (p₀ : S.Space) : PointedRiemannianManifold 𝓘(ℝ, Euc 4) :=
  { M := S.Space, basepoint := p₀, metric := B.metric n s }

/-- Each pointed finite-stage metric is complete because its original manifold is compact. -/
theorem pointedMetric_complete (n : ℕ) (s : ℝ) (p₀ : S.Space) :
    MetricComplete (B.pointedMetric n s p₀) :=
  (RiemannianMetricComplete.of_compact (B.metric n s)).complete

/-- Shi's local estimates convert a positive two-sided original curvature radius
into bounds on every spatial curvature derivative, uniform in the stage and center. -/
theorem exists_curvatureJet_bound_of_radius (s : Ioc a b) {r : ℝ} (hr : 0 < r) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (x : S.Space),
      ENNReal.ofReal r < curvatureRadius (B.solution n) x s →
        curvDerivNorm m (B.metric n s) x ≤ C := by
  let τ := min (r ^ 2) (((s : ℝ) - a)/2)
  have hτ : 0 < τ := lt_min (sq_pos_of_pos hr) (half_pos (sub_pos.mpr s.2.1))
  have hτr : τ ≤ r^2 := min_le_left ..
  let c := (s : ℝ)-τ
  have hc : a < c := by dsimp only [c]; linarith [min_le_right (r^2) (((s : ℝ)-a)/2),s.2.1]
  have hcs : c < (s : ℝ) := sub_lt_self _ hτ
  have hsub : Icc c (s : ℝ) ⊆ B.interval.carrier := fun _ h => ⟨hc.trans_le h.1,h.2.trans s.2.2⟩
  have hreg : Ioo c (s : ℝ) ⊆ B.interval.regular := fun _ h => ⟨hc.trans h.1,h.2.trans_le s.2.2⟩
  let K := r⁻¹ ^ 2
  have hK : 0 < K := by dsimp [K]; positivity
  let bound := shiLocalUniformBound (Module.finrank ℝ (Euc 4)) m (K * (((s : ℝ)-c)/4))
    (((r/2)/(4 * Real.exp ((Module.finrank ℝ (Euc 4) : ℝ)^2*K*((s : ℝ)-c)))) *
      Real.sqrt K / (4 * Real.exp ((Module.finrank ℝ (Euc 4) : ℝ)^2*K*(((s : ℝ)-c)/4))))
    * K / Real.sqrt (((s : ℝ)-c)/4)^m
  refine ⟨max 0 bound,le_max_left ..,?_⟩
  intro n x hx
  have h := isCurvatureRadius_of_lt (B.solution n) hr hx
  have hcurv (t : ℝ) (ht : t ∈ Icc c (s : ℝ)) (y : S.Space)
      (hy : y ∈ riemannianClosedBallOf (B.metric n s) x (r/2)) :
      curvDerivNormSq 0 (B.metric n t) y ≤ K^2 := by
    have habs : |t-(s : ℝ)| ≤ r^2 := by
      rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]
      linarith [ht.1,show c = (s : ℝ)-τ from rfl]
    have hd : riemannianEDistOf (B.metric n s) x y < ENNReal.ofReal r :=
      hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (half_pos hr).le).mpr
        (half_lt_self hr))
    exact Real.sqrt_le_iff.mp (show curvDerivNorm 0 (B.metric n t) y ≤ K from
      h.2 t (hsub ht) habs y hd) |>.2
  have hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn (B.solution n).base.metric
      B.interval.carrier := B.ricci n
  have hS : IsSolutionOn (B.solution n) :=
    hflow.isSolutionOn_of_ordConnected ordConnected_Ioc hcs hsub
  have hcomp := (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf
    (B.metric n s) x (r/2)).isCompact
  have hshi := shi_curvDerivNorm_on_terminal_ball (B.solution n) hS hcs hK (half_pos hr)
    hsub hreg x hcomp hcurv m s ⟨by linarith,le_rfl⟩ x
    (show x ∈ riemannianClosedBallOf (B.metric n s) x _ by
      simp [riemannianClosedBallOf,riemannianEDistOf_self])
  exact le_trans hshi (le_max_right 0 bound)

/-- The uniform original Nash floor and the geometric radius lower bound give a
uniform injectivity scale in the rescaled closed metric at each such point. -/
theorem exists_injectivity_bound_of_radius (s : Ioc a b) {r : ℝ} (hr : 0 < r) :
    ∃ η : ℝ, 0 < η ∧ ∀ n (m x : S.Space), ENNReal.ofReal r < curvatureRadius (B.solution n) x s →
      HasInjRadiusAt (B.pointedMetric n s m) x η := by
  let : PathConnectedSpace S.Space := S.pathConnectedSpace (t 0) (p 0)
  let d := min (r/8) (Real.sqrt (((s : ℝ)-a)/2))
  have htime : 0 < ((s : ℝ)-a)/2 := half_pos (sub_pos.mpr s.2.1)
  have hd : 0 < d := lt_min (by positivity) (Real.sqrt_pos.mpr htime)
  have hdr : 4*d ≤ r := by dsimp [d]; linarith [min_le_left (r/8) (Real.sqrt (((s : ℝ)-a)/2))]
  have hsτ : a < (s : ℝ)-d^2 := by
    have hsq := (sq_le_sq₀ hd.le (Real.sqrt_nonneg _)).mpr (min_le_right (r/8)
      (Real.sqrt (((s : ℝ)-a)/2)))
    rw [Real.sq_sqrt htime.le] at hsq
    linarith [s.2.1]
  have hslab : Icc ((s : ℝ)-d^2) s ⊆ B.interval.carrier :=
    fun _ h => ⟨hsτ.trans_le h.1,h.2.trans s.2.2⟩
  let κ := noncollapseVolumeConstant 4 * Real.exp B.entropyFloor
  have hκ : 0 < κ := mul_pos (noncollapseVolumeConstant_pos 4) (Real.exp_pos _)
  obtain ⟨ι,hι,hcgt⟩ := local_metric_injectivity.{u} (I := 𝓘(ℝ, Euc 4)) hκ
  refine ⟨ι*d,mul_pos hι hd,?_⟩
  intro n m x hx
  have hfg : Module.finrank ℝ (Euc 4) = 4 := by simp [Euc]
  have hreg : interior B.interval.carrier ⊆ B.interval.regular := by
    change interior (Ioc a b) ⊆ Ioo a b
    rw [interior_Ioc]
  have hspace : ENNReal.ofReal (4*d) < curvatureRadius (B.solution n) x s :=
    (ENNReal.ofReal_le_ofReal hdr).trans_lt hx
  have hN := B.entropy n ((s : ℝ)-d^2) (hslab (left_mem_Icc.mpr (sub_le_self _ (sq_nonneg d))))
    s s.2 (sub_lt_self _ (sq_pos_of_pos hd)) x
  have hvol := volume_ball_ge_of_curvatureRadius_and_entropy_on_interval (B.solution n)
    ordConnected_Ioc hreg (B.ricci n) (B.rescaled n) hd le_rfl hslab (NeZero.pos _) x
    (by simpa only [hfg,Nat.cast_ofNat] using hspace)
    (Y := -B.entropyFloor) (by simpa only [neg_neg,solution] using hN)
  have hμ : IsFiniteMeasure (riemannianVolumeMeasure 𝓘(ℝ, Euc 4) S.Space (B.metric n s)) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  have hvol' : ENNReal.ofReal (κ * d ^ Module.finrank ℝ (Euc 4)) ≤
      riemannianVolumeMeasure 𝓘(ℝ, Euc 4) S.Space (B.metric n s) (riemannianBallOf
        (B.metric n s) x d) := by
    apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr
    simpa only [κ,hfg,neg_neg,sliceVolume,Measure.real,solution] using hvol
  refine hasInjRadiusAt_of_expMap_injOn (B.pointedMetric n s m) x (mul_pos hι hd)
    (hcgt S.Space (B.metric n s) (RiemannianMetricComplete.of_compact _) x d hd ?_ hvol')
  intro y hy
  have hbound := isCurvatureRadius_of_lt (B.solution n) hd
    ((ENNReal.ofReal_le_ofReal (show d ≤ 4*d by linarith)).trans_lt hspace)
  have hb := hbound.2 s s.2 (by simpa only [sub_self,abs_zero] using sq_nonneg d) y hy
  have hn := (Real.sqrt_le_iff.mp hb).2
  change Tensor0SBundle.normSq0S (B.metric n s) y 4 (metricRm04At (B.metric n s) y) ≤
    (d⁻¹^2)^2 at hn
  calc
    _ ≤ d^4 * (d⁻¹^2)^2 := mul_le_mul_of_nonneg_left hn (by positivity)
    _ = 1 := by field_simp

end BryantBlueprint.FirstBlowupSlab
