/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StationaryCenterLocalization
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupSliceCoordinates
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MarkedStationaryPast

/-! # A fixed concentration ball when the retained slice approaches a marked time -/
set_option autoImplicit false
noncomputable section
open Set Filter TopologicalSpace Function MeasureTheory Metric Manifold DifferentialGeometry Bamler
open Bamler.MetricFlow Bamler.MetricFlowPair DifferentialGeometry.Geometry
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Topology Manifold ContDiff NNReal ENNReal
universe u v
namespace BryantBlueprint.SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    [T2Space M] [MeasurableSpace M] [BorelSpace M] {g : SmoothRiemannianMetric I₄ M}
    {G : MetricFlow.{v} (Iio (0 : ℝ))} {L : (M → ℝ) → M → ℝ}
    {e : SliceCoordinates M G}
    (he : IsGeometricPresentation e (fun _ => riemannianEDistOf g)
      (ContMDiff I₄ 𝓘(ℝ) ∞) (fun _ => L))

include he in
/-- At a selected earlier time, fix its center in the steady coordinates. Its same
spatial ball still has a strict majority of the pole law on an entire interval
immediately to the past. The interval may be shrunk after fixing the center. -/
theorem exists_prior_center_mass_interval (b : Iio (0 : ℝ)) (x : M) (s : Iio (b : ℝ))
    {H : ℝ≥0} (hH : 0 < H) (z : G.Slice (pastSliceTime b s))
    (hz : G.IsHCenter H (pastSliceTime b s) b s.property.le (e b x) z)
    {lo : ℝ} (hlo : lo < s) :
    let r := Real.sqrt (64 * ((H : ℝ) * ((b : ℝ) - s)))
    let y := (e (pastSliceTime b s)).symm z
    ∃ w : ℝ, lo < w ∧ w < s ∧ ∀ t : Iio (b : ℝ), (t : ℝ) ∈ Ioo w s →
      1 / 2 < (backwardProbabilityIn e b x t : Measure M) (riemannianBallOf g y r) := by
  intro r y
  let : MetrizableSpace M := (e b).isEmbedding.metrizableSpace
  let U := centerBallIn e H b s z
  have hU : IsOpen U := isOpen_ball.preimage (e (pastSliceTime b s)).continuous
  have ht := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    ((continuous_backwardProbabilityIn he b x).continuousAt (x := s)) hU
  have hnear := eventually_lt_of_lt_liminf
    ((half_lt_backwardProbabilityIn_centerBall e b x hH s z hz).trans_le ht)
  obtain ⟨δ,hδ,hclose⟩ := Metric.eventually_nhds_iff.mp hnear
  obtain ⟨w,hlo',hws⟩ := exists_between (max_lt hlo (sub_lt_self (s : ℝ) hδ))
  refine ⟨w,(le_max_left ..).trans_lt hlo',hws,fun t ht => ?_⟩
  have hd : dist t s < δ := by
    change |(t : ℝ) - s| < δ
    rw [abs_of_neg (sub_neg.mpr ht.2)]
    linarith [(le_max_right lo ((s : ℝ)-δ)).trans_lt hlo',ht.1]
  have h := hclose hd
  have hEq : U = riemannianBallOf g y r := centerBallIn_eq he H b s z
  exact hEq ▸ h

omit [T2Space M] in
/-- The marked first-limit probability of a metric ball agrees exactly with the
actual stationary transition probability of its intrinsic physical ball. -/
theorem markedPast_ball_mass
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))} (hdom : Iio (0 : ℝ) ⊆ P.times)
    {e₀ : SliceCoordinates M (P.flow.restrict hdom)}
    (he₀ : IsGeometricPresentation e₀ (fun _ => riemannianEDistOf g) (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ => L)) (b : Iio (0 : ℝ)) (x : M) {a : ℝ}
    (hW : Ioc a (b : ℝ) ⊆ P.times) (hT : IsGreatest (Ioc a (b : ℝ)) b)
    (s : Ioc a (b : ℝ)) (hs : (s : ℝ) < b) (y : M) (r : ℝ) :
    let pt : P.times := ⟨b,hdom b.2⟩
    let Q := P.closedPointedPast pt (e₀ b x) hW hT
    let E := SmoothCylindricalModel.strictPastSliceEquiv hdom e₀ pt.2 (e₀ b x) hW hT s hs
    (Q.conjugate.probability s : Measure _) (ball (E y) r) =
      (backwardProbabilityIn e₀ b x ⟨s,hs⟩ : Measure M) (riemannianBallOf g y r) := by
  intro pt Q E
  let J := markedPastCoordinates hdom e₀ b x hW hT s hs
  let μ := (Q.conjugate.probability s).toMeasure
  have hmap : μ.map J = _ := map_markedPastCoordinates hdom e₀ b x hW hT s hs
  rw [← hmap,J.measurableEmbedding.map_apply]
  apply congrArg μ
  ext z
  change dist z (E y) < r ↔ riemannianEDistOf g y (J z) < ENNReal.ofReal r
  rw [dist_comm,← edist_lt_ofReal,← he₀.distance ⟨s,hs.trans b.2⟩ y (J z)]
  let st : Iio (0 : ℝ) := ⟨s,hs.trans b.2⟩
  change edist (e₀ st y) z.val < _ ↔ edist (e₀ st y) (e₀ st ((e₀ st).symm z.val)) < _
  exact iff_of_eq (congrArg (fun p : (P.flow.restrict hdom).Slice st =>
    edist (e₀ st y) p < ENNReal.ofReal r) ((e₀ st).apply_symm_apply z.val).symm)

end BryantBlueprint.SphericalEnd
