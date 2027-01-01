/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupEntropyRadius
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupPositiveMass
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupPastTests
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashFirstBlowupStage

/-! # Original sequence smooth convergence at every interior steady point -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open RicciFlow.Bamler.Entropy
open scoped Topology Manifold ContDiff ENNReal NNReal
namespace BryantBlueprint.SmoothCylindricalModel
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
    (H : SmoothCylindricalModel g f) {S : ClosedFlowSource.{u}}
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))} (hB : IsFiniteTimeBlowupPair S.flow P)
    (hdom : Iio (0 : ℝ) ⊆ P.times) (e : SliceCoordinates M (P.flow.restrict hdom))
    (he : IsGeometricPresentation e (fun _ => riemannianEDistOf g) (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x +
        g.inner x (gradFun g f x) (gradientFun g u x)))
variable {a b : ℝ} (hb : b ∈ P.times) (q : P.flow.Slice ⟨b, hb⟩)
  (hW : Ioc a b ⊆ P.times) (hT : IsGreatest (Ioc a b) b)
local notation "Q" => P.closedPointedPast (Subtype.mk b hb) q hW hT


attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
local notation "ν" => P.closedPointedPastMeasure (Subtype.mk b hb) q hW hT

include H hB he in
/-- Every point in the interior band is in a chart of genuine smooth convergence of
the first original closed blowups. The single atlas is chosen before the point. -/
theorem firstBlowup_mem_chart_of_steady
    {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)} {l : ℕ → ℝ≥0}
    [∀ n, NeZero (l n)] {B : FirstBlowupSlab S t p l a b}
    {q₀ : (Q).flow.Slice ⟨b, B.greatest.1⟩} (D : B.RadiusAtlas ν q₀)
    (z : (Q).flow.SpaceTime) (hzlo : a + 1 < (z.time : ℝ)) (hz : (z.time : ℝ) < b) :
    0 < D.2.2.radius z ∧ ∃ i, z ∈ range (D.2.2.chart i).lim.toSpaceTime := by
  let Ps := B.nativePairs B.rescaled ν D.1
  let A := D.2.2
  let d₀ (i : ℕ) : (Ps (some i)).flow.SpaceTime :=
    ⟨z.time, Classical.choice ((Ps (some i)).nonempty_slice z.time)⟩
  obtain ⟨xs,hx⟩ := A.setting.exists_pointConvergesWithin_extend z d₀
  obtain ⟨ε,hε,hε1,hreg⟩ := D.exists_entropy_radius_test
  let m := 2-ε/2
  let V := 4+4*(b-a)
  have hm : 0 ≤ m := by dsimp [m]; linarith
  have hm2 : m < 2 := by dsimp [m]; linarith
  obtain ⟨G,J,hcal,lo,hi,hlo,hhi,hhi',hpass⟩ :=
    H.exists_closedPast_two_test_interval hB hdom e he hb q hW hT z V hm hm2 hzlo
  have ha : a + 1 < lo := (le_max_right a (a+1)).trans_lt hlo
  have hab : a < lo := (lt_add_one a).trans ha
  let d := (z.time : ℝ)-hi
  have hd : 0 < d := sub_pos.mpr hhi'
  let x := extend (P := Ps) z xs
  let N (i : ℕ) := pointedNashEntropy (B.metric (D.1 i))
    (B.normalizedKernel (D.1 i) (B.kernel (D.1 i))) (((xs i).time : ℝ)-d)
    (xs i).time (xs i).point.val
  have hv := D.ae_positive_density_and_chart (A.setting.hConcentrated none) ha hhi.le
    (hhi'.trans hz)
  have hN : ∀ᶠ i in atTop, m-(4:ℕ)/2 < N i := by
    apply eventually_nash_gt_of_past_test_window A.setting x hx 4 A.chart hcal hhi hd.le
      (show hi + d ≤ (x none).time by change hi + ((z.time : ℝ)-hi) ≤ z.time; linarith)
      (fun _ h => ⟨hab.trans h.1,h.2.le.trans (hhi'.trans hz).le⟩) N
    · filter_upwards [ae_restrict_of_ae hv, ae_restrict_mem (μ := volume) measurableSet_Ioo]
        with s hs hst
      intro hsQ hlt
      exact ⟨hs hsQ (Ioo_subset_Icc_self hst) z hlt,hpass ⟨s,hsQ⟩ hst hlt⟩
    · intro i s _ h
      exact B.memLp_intrinsic_potential B.rescaled (D.1 i) (xs i) s h
    · intro s hs
      apply Eventually.of_forall
      intro i hsdom hsx
      have hw : s-1 ∈ Ioc a b := ⟨by linarith [hs.1],by linarith [hsdom.2]⟩
      exact (B.variance_intrinsic_potential_le_wait B.rescaled (D.1 i) (xs i)
        ⟨s,hsdom⟩ hsx hw).trans
        (by dsimp only [V]; linarith [hsdom.1])
    · intro s _
      exact Eventually.of_forall fun i hsdom h hgap =>
        B.intrinsic_nash_le_original_of_gap B.rescaled (D.1 i) (xs i) ⟨s,hsdom⟩ h hd hgap.le
  have hr : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have hrs := Real.sq_sqrt hd.le
  have hN' : ∀ᶠ i in atTop, -ε ≤ N i := hN.mono fun i hi => le_of_lt (lt_of_le_of_lt
    (by dsimp [m]; norm_num; linarith) hi)
  obtain ⟨hbound,hchart⟩ := hreg z hz xs hx (Real.sqrt d) hr
    (by rw [hrs]; dsimp [d]; linarith) (by simpa only [hrs,N] using hN')
  exact ⟨(ENNReal.ofReal_pos.mpr (mul_pos hε hr)).trans_le hbound,hchart⟩

end BryantBlueprint.SmoothCylindricalModel
