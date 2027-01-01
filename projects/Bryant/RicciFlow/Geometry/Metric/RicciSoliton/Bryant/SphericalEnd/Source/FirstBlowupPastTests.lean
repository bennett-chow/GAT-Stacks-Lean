/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ClosedPointedPastKernel
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashCanonicalSmallTime
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashWindowTransfer

/-! # Near-Euclidean tests in the actual terminally supported steady limit -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open Bamler.MetricFlow
open scoped Topology Manifold ContDiff ENNReal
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

include H hB he in
/-- At every interior pole, there is a positive interval of strictly earlier times
in any prescribed left neighborhood where both calibrated tests pass. -/
theorem exists_closedPast_two_test_interval (x : (Q).flow.SpaceTime)
    (V : ℝ) {m : ℝ} (hm₀ : 0 ≤ m) (hm : m < 2) {c : ℝ} (hc : c < x.time) :
    ∃ A B : BoundedPotentialTest, DetectMeanBound.{v} A B V m ∧ ∃ lo hi : ℝ,
      max a c < lo ∧ lo < hi ∧ hi < x.time ∧
        ∀ s : Ioc a b, (s : ℝ) ∈ Ioo lo hi → ∀ h : s < x.time,
          A.threshold < intrinsicEarlierTest (Q).flow 4 x s h A ∧
          B.threshold < intrinsicEarlierTest (Q).flow 4 x s h B := by
  let X : P.flow.SpaceTime := ⟨⟨x.time,hW x.time.2⟩,x.point.val⟩
  obtain ⟨A,B,hdet,hAB⟩ := H.exists_intrinsic_two_test_window hB hdom e he X V hm₀ hm
  obtain ⟨ε,hε,ht⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hAB
  have hl : max a c < (x.time : ℝ) := max_lt x.time.2.1 hc
  obtain ⟨lo,hlo,hlo'⟩ := exists_between
    (max_lt hl (sub_lt_self (x.time : ℝ) hε))
  obtain ⟨hi,hhi,hhi'⟩ := exists_between hlo'
  refine ⟨A,B,hdet,lo,hi,(le_max_left _ _).trans_lt hlo,hhi,hhi',?_⟩
  intro s hs h
  have hτ : 0 < (x.time : ℝ)-s := sub_pos.mpr h
  have hsε : (x.time : ℝ)-s < ε := by linarith [(le_max_right _ _).trans_lt hlo,hs.1]
  have htime : (X.time : ℝ)-((x.time : ℝ)-s) = s := by ring
  have hsP := hW s.2
  have hpassed (τ : ℝ) (hτ : 0 < τ) (hε : τ < ε) (r : P.times) (hr : r < X.time)
      (heq : (r : ℝ) = (X.time : ℝ)-τ) :
      A.threshold < intrinsicEarlierTest P.flow 4 X r hr A ∧
      B.threshold < intrinsicEarlierTest P.flow 4 X r hr B := by
    rcases r with ⟨r,hrP⟩
    change r = _ at heq
    subst r
    have hh := ht ⟨hτ,hε⟩ hrP hτ
    have hgap : (X.time : ℝ)-((X.time : ℝ)-τ) = τ := by ring
    simpa only [intrinsicEarlierTest,intrinsicEarlierPotential,Subtype.coe_mk,hgap] using hh
  have hI : P.times = Iio (0 : ℝ) := Subset.antisymm P.subset hdom
  have hleft (t : ℝ) (h : t ∈ P.times) : ∃ r ∈ P.times, r < t :=
    ⟨t-1,hdom ((sub_lt_self t zero_lt_one).trans (P.subset h)),sub_lt_self _ zero_lt_one⟩
  have hy (y : P.flow.Slice ⟨s,hsP⟩) : P.flow.IsRegularPoint ⟨⟨s,hsP⟩,y⟩ := by
    change _ ∈ P.flow.regularPart
    rw [H.physical_regularPart_eq_univ hB hdom e he]
    trivial
  have heq (G : BoundedPotentialTest) :
      intrinsicEarlierTest (Q).flow 4 x s h G = intrinsicEarlierTest P.flow 4 X ⟨s,hsP⟩ h G :=
    P.integral_regularPartHeatKernel_closedPointedPast hb q hW hT
      (by rw [hI]; exact ordConnected_Iio) hleft
      x s h hy (fun _ k => G.test (-Real.log (k / _)))
  rw [heq A, heq B]
  exact hpassed _ hτ hsε ⟨s,hsP⟩ h htime.symm

end BryantBlueprint.SmoothCylindricalModel
