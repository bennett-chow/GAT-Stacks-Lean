/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.RoundHeat
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.TensorHeat

/-! # Logarithmic time and the scalar trace on the round shrinking cylinder

In the horizontal trace equation the speed of scalar heat flow is
`1 / (4 * (1-t))`. The positive spectrum of the round three-sphere therefore
gives the exponent three quarters in Law, §3.1. The comparison with the
canonical heat semigroup uses only continuity up to the initial time. -/

noncomputable section
open Set MeasureTheory Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
namespace BryantLaw
private local instance : Fact (Module.finrank ℝ LinkAmbient = 3 + 1) := ⟨by simp [LinkAmbient]⟩
private local instance : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) := ⟨by simp⟩
private local instance : MeasurableSpace RoundLink := borel RoundLink
private local instance : BorelSpace RoundLink := ⟨rfl⟩
private local instance : IsFiniteMeasure roundLinkVolume :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace roundLinkMetric
private local instance : Nonempty RoundLink := ⟨⟨EuclideanSpace.single 0 (1 : ℝ), by
  simp [PiLp.norm_single]⟩⟩
local notation "g₃" => roundLinkMetric
local notation "SScalar" => C^∞⟮𝓡 3, RoundLink; ℝ⟯

/-- The mean has norm at most the pointwise initial bound. -/
theorem abs_sphericalMean_le (w : SmoothScalar g₃) {B : ℝ} (hb : ∀ x, |w.toFun x| ≤ B) :
    |sphericalMean w| ≤ B := by
  have : roundLinkVolume.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g₃
  have hm : 0 < roundLinkVolume.real univ := ENNReal.toReal_pos
    (isOpen_univ.measure_ne_zero roundLinkVolume univ_nonempty) (measure_ne_top _ _)
  rw [sphericalMean, abs_div, abs_of_pos hm, div_le_iff₀ hm]
  exact norm_integral_le_of_norm_le_const (μ := roundLinkVolume) (f := w.toFun)
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hb x))

/-- The initial centered trace has an L² bound independent of the datum. -/
theorem exists_centeredTrace_L2_bound :
    ∃ D ≥ 0, ∀ (w : SmoothScalar g₃) (B : ℝ), 0 ≤ B → (∀ x, |w.toFun x| ≤ B) →
      ‖smoothToLp g₃ (centeredTrace w)‖ ≤ D * B := by
  let L : C(RoundLink, ℝ) →L[ℝ] Lp ℝ 2 roundLinkVolume := ContinuousMap.toLp 2 roundLinkVolume ℝ
  refine ⟨2 * ‖L‖, by positivity, fun w B hB hb => ?_⟩
  let v : C(RoundLink, ℝ) := ⟨_, (centeredTrace w).smooth.continuous⟩
  have heq : smoothToLp g₃ (centeredTrace w) = L v := by
    apply Lp.ext
    rw [smoothToLp_apply]
    exact (MemLp.coeFn_toLp (centeredTrace w).memLp_two).trans
      (v.coeFn_toLp (p := 2) (𝕜 := ℝ) roundLinkVolume).symm
  have hv : ‖v‖ ≤ 2 * B := (ContinuousMap.norm_le _ (by positivity)).2 (fun x => by
    change |w.toFun x - sphericalMean w| ≤ _
    linarith [abs_sub (w.toFun x) (sphericalMean w), hb x, abs_sphericalMean_le w hb])
  rw [heq]
  exact (L.le_opNorm v).trans ((mul_le_mul_of_nonneg_left hv (norm_nonneg L)).trans_eq (by ring))

/-- Heat time elapsed from the slice `s` to the slice `t`. -/
def shrinkingHeatClock (s t : ℝ) : ℝ := (Real.log (1-s) - Real.log (1-t)) / 4

private theorem clock_deriv (s : ℝ) {t : ℝ} (ht : t < 1) :
    HasDerivAt (shrinkingHeatClock s) (4*(1-t))⁻¹ t := by
  refine (((((hasDerivAt_id t).const_sub 1).log (sub_pos.mpr ht).ne').const_sub
    (Real.log (1-s))).div_const 4).congr_deriv ?_
  simp only [id_eq]
  field_simp

private theorem clock_mono {s t u : ℝ} (htu : t ≤ u) (hu : u < 1) :
    shrinkingHeatClock s t ≤ shrinkingHeatClock s u := by
  unfold shrinkingHeatClock
  linarith [Real.log_le_log (sub_pos.mpr hu) (show 1-u ≤ 1-t by linarith)]

private theorem clock_pos {s t : ℝ} (hst : s < t) (ht : t < 1) :
    0 < shrinkingHeatClock s t := by
  unfold shrinkingHeatClock
  linarith [Real.log_lt_log (sub_pos.mpr ht) (show 1-t < 1-s by linarith)]

private theorem clock_decay {s t : ℝ} (hst : s ≤ t) (ht : t < 1) :
    Real.exp (-3 * shrinkingHeatClock s t) = ((1-t)/(1-s)) ^ (3/4 : ℝ) := by
  have hs := sub_pos.mpr (hst.trans_lt ht)
  have hp := sub_pos.mpr ht
  rw [Real.rpow_def_of_pos (div_pos hp hs), Real.log_div hp.ne' hs.ne']
  unfold shrinkingHeatClock
  congr 1
  ring

private theorem scalar_clock_comparison {s T : ℝ} (hs : s ≤ T) (hT : T < 1)
    (u v : ℝ → RoundLink → ℝ)
    (hc : ContinuousOn (fun p : ℝ × RoundLink => u p.1 p.2 - v p.1 p.2) (Icc s T ×ˢ univ))
    (h₀ : ∀ x, u s x ≤ v s x)
    (h : ∀ r ∈ Ioc s T, ∃ a b : SScalar, (∀ y, a y = u r y ∧ b y = v r y) ∧
      ∀ y, HasDerivWithinAt (fun t => u t y - v t y)
        ((4*(1-r))⁻¹ * (weightedLaplacian g₃ 0 a y - weightedLaplacian g₃ 0 b y))
        (Icc s T) r) (x : RoundLink) : u T x ≤ v T x := by
  apply sub_nonpos.mp
  apply le_initial_of_nonpos_at_max (u := fun r y => u r y - v r y) hs hc
    (fun y => sub_nonpos.mpr (h₀ y)) _ x
  intro r hr y hm
  obtain ⟨a,b,hab,hd⟩ := h r hr
  have heq : (⇑(a - b) : RoundLink → ℝ) = fun z => u r z - v r z :=
    funext fun z => congrArg₂ (· - ·) (hab z).1 (hab z).2
  have hmax : IsLocalMax (a - b : SScalar) y := by
    rw [heq]
    exact hm.isLocalMax (by simp)
  have hsign := BryantBlueprint.weightedLaplacian_nonpos_of_localMax g₃ 0 (a-b) hmax
  rw [sub_eq_add_neg, ← neg_one_smul ℝ b, weightedLaplacian_add,
    weightedLaplacian_const_smul] at hsign
  have hp : 0 < 1-r := sub_pos.mpr (hr.2.trans_lt hT)
  exact ⟨_, mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith), hd y⟩

private theorem clock_eq_canonical (φ : ℝ → SScalar) {s T : ℝ} (hs : s ≤ T) (hT : T < 1)
    (hc : ContinuousOn (fun p : ℝ × RoundLink => φ p.1 p.2) (Icc s T ×ˢ univ))
    (hd : ∀ r ∈ Ioc s T, ∀ y, HasDerivWithinAt (fun t => φ t y)
      ((4*(1-r))⁻¹ * weightedLaplacian g₃ 0 (φ r) y) (Icc s T) r)
    (x : RoundLink) :
    φ T x = scalarHeatFlow g₃ (smoothToLp g₃ ⟨φ s, (φ s).contMDiff⟩)
      (shrinkingHeatClock s T) x := by
  let w : SmoothScalar g₃ := ⟨φ s, (φ s).contMDiff⟩
  let θ := shrinkingHeatClock s
  let v := scalarHeatFlow g₃ (smoothToLp g₃ w)
  have hθ : θ s = 0 := by simp [θ, shrinkingHeatClock]
  have hθrange (t : ℝ) (ht : t ∈ Icc s T) : θ t ∈ Icc 0 (θ T+1) := by
    have lo := clock_mono (s := s) ht.1 (ht.2.trans_lt hT)
    have hi := clock_mono (s := s) ht.2 hT
    change θ s ≤ θ t at lo
    change θ t ≤ θ T at hi
    exact ⟨hθ ▸ lo, by linarith⟩
  have hθT : 0 ≤ θ T+1 := (hθrange s ⟨le_rfl,hs⟩).1.trans (hθrange s ⟨le_rfl,hs⟩).2
  have H := scalarHeatFlow_isHeatOnStationary_smoothInitial g₃ w hθT
  have hct : ContinuousOn θ (Icc s T) := fun t ht =>
    (clock_deriv s (ht.2.trans_lt hT)).continuousAt.continuousWithinAt
  have hv : ContinuousOn (fun p : ℝ × RoundLink => v (θ p.1) p.2) (Icc s T ×ˢ univ) :=
    H.jointCont.comp ((hct.comp continuous_fst.continuousOn fun _ h => h.1).prodMk
      continuous_snd.continuousOn) (fun p hp => ⟨hθrange p.1 hp.1, mem_univ _⟩)
  have hv₀ (y : RoundLink) : v (θ s) y = φ s y := by
    rw [hθ]
    exact scalarHeatFlow_smoothInitial_zero_apply g₃ w y
  have hrate (r : ℝ) (hr : r ∈ Ioc s T) : ∃ b : SScalar, (∀ y, b y = v (θ r) y) ∧
      ∀ y, HasDerivWithinAt (fun t => v (θ t) y)
        ((4*(1-r))⁻¹ * weightedLaplacian g₃ 0 b y) (Icc s T) r := by
    let b : SScalar := ⟨v (θ r), H.sliceSmooth _ (hθrange r ⟨hr.1.le,hr.2⟩)⟩
    refine ⟨b, fun _ => rfl, fun y => ?_⟩
    have hreg : θ r ∈ Ioo 0 (θ T+1) := ⟨clock_pos hr.1 (hr.2.trans_lt hT),
      (clock_mono hr.2 hT).trans_lt (lt_add_of_pos_right _ zero_lt_one)⟩
    have hcomp := (H.equation _ hreg y).comp r (clock_deriv s (hr.2.trans_lt hT))
    apply hcomp.hasDerivWithinAt.congr_deriv
    rw [weightedLaplacian_apply]
    have hΔ := laplacianAt_eq_delta (stationaryMetricFamily g₃) (θ r) b.contMDiff
      (LeviCivita_eq_leviCivitaConnectionOfMetric g₃).symm y
    change (laplacianAt (stationaryMetricFamily g₃) (θ r) b y + 0 * _) * _ =
      _ * (_ - roundLinkMetric.inner y (gradFun g₃ (fun _ : RoundLink => (0:ℝ)) y) _)
    rw [Operator.gradFun_const, hΔ, map_zero]
    change (ΔG g₃ b y + 0 * _) * _ = _ * (ΔG g₃ b y - 0)
    simp only [zero_mul, add_zero, sub_zero, mul_comm]
  apply le_antisymm
  · apply scalar_clock_comparison hs hT (fun r => φ r) (fun r => v (θ r)) (hc.sub hv)
      (fun y => (hv₀ y).ge) _ x
    intro r hr
    obtain ⟨b,hb,db⟩ := hrate r hr
    refine ⟨φ r,b,fun y => ⟨rfl,hb y⟩,fun y => ?_⟩
    exact ((hd r hr y).sub (db y)).congr_deriv (by ring)
  · apply scalar_clock_comparison hs hT (fun r => v (θ r)) (fun r => φ r) (hv.sub hc)
      (fun y => (hv₀ y).le) _ x
    intro r hr
    obtain ⟨b,hb,db⟩ := hrate r hr
    refine ⟨b,φ r,fun y => ⟨hb y,rfl⟩,fun y => ?_⟩
    exact ((db y).sub (hd r hr y)).congr_deriv (by ring)

private theorem scalar_clock_bound (φ : ℝ → SScalar) {s T B : ℝ} (hs : s ≤ T) (hT : T < 1)
    (hc : ContinuousOn (fun p : ℝ × RoundLink => φ p.1 p.2) (Icc s T ×ˢ univ))
    (hd : ∀ r ∈ Ioc s T, ∀ y, HasDerivWithinAt (fun t => φ t y)
      ((4*(1-r))⁻¹ * weightedLaplacian g₃ 0 (φ r) y) (Icc s T) r)
    (hb : ∀ y, |φ s y| ≤ B) (x : RoundLink) : |φ T x| ≤ B := by
  apply abs_le.mpr
  constructor
  · apply scalar_clock_comparison hs hT (fun _ _ => -B) (fun t => φ t)
      (continuousOn_const.sub hc) (fun y => (abs_le.mp (hb y)).1) _ x
    intro r hr
    refine ⟨ContMDiffMap.const (-B),φ r,fun _ => ⟨rfl,rfl⟩,fun y => ?_⟩
    rw [weightedLaplacian_const, zero_sub, mul_neg]
    convert (hd r hr y).const_sub (-B) using 1
  · apply scalar_clock_comparison hs hT (fun t => φ t) (fun _ _ => B)
      (hc.sub continuousOn_const) (fun y => (abs_le.mp (hb y)).2) _ x
    intro r hr
    refine ⟨φ r,ContMDiffMap.const B,fun _ => ⟨rfl,rfl⟩,fun y => ?_⟩
    rw [weightedLaplacian_const, sub_zero]
    exact (hd r hr y).sub_const B

/-- For any classical horizontal trace on the round shrinking cylinder the
distance from its initial spherical mean decays at the precise exponent
three quarters, uniformly in both ends of the time interval. -/
theorem exists_shrinking_trace_estimate :
    ∃ C ≥ 0, ∀ (φ : ℝ → SScalar) (s T B : ℝ), s ≤ T → T < 1 → 0 ≤ B →
      ContinuousOn (fun p : ℝ × RoundLink => φ p.1 p.2) (Icc s T ×ˢ univ) →
      (∀ r ∈ Ioc s T, ∀ y, HasDerivWithinAt (fun t => φ t y)
        ((4*(1-r))⁻¹ * weightedLaplacian g₃ 0 (φ r) y) (Icc s T) r) →
      (∀ y, |φ s y| ≤ B) → ∀ x,
      |φ T x - sphericalMean ⟨φ s, (φ s).contMDiff⟩| ≤
        C * B * (((1-T)/(1-s)) ^ (3/4 : ℝ)) := by
  obtain ⟨D,hD,hL⟩ := exists_centeredTrace_L2_bound
  obtain ⟨K,hK,he⟩ := exists_round_heat_solution_estimate
  let C := max (2 * Real.exp 3) (K*D)
  have hC : 0 ≤ C := (by positivity : 0 ≤ 2 * Real.exp 3).trans (le_max_left _ _)
  refine ⟨C,hC,fun φ s T B hs hT hB hc hd hb x => ?_⟩
  let w : SmoothScalar g₃ := ⟨φ s, (φ s).contMDiff⟩
  let τ := shrinkingHeatClock s T
  rw [← clock_decay hs hT]
  change |φ T x - sphericalMean w| ≤ C * B * Real.exp (-3 * τ)
  by_cases ht : 1 ≤ τ
  · have hn : 0 ≤ τ := zero_le_one.trans ht
    have H := scalarHeatFlow_isHeatOnStationary_smoothInitial g₃ w hn
    have h := he w τ hn _ H (scalarHeatFlow_smoothInitial_zero_apply g₃ w) τ ⟨ht,le_rfl⟩ x
    rw [clock_eq_canonical φ hs hT hc hd]
    calc
      _ ≤ K * Real.exp (-3*τ) * ‖smoothToLp g₃ (centeredTrace w)‖ := h
      _ ≤ K * Real.exp (-3*τ) * (D*B) :=
        mul_le_mul_of_nonneg_left (hL w B hB hb) (by positivity)
      _ = (K*D) * B * Real.exp (-3*τ) := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _
  · have hm := abs_sphericalMean_le w hb
    have hφ := scalar_clock_bound φ hs hT hc hd hb x
    have hpos : 1 ≤ Real.exp (3-3*τ) := Real.one_le_exp (by linarith)
    calc
      _ ≤ 2 * B := by linarith [abs_sub (φ T x) (sphericalMean w)]
      _ ≤ (2*B) * Real.exp (3-3*τ) := le_mul_of_one_le_right (by positivity) hpos
      _ = (2*Real.exp 3)*B*Real.exp (-3*τ) := by
        rw [show 3-3*τ = 3 + (-3*τ) by ring, Real.exp_add]
        ring
      _ ≤ _ := by gcongr; exact le_max_left _ _

end BryantLaw
