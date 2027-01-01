/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcaloric
import DifferentialGeometry.Geometry.Comparison.Volume.Family.SmallBall
import DifferentialGeometry.Geometry.Metric.Family.TimeComposition

/-! # Compact heat smoothing by one weighted maximum -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

open CategoryTheory AlgebraicGeometry

open DifferentialGeometry.Integral.Measure
attribute [local instance] ComplexManifold.realIsManifold

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Riemannian UniformSpace

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped BoundedContinuousFunction

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.Geometry.VectorField

/-- Each source has its own positive interval and heat constant. The
eventual estimate concerns all later proper targets with that source. -/
def nativeDiscPointPeak {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (m : ℝ → Measure Y) (n : ℕ) (T : ℝ) (P : ℝ → ℝ → (Y →ᵇ ℝ) → Y →ᵇ ℝ) : Prop :=
  ∀ s ∈ Ioo 0 T, ∃ b ∈ Ioo s T, ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
    ∀ f : Y →ᵇ ℝ, (∀ x, 0 ≤ f x) →
      (∀ t ∈ Ioc s b, ∀ x, Real.sqrt (t - s) ^ n * P s t f x ≤ C * ∫ y, f y ∂m s) ∧
      ∀ t ∈ Ico b T, ∀ x, P s t f x ≤ K * ∫ y, f y ∂m s

/-- A uniform small-ball estimate only for a short interval after each
proper source suffices. No Sobolev constant or prior row is assumed. -/
def nativeDiscMarkingPointpeakContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    [CompactSpace Y] [T2Space Y] [PreconnectedSpace Y] {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, F)) (M := Y) D) (T : ℝ),
    Ioo 0 T ⊆ D.regular → IsSolutionOn S →
    letI : MeasurableSpace Y := borel Y
    letI : BorelSpace Y := ⟨rfl⟩
    let g := S.family.metric
    let d := fun t x y => (riemannianEDistOf (g t) x y).toReal
    let μ := fun t => riemannianVolumeMeasure 𝓘(ℝ, F) Y (g t)
    ∀ P, nativeDiscPointHeat S T P → nativeDiscPointCaloric d T P →
      nativeDiscPointPeak μ (Module.finrank ℝ F) T P

open private mean_lower from RicciFlow.Geometry.Flow.RicciFlow.NativeHeatBallMean
open private heat_to_earlier from RicciFlow.Geometry.Flow.RicciFlow.NativeHeatUntil

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M] {D : RealTimeInterval} {s T : ℝ}

local notation "II" => 𝓘(ℝ, E)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private lemma peak_balls (S : SolutionOn (I := II) (M := M) D)
    (hS : IsSolutionOn S) (hr : Ioo 0 T ⊆ D.regular) (hs : s ∈ Ioo 0 T) :
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure II M (g t)
    ∃ b ∈ Ioo s T, ∃ κ : ℝ, 0 < κ ∧ ∀ t ∈ Ioc s b, ∀ x : M,
      ∀ r : ℝ, 0 < r → r ≤ Real.sqrt (t - s) →
        ENNReal.ofReal (κ * r ^ Module.finrank ℝ E) ≤
          μ t {y | riemannianEDistOf (g t) x y < ENNReal.ofReal r} := by
  intro g μ
  have ho := sub_pos.mpr hs.2
  let J := RealTimeInterval.closedOpen 0 (T - s) ho
  have hi (t) (ht : t ∈ J.carrier) : t + s ∈ D.regular := by
    change t ∈ Ico 0 (T - s) at ht
    exact hr ⟨add_pos_of_nonneg_of_pos ht.1 hs.1, lt_sub_iff_add_lt.mp ht.2⟩
  have hf : MetricFamilySmoothOn J (fun t => g (t + s)) :=
    hS.smoothMetric.comp_time (f := fun t => t + s) (contDiff_id.add contDiff_const).contDiffOn
      (continuous_id.add continuous_const).continuousOn
      (fun t ht => hi t (J.regular_subset ht)) (fun t ht => D.regular_subset (hi t ht))
  obtain ⟨τ, κ, hτ, hτ', hκ, h⟩ :=
    VolumeComparison.family_vol_low ho (fun t => g (t + s)) hf (rho := Real.sqrt (T - s))
  refine ⟨τ + s, ⟨lt_add_of_pos_left _ hτ, lt_sub_iff_add_lt.mp hτ'⟩, κ, hκ, ?_⟩
  intro t ht x r hp hle
  have hlu := sub_le_iff_le_add.mpr ht.2
  have hlt := hlu.trans_lt hτ'
  have hp' := sub_nonneg.mpr ht.1.le
  have hb := h (⟨t - s, hp', hlt⟩ : J.FlowTime) hlu x hp
    (hle.trans (Real.sqrt_le_sqrt hlt.le)) ((Real.le_sqrt hp.le hp').mp hle)
  change ENNReal.ofReal κ * ENNReal.ofReal r ^ Module.finrank ℝ E ≤
    μ (t - s + s) {y | riemannianEDistOf (g (t - s + s)) x y < ENNReal.ofReal r} at hb
  rw [sub_add_cancel] at hb
  rwa [ENNReal.ofReal_mul hκ.le, ENNReal.ofReal_pow hp.le]

private lemma peak_mass (S : SolutionOn (I := II) (M := M) D)
    (hS : IsSolutionOn S) (hr : Ioo 0 T ⊆ D.regular) (hs : s ∈ Ioo 0 T)
    {b : ℝ} (hb : b ∈ Ioo s T) :
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure II M (g t)
    ∃ A : ℝ, 0 < A ∧ ∀ U : ℝ → M → ℝ, nativeContinuousHeat S s T U →
      (∀ t ∈ Ico s T, ∀ x, 0 ≤ U t x) →
      ∀ t ∈ Ioc s b, (∫ x, U t x ∂μ t) ≤ A * ∫ x, U s x ∂μ s := by
  intro g μ
  obtain ⟨hc, hsl, _⟩ := native_disc_marking_pointheat S T hr hS
  obtain ⟨c, hbc, hct⟩ := exists_between hb.2
  obtain ⟨K, hk, hK⟩ := ((hsl s hs c ⟨hb.1.trans hbc, hct⟩).2 s
    ⟨le_rfl, hb.1.trans hbc⟩).2
  refine ⟨Real.exp (K * (b - s)), Real.exp_pos _, ?_⟩
  intro U hu hn t ht
  have hsub : Ico s c ⊆ Ico s T := Ico_subset_Ico le_rfl hct.le
  have hlog := ((hsl s hs t ⟨ht.1, ht.2.trans_lt hb.2⟩).2 s ⟨le_rfl, ht.1⟩).1
  refine (native_forward_heat_mass S hS s t c K U ht.1 (ht.2.trans_lt hbc) hk
    (hsub.trans (hsl s hs b hb).1) (fun r h => hK r ⟨h.1, h.2.le⟩) hlog (hc.2.1 s hs)
    (heat_to_earlier S hct.le hu) (fun r h => hn r (hsub h))).trans ?_
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 _) hk))
    (integral_nonneg (hn s ⟨le_rfl, hs.2⟩))

private def peakRadius (n : ℕ) : ℝ := 1 / (2 * 2 ^ (n + 1) : ℝ)

private lemma peakRadius_bounds (n : ℕ) : peakRadius n ∈ Ioc (0 : ℝ) 1 := by
  unfold peakRadius
  exact ⟨by positivity, div_le_self zero_le_one
    (one_le_mul_of_one_le_of_one_le one_le_two (one_le_pow₀ one_le_two))⟩

private lemma peak_midpoint {Y : Type*} [TopologicalSpace Y]
    (v : ℝ → Y →ᵇ ℝ) (n : ℕ) {w : ℝ} (hw : s < w) (x : Y)
    (hn : ∀ t ∈ Ioc s w, ∀ z, 0 ≤ v t z)
    (hm : ∀ t ∈ Ioc s w, ∀ z, Real.sqrt (t - s) ^ (n + 1) * v t z ≤
      Real.sqrt (w - s) ^ (n + 1) * v w x) :
    ‖v ((s + w) / 2)‖ ≤ 2 ^ (n + 1) * v w x := by
  let a := (s + w) / 2
  have ha : a ∈ Ioc s w := ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  have hp := hn w ⟨hw, le_rfl⟩ x
  have hq := sub_pos.mpr ha.1
  have hs : Real.sqrt (w - s) ≤ Real.sqrt (a - s) * 2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hq.le]
    dsimp [a]
    linarith
  refine (BoundedContinuousFunction.norm_le (by positivity : 0 ≤ (2 : ℝ) ^ (n + 1) *
    v w x)).mpr ?_
  intro z
  rw [Real.norm_eq_abs, abs_of_nonneg (hn a ha z)]
  apply le_of_mul_le_mul_left _ (pow_pos (Real.sqrt_pos.mpr hq) (n + 1))
  rw [← mul_assoc, ← mul_pow]
  exact (hm a ha z).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) hs _) hp)

private lemma peak_half {m R U V δ : ℝ} (n : ℕ) (hm : 0 ≤ m) (hR : 0 < R)
    (hb : m ≤ 2 ^ (n + 1) * U) (hd : δ ≤ peakRadius n * Real.sqrt R)
    (he : |V - U| ≤ Real.sqrt (m ^ 2 / R) * δ) : U / 2 ≤ V := by
  have h : |V - U| ≤ U / 2 := by
    calc
      _ ≤ Real.sqrt (m ^ 2 / R) * (peakRadius n * Real.sqrt R) :=
        he.trans (mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg _))
      _ = peakRadius n * m := by
        rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hm]
        have hn := (Real.sqrt_pos.mpr hR).ne'
        field_simp
      _ ≤ peakRadius n * (2 ^ (n + 1) * U) :=
        mul_le_mul_of_nonneg_left hb (peakRadius_bounds n).1.le
      _ = _ := by unfold peakRadius; field_simp
  linarith only [(abs_le.mp h).1]

private lemma peak_average [PreconnectedSpace M] (g : SmoothRiemannianMetric II M)
    (v : M →ᵇ ℝ) (x : M) (r κ : ℝ) (n : ℕ)
    (hμ : IsFiniteMeasure (riemannianVolumeMeasure II M g)) (hn : ∀ y, 0 ≤ v y)
    (hr : 0 < r) (hk : 0 < κ)
    (hv : ENNReal.ofReal (κ * r ^ n) ≤ riemannianVolumeMeasure II M g
      {y | riemannianEDistOf g x y < ENNReal.ofReal r})
    (hh : ∀ y, (riemannianEDistOf g x y).toReal ≤ r → v x / 2 ≤ v y) :
    κ * r ^ n * (v x / 2) ≤ ∫ y, v y ∂riemannianVolumeMeasure II M g := by
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let μ := riemannianVolumeMeasure II M g
  have ho : IsOpen {y | riemannianEDistOf g x y < ENNReal.ofReal r} := by
    simp_rw [← g.toPseudoMetricSpace_edist]
    exact isOpen_lt (continuous_const.edist continuous_id) continuous_const
  have hi : Integrable v μ := by
    apply (integrable_const (μ := μ) ‖v‖).mono' v.continuous.aestronglyMeasurable
    exact ae_of_all _ v.norm_coe_le_norm
  exact mean_lower μ ho.measurableSet hi hn (by positivity) hv
    fun y hy => hh y (ENNReal.toReal_lt_of_lt_ofReal hy).le

private lemma peak_maximum {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (v : ℝ → Y →ᵇ ℝ) (n : ℕ) (A : ℝ) (ha : 0 ≤ A) {b : ℝ}
    (hc : ContinuousOn (fun p : ℝ × Y => v p.1 p.2) (Icc s b ×ˢ (univ : Set Y)))
    (hn : ∀ t ∈ Ioc s b, ∀ x, 0 ≤ v t x)
    (hk : ∀ w ∈ Ioc s b, ∀ x, ‖v ((s + w) / 2)‖ ≤ 2 ^ (n + 1) * v w x →
      Real.sqrt (w - s) ^ n * v w x ≤ A) :
    ∀ t ∈ Ioc s b, ∀ y, Real.sqrt (t - s) ^ n * v t y ≤ A := by
  intro t ht y
  let W (p : ℝ × Y) := Real.sqrt (p.1 - s) ^ (n + 1) * v p.1 p.2
  have hi : Icc s t ⊆ Icc s b := Icc_subset_Icc_right ht.2
  have hd : ContinuousOn W (Icc s t ×ˢ (univ : Set Y)) :=
    (((continuous_fst.sub continuous_const).sqrt.pow _).continuousOn).mul
      (hc.mono (prod_mono_left hi))
  have hy : (t, y) ∈ Icc s t ×ˢ (univ : Set Y) := ⟨⟨ht.1.le, le_rfl⟩, mem_univ _⟩
  obtain ⟨⟨w, x⟩, hw, hmax⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn ⟨_, hy⟩ hd
  have hwt : w ∈ Icc s t := hw.1
  have hst := Real.sqrt_pos.mpr (sub_pos.mpr ht.1)
  apply le_of_mul_le_mul_left _ hst
  calc
    _ = W (t, y) := by simp only [W, pow_succ', mul_assoc]
    _ ≤ W (w, x) := hmax hy
    _ ≤ Real.sqrt (t - s) * A := by
      rcases hwt.1.eq_or_lt with e | he
      · rw [← e]
        simpa [W] using (mul_nonneg hst.le ha)
      have hsub : Ioc s w ⊆ Ioc s b := Ioc_subset_Ioc_right (hwt.2.trans ht.2)
      have hmid := peak_midpoint v n he x (fun r h => hn r (hsub h))
        (fun r h z => hmax (show (r, z) ∈ Icc s t ×ˢ (univ : Set Y) from
          ⟨⟨h.1.le, h.2.trans hwt.2⟩, mem_univ z⟩))
      have h := hk w ⟨he, hwt.2.trans ht.2⟩ x hmid
      change Real.sqrt (w - s) ^ (n + 1) * v w x ≤ _
      rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (sub_le_sub_right hwt.2 s)) ha)

omit [T2Space M] [CompactSpace M] in
private lemma peak_oscillation
    (S : SolutionOn (I := II) (M := M) D)
    (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ) (hp : nativeDiscPointHeat S T P)
    (hc : nativeDiscPointCaloric
      (fun t x y => (riemannianEDistOf (S.family.metric t) x y).toReal) T P)
    (hs : s ∈ Ioo 0 T) (f : M →ᵇ ℝ) (n : ℕ) (w) (hw : w ∈ Ioo s T) (x : M)
    (hm : ‖P s ((s + w) / 2) f‖ ≤ 2 ^ (n + 1) * P s w f x) :
    ∀ y, (riemannianEDistOf (S.family.metric w) x y).toReal ≤
      peakRadius n * Real.sqrt (w - s) → P s w f x / 2 ≤ P s w f y := by
  intro y hy
  let a := (s + w) / 2
  have h₁ : s < a := by dsimp [a]; linarith [hw.1]
  have h₂ : a < w := by dsimp [a]; linarith [hw.1]
  have h := (hc a ⟨hs.1.trans h₁, h₂.trans hw.2⟩ (P s a f)).1 w ⟨h₂, hw.2⟩ x y
  rw [hp.2.2.2 s hs a ⟨h₁, h₂.trans hw.2⟩ f w ⟨h₂.le, hw.2⟩,
    show 2 * (w - a) = w - s by dsimp [a]; ring] at h
  exact peak_half n (norm_nonneg _) (sub_pos.mpr hw.1) hm hy h

/-- Fix the source before the short interval and its volume constants.
The extra power in the maximum forces zero weight at the source even
in dimension zero. Cancel it at the observation time, then propagate
from the short endpoint by constant comparison. -/
theorem native_disc_marking_pointpeak : nativeDiscMarkingPointpeakContract := by
  intro F _ _ _ Y _ _ _ _ _ _ D S T hr hS g d μ P hp hc s hs
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨hv, hsl, _⟩ := native_disc_marking_pointheat S T hr hS
  obtain ⟨b, hb, κ, hk, hball⟩ := peak_balls S hS hr hs
  obtain ⟨A, ha, hmass⟩ := peak_mass S hS hr hs hb
  let n := Module.finrank ℝ F
  let θ := peakRadius n
  have hθ : 0 < θ := (peakRadius_bounds n).1
  let C := 2 * A / (κ * θ ^ n)
  have hC : 0 < C := by unfold C; positivity
  have hB := Real.sqrt_pos.mpr (sub_pos.mpr hb.1)
  refine ⟨b, hb, C, C / Real.sqrt (b - s) ^ n, hC, by positivity, ?_⟩
  intro f hf
  let v := fun r => P s r f
  let I := ∫ y, f y ∂μ s
  have hi : 0 ≤ I := integral_nonneg hf
  have hu : nativeContinuousHeat S s T (fun t x => v t x) := (hp.1 s hs f).1
  have hz : v s = f := (hp.1 s hs f).2
  have htrace := native_continuous_heat_trace S hS s T (hsl s hs)
  have hn (t) (ht : t ∈ Ico s T) (x) : 0 ≤ v t x :=
    (((htrace.2 _ (htrace.1 0)).2.2 _ hu).2 (fun y => by rw [hz]; exact hf y)) t ht x
  have hsub : Icc s b ⊆ Ico s T := fun _ h => ⟨h.1, h.2.trans_lt hb.2⟩
  have hs' : ∀ t ∈ Ioc s b, ∀ x, Real.sqrt (t - s) ^ n * v t x ≤ C * I := by
    refine peak_maximum v n _ (mul_nonneg hC.le hi) (hu.1.mono (prod_mono_left hsub))
      (fun t ht => hn t (hsub (Ioc_subset_Icc_self ht))) ?_
    intro w hw x hm
    have hw' : w ∈ Ioo s T := ⟨hw.1, hw.2.trans_lt hb.2⟩
    have hpos := Real.sqrt_pos.mpr (sub_pos.mpr hw.1)
    have hle : θ * Real.sqrt (w - s) ≤ Real.sqrt (w - s) :=
      mul_le_of_le_one_left hpos.le (peakRadius_bounds n).2
    have hosc := peak_oscillation S P hp hc hs f n w hw' x hm
    have hmean := peak_average (g w) (v w) x _ κ n (hv.2.1 w ⟨hs.1.trans hw.1, hw'.2⟩)
      (hn w ⟨hw.1.le, hw'.2⟩) (mul_pos hθ hpos) hk
      (hball w hw x _ (mul_pos hθ hpos) hle) hosc
    have hmi : (∫ y, v w y ∂μ w) ≤ A * I := by
      have h := hmass _ hu hn w hw
      change (∫ y, v w y ∂μ w) ≤ A * ∫ y, v s y ∂μ s at h
      rwa [hz] at h
    unfold C
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (mul_pos hk (pow_pos hθ n))).mpr
    rw [mul_pow] at hmean
    linarith only [hmean.trans hmi]
  refine ⟨hs', ?_⟩
  have hh (x) : v b x ≤ C / Real.sqrt (b - s) ^ n * I := by
    rw [div_mul_eq_mul_div, le_div_iff₀' (pow_pos hB _)]
    exact hs' b ⟨hb.1, le_rfl⟩ x
  have hl := (htrace.2 _ hu).1 b ⟨hb.1.le, hb.2⟩
  have ht := native_continuous_heat_trace S hS b T (hsl b ⟨hs.1.trans hb.1, hb.2⟩)
  exact ((ht.2 _ hl).2.2 _ (ht.1 _)).2 hh

end DifferentialGeometry.PDE.RicciFlow
end
