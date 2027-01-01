/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ShellVolume.Squeeze
import RicciFlow.CheegerNaber2015.FourManifold.FixedWindow.OriginalProfile

/-! The original fixed-window density identifies the order of the same marked shell group. -/
noncomputable section
open Set Metric Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Integral.Measure Geometry.Riemannian.VolumeComparison
  Geometry.Riemannian.BonnetMyers Geometry.Riemannian Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
variable (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace V (M i)]
  [∀ i, IsManifold (𝓡 4) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i))
  (hg : ∀ i, RiemannianMetricComplete (g i)) (p : ∀ i, M i) (Q : RoundSphereQuotient V 3)
private local instance (i : ℕ) : MeasurableSpace (M i) := borel (M i)
private local instance (i : ℕ) : BorelSpace (M i) := ⟨rfl⟩

include hg
private local instance : NeZero (Module.finrank ℝ V) := ⟨by simp⟩

/-- Arbitrarily accurate marked charts for this one quotient determine the limit of the
original annular volume. The ambient pointed limits need only be understood on this shell. -/
theorem tendsto_annulus_mass_of_marked_shells
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∃ e,
      IsMarkedC1RoundShellApproximation Q (g i) (p i) (1/4) 3 ε e) :
    let B := fun i s => (riemannianVolumeMeasure (𝓡 4) (M i) (g i)).real
      (riemannianBallOf (g i) (p i) s)
    Tendsto (fun i => (Nat.card Q.Γ : ℝ)*(B i 1-B i (1/2))) atTop
      (𝓝 (euclideanUnitBallVolume 4 * (1-(1/2)^4))) := by
  intro B
  let w := euclideanUnitBallVolume 4
  let L (s : ℝ) := (1-s)^2 * (w*((1-s)^4-(1/2+s)^4))
  let U (s : ℝ) := (1+s)^2 * (w*((1+s)^4-(1/2-s)^4))
  let y := w*(1-(1/2)^4)
  have hl : Tendsto L (𝓝[>] 0) (𝓝 y) := by
    have hh : Continuous L := by dsimp only [L]; fun_prop
    simpa [L,y] using (hh.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have hu : Tendsto U (𝓝[>] 0) (𝓝 y) := by
    have hh : Continuous U := by dsimp only [U]; fun_prop
    simpa [U,y] using (hh.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  apply Metric.tendsto_nhds.mpr
  intro η hη
  have hsmall : ∀ᶠ s : ℝ in 𝓝[>] 0, s ≤ 1/16 :=
    (eventually_le_nhds (show (0:ℝ) < 1/16 by norm_num)).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  obtain ⟨s,hs,hs',hl',hu'⟩ := (hpos.and (hsmall.and
    ((hl.eventually_const_lt (show y-η < y by linarith)).and
    (hu.eventually_lt_const (show y < y+η by linarith))))).exists
  filter_upwards [h s hs] with i hi
  obtain ⟨e,he⟩ := hi
  have hb := he.original_annulus_volume_bounds (hg i) hs hs'
  change L s ≤ (Nat.card Q.Γ : ℝ)*(B i 1-B i (1/2)) ∧ _ ≤ U s at hb
  change dist _ y < _
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

variable [∀ i, T2Space (TangentBundle (𝓡 4) (M i))]

/-- The fixed `[1/4,4]` hypothesis, together with its genuine marked shell, recovers
both the original unit-ball volume and its Bishop logarithm for the same spherical group. -/
theorem tendsto_volume_and_density_of_marked_fixed_window
    {δ : ℕ → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hδ₀ : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ i, RicciBoundedBelow (g i) (-3 * δ i))
    (hpin : Tendsto (fun i => logVolumeRatio (g i) (δ i) (p i) 4 -
      logVolumeRatio (g i) (δ i) (p i) (1 / 4)) atTop (𝓝 0))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∃ e,
      IsMarkedC1RoundShellApproximation Q (g i) (p i) (1/4) 3 ε e) :
    Tendsto (fun i => (riemannianVolumeMeasure (𝓡 4) (M i) (g i)).real
      (riemannianBallOf (g i) (p i) 1)) atTop
      (𝓝 (euclideanUnitBallVolume 4/(Nat.card Q.Γ : ℝ))) ∧
    Tendsto (fun i => logVolumeRatio (g i) (δ i) (p i) 1) atTop (𝓝 (Real.log (Nat.card Q.Γ))) := by
  let B := fun i s => (riemannianVolumeMeasure (𝓡 4) (M i) (g i)).real
    (riemannianBallOf (g i) (p i) s)
  let c := (Nat.card Q.Γ : ℝ)
  let w := euclideanUnitBallVolume 4
  have hc : 0 < c := by dsimp [c]; exact_mod_cast Nat.card_pos (α := Q.Γ)
  have hw : 0 < w := euclideanUnitBallVolume_pos 4
  have h₀ := tendsto_annulus_mass_of_marked_shells M g hg p Q h
  have h₁ := tendsto_ball_volume_ratio_of_fixed_window M g hg p hδ hδ₀ hRic hpin
    (a := 1) (b := 1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hratio : Tendsto (fun i => c*(1-B i (1/2)/B i 1)) atTop (𝓝 (c*(1-(1/2)^4))) := by
    simpa only [B,div_one] using (tendsto_const_nhds.sub h₁).const_mul c
  have hn : c*(1-(1/2:ℝ)^4) ≠ 0 := mul_ne_zero hc.ne' (by norm_num)
  have hb (i : ℕ) : 0 < B i 1 := riemannianBall_volume_real_pos (g i) (hg i) _ zero_lt_one
  have hvol : Tendsto (fun i => B i 1) atTop (𝓝 (w/c)) := by
    have hlim := h₀.div hratio hn
    have he : w*(1-(1/2:ℝ)^4)/(c*(1-(1/2:ℝ)^4)) = w/c := by field_simp
    change Tendsto (fun i => (c*(B i 1 - B i (1/2))) / (c*(1-B i (1/2)/B i 1))) atTop
      (𝓝 (w*(1-(1/2:ℝ)^4)/(c*(1-(1/2:ℝ)^4)))) at hlim
    rw [he] at hlim
    apply hlim.congr'
    filter_upwards [hratio.eventually_ne hn] with i hi
    exact (div_eq_iff hi).mpr (by field_simp [(hb i).ne'])
  refine ⟨hvol,?_⟩
  let q i := Real.sqrt (δ i)
  have hq : Tendsto q atTop (𝓝 0) := by simpa [q] using hδ₀.sqrt
  have hr := tendsto_hyperbolicRadialVolume_zero 3 1 zero_le_one q
    (.of_forall fun i => Real.sqrt_nonneg _) hq
  have hmodel : Tendsto (fun i => modelVolume (-(δ i)) 4 1) atTop (𝓝 w) := by
    have hh := hr.const_mul (4*w)
    convert hh using 1
    · ext i
      rw [← Real.sq_sqrt (hδ i),modelVolume_neg_sq _ 4 1 (Real.sqrt_nonneg _)]
      norm_num [q,w]
    · norm_num [hyperbolicRadialVolume_zero,w]; ring
  have hlim := ((hvol.div hmodel hw.ne').log (div_pos (div_pos hw hc) hw).ne').neg
  have hv : -(Real.log ((w/c)/w)) = Real.log c := by
    rw [div_right_comm,div_self hw.ne',one_div,Real.log_inv,neg_neg]
  rw [hv] at hlim
  simpa only [B,c,logVolumeRatio,finrank_euclideanSpace_fin,Pi.div_apply] using hlim

end DifferentialGeometry.FourManifold
