/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.FixedWindowRadius.Dilate

/-! The harmonic radius in Theorem 8.6(1) with its prescribed linear dependence on ε. -/
noncomputable section
open Set Metric Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open Integral.Measure Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian Geometry.Curvature Tensor0SBundle HarmonicRadius
local notation "V" => Coordinates 4

/-- Original fixed-window annular harmonic radius, with strictly positive proportionality
constant fixed solely by the volume lower bound. The conclusion holds with the actual
distance to the center throughout the closed observed annulus. -/
theorem exists_linear_elliptic_radius_of_fixed_window {v : ℝ} (hv : 0 < v) :
    ∃ r > (0:ℝ), ∀ ε > (0:ℝ), ∃ δ₀ > (0:ℝ), ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ (M : Type) [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 4) M) (_hg : RiemannianMetricComplete g) (p : M),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3 * δ) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 4) M g (riemannianBallOf g p 1) →
      |logVolumeRatio g δ p 4 - logVolumeRatio g δ p (1 / 4)| < δ →
      ∀ x : M, ε ≤ (riemannianEDistOf g x p).toReal → (riemannianEDistOf g x p).toReal ≤ 2 →
      ENNReal.ofReal (r*(riemannianEDistOf g x p).toReal) < ellipticHarmonicRadius g (1/2) 2 x := by
  obtain ⟨r,hr,H⟩ := exists_uniform_charts_on_rescaled_fixed_windows hv
  refine ⟨r/4,by positivity,?_⟩
  intro ε hε
  classical
  by_contra! hbad
  let d (i : ℕ) := 1/((i:ℝ)+1)
  have hd i : 0 < d i := by dsimp [d]; positivity
  have hd' i : d i ≤ 1 := by
    dsimp [d]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) i]
  have hd₀ : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose δ hδ hδ' M top ch sm sep sepT sig conn g hg p hRic hvol hp x hx hx' hfail
    using fun i => hbad (d i) (hd i)
  let := top; let := ch; let := sm; let := sep; let := sepT; let := sig; let := conn
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  have hδ₀ := squeeze_zero (fun i => (hδ i).le) hδ' hd₀
  have hpin : Tendsto (fun i => logVolumeRatio (g i) (δ i) (p i) 4 -
      logVolumeRatio (g i) (δ i) (p i) (1/4)) atTop (𝓝 0) := by
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => abs_nonneg _)
      (fun i => (hp i).le) hδ₀)
  let t i := (riemannianEDistOf (g i) (x i) (p i)).toReal
  obtain ⟨u,hu,σ,hσ,ht⟩ :=
    isCompact_Icc.tendsto_subseq (fun i => (show t i ∈ Icc ε 2 from ⟨hx i,hx' i⟩))
  let s := min u 1
  have huz : 0 < u := hε.trans_le hu.1
  have hs : 0 < s := lt_min huz zero_lt_one
  have h₁ : s/2 < u := by linarith [min_le_left u 1]
  have h₂ : u < 3*s := by
    dsimp [s]; rcases le_total u 1 with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith [hu.2]
  have H' := H M g hg p δ (fun i => (hδ i).le) (fun i => (hδ' i).trans (hd' i)) hδ₀ hRic
    hvol hpin s hs (min_le_right ..)
  obtain ⟨i,hi,hl,hu'⟩ := ((hσ.tendsto_atTop.eventually H').and
    ((ht.eventually_const_lt h₁).and (ht.eventually_lt_const h₂))).exists
  have hh := (hi (x (σ i)) hl.le hu'.le).le_radius
  have hlt : r/4*t (σ i) < s*r := by
    have hmul := mul_lt_mul_of_pos_left hu' hr
    change r/4*t (σ i) < s*r
    change t (σ i) < 3*s at hu'
    change r*t (σ i) < r*(3*s) at hmul
    linarith [mul_pos hs hr]
  exact (not_lt_of_ge (hfail (σ i))) ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg
    (mul_nonneg (by positivity) (hε.trans_le (hx _)).le)).mpr hlt |>.trans_le hh)

/-- Theorem 8.6(1) in the printed harmonic-radius convention, with the radius
coefficient depending only on the noncollapsing volume. -/
theorem exists_linear_harmonicRadius_of_fixed_window {v : ℝ} (hv : 0 < v) :
    ∃ r > (0:ℝ), ∀ ε > (0:ℝ), ∃ δ₀ > (0:ℝ), ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ (M : Type) [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 4) M) (_hg : RiemannianMetricComplete g) (p : M),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3 * δ) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 4) M g (riemannianBallOf g p 1) →
      |logVolumeRatio g δ p 4 - logVolumeRatio g δ p (1 / 4)| < δ →
      ∀ x : M, ε ≤ (riemannianEDistOf g x p).toReal → (riemannianEDistOf g x p).toReal ≤ 2 →
      ENNReal.ofReal (r*ε) < harmonicRadius g x := by
  obtain ⟨r,hr,H⟩ := exists_linear_elliptic_radius_of_fixed_window hv
  refine ⟨r,hr,?_⟩
  intro ε hε
  obtain ⟨t,ht,H'⟩ := H ε hε
  refine ⟨t,ht,?_⟩
  intro δ hδ hδt M _ _ _ _ _ _ _ g hg p hRic
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hvp hpin x hx hx'
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hx hr.le)).trans_lt
    ((H' δ hδ hδt M g hg p hRic hvp hpin x hx hx').trans_le (ellipticHarmonicRadius_le ..))

end DifferentialGeometry.FourManifold
