/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ShellVolume.Area
import RicciFlow.CheegerNaber2015.FourManifold.OrbitVolume.Projection

/-! Compare the original metric balls to the images of slightly smaller and larger
marked round annuli, retaining the order of the very same quotient group. -/
noncomputable section
open Set Metric Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Integral.Measure Geometry.Riemannian.VolumeComparison
  Geometry.Riemannian.BonnetMyers Geometry.Riemannian Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
private local instance : NeZero (Module.finrank ℝ V) := ⟨by simp⟩

theorem volume_openCartesianAnnulus {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    volume (openCartesianAnnulus a b : Set V) =
      ENNReal.ofReal (euclideanUnitBallVolume 4 * (b^4-a^4)) := by
  have hK : (openCartesianAnnulus a b : Set V) = ball 0 b \ closedBall 0 a := by
    ext x
    change (a < ‖x‖ ∧ ‖x‖ < b) ↔ _
    simp only [mem_sdiff,mem_ball,mem_closedBall,dist_zero_right,not_le,and_comm]
  rw [hK,measure_sdiff (closedBall_subset_ball hab) measurableSet_closedBall.nullMeasurableSet
    ((isCompact_closedBall _ _).measure_lt_top.ne),Measure.addHaar_closedBall_eq_addHaar_ball,
    volume_euclidean_ball _ ha,
    volume_euclidean_ball _ (ha.trans hab),mul_sub,ENNReal.ofReal_sub _
      (mul_nonneg (euclideanUnitBallVolume_pos 4).le (pow_nonneg ha.le 4))]

/-- The difference of the actual one- and half-ball volumes is squeezed by two explicit
polynomials in the marked approximation error, with the exact covering multiplicity. -/
theorem IsMarkedC1RoundShellApproximation.original_annulus_volume_bounds {M : Type*}
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M] [T2Space M]
    [SigmaCompactSpace M] [ConnectedSpace M] {g : SmoothRiemannianMetric (𝓡 4) M}
    (hg : RiemannianMetricComplete g) {Q : RoundSphereQuotient V 3} {p : M} {ε : ℝ}
    {e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞}
    (h : IsMarkedC1RoundShellApproximation Q g p (1 / 4) 3 ε e) (hε : 0 < ε) (hε' : ε ≤ 1 / 16) :
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    let μ := riemannianVolumeMeasure (𝓡 4) M g
    let w := euclideanUnitBallVolume 4
    let c := (Nat.card Q.Γ : ℝ)
    let d := μ.real (riemannianBallOf g p 1) - μ.real (riemannianBallOf g p (1/2))
    (1-ε)^2 * (w*((1-ε)^4-(1/2+ε)^4)) ≤ c*d ∧
      c*d ≤ (1+ε)^2 * (w*((1+ε)^4-(1/2-ε)^4)) := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 4) M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  let μ := riemannianVolumeMeasure (𝓡 4) M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let T := ball p 1 \ ball p (1/2)
  let P (a b : ℝ) := e '' openRoundShell Q a b
  have hi : P (1/2+ε) (1-ε) ⊆ T := by
    rintro y ⟨z,hz,rfl⟩
    have hh := abs_lt.mp (h.forward z ⟨by linarith [hz.1],by linarith [hz.2]⟩)
    change -ε < dist (e z) p - z.1.val ∧ dist (e z) p - z.1.val < ε at hh
    exact ⟨by change dist (e z) p < 1; linarith [hz.2],
      fun hy => by change dist (e z) p < 1/2 at hy; linarith [hz.1]⟩
  have ho : T ⊆ P (1/2-ε) (1+ε) := by
    rintro y ⟨hy,hy'⟩
    change dist y p < 1 at hy
    change ¬dist y p < 1/2 at hy'
    obtain ⟨ht,hx⟩ := h.capture y (show 1/4 ≤ dist y p by linarith) (show dist y p ≤ 3 by linarith)
    have hx' := abs_lt.mp hx
    change -ε < (e.symm y).1.val - dist y p ∧ (e.symm y).1.val - dist y p < ε at hx'
    exact ⟨e.symm y,⟨by linarith,by linarith⟩,e.right_inv ht⟩
  let c := (Nat.card Q.Γ : ℝ≥0∞)
  have h₁ := (h.volume_image_bounds (a := 1/2+ε) (b := 1-ε) hε.le (by linarith)
    (by linarith) (by linarith) (by linarith)).1.trans
    (mul_le_mul' (le_rfl (a := c)) (measure_mono hi))
  have h₂ := (mul_le_mul' (le_rfl (a := c)) (measure_mono ho)).trans
    (h.volume_image_bounds (a := 1/2-ε) (b := 1+ε) hε.le (by linarith)
      (by linarith) (by linarith) (by linarith)).2
  have hsmall := volume_openCartesianAnnulus (a := 1/2+ε) (b := 1-ε) (by linarith) (by linarith)
  have hlarge := volume_openCartesianAnnulus (a := 1/2-ε) (b := 1+ε) (by linarith) (by linarith)
  erw [hsmall] at h₁
  erw [hlarge] at h₂
  change c * μ T ≤ _ at h₂
  have he : μ.real T = μ.real (riemannianBallOf g p 1) - μ.real (riemannianBallOf g p (1/2)) := by
    simp only [riemannianBallOf_eq_toPseudoMetricSpace_ball]
    exact measureReal_sdiff (ball_subset_ball (by norm_num)) measurableSet_ball
      measure_ball_lt_top.ne
  have hfin : μ T ≠ ⊤ :=
    ((measure_mono (sdiff_subset : T ⊆ ball p 1)).trans_lt measure_ball_lt_top).ne
  have hreal := And.intro (ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp [c]) hfin) h₁)
    (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) h₂)
  have hpow (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
      0 ≤ euclideanUnitBallVolume 4 * (b^4-a^4) :=
    mul_nonneg (euclideanUnitBallVolume_pos _).le (sub_nonneg.mpr (pow_le_pow_left₀ ha hab _))
  change _ ∧ _ at hreal ⊢
  simpa only [c,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (hpow _ _ (by linarith : 0 ≤ 1/2+ε) (by linarith : 1/2+ε ≤ 1-ε)),
    ENNReal.toReal_ofReal (hpow _ _ (by linarith : 0 ≤ 1/2-ε) (by linarith : 1/2-ε ≤ 1+ε)),
    ← measureReal_def,he] using hreal

end DifferentialGeometry.FourManifold
