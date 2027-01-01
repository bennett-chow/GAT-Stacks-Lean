/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.VolumeScales.Geometry
import RicciFlow.CheegerNaber2015.Stratification.VolumeDropCount

/-! The quantitative differentiation budget for the original Bishop–Gromov volume energies. -/

noncomputable section

open Set Manifold Metric MeasureTheory
open scoped ENNReal NNReal ContDiff Manifold

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

open DifferentialGeometry.Integral.Measure BonnetMyers

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Original noncollapse gives a common logarithmic volume budget at every nearby center. -/
theorem logVolumeRatio_le_log_model_div_noncollapse (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) {κ v : ℝ} (hκ : 0 ≤ κ) (hv : 0 < v)
    (hRic : RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-κ)))
    (p : M) (hnc : v ≤ (riemannianVolumeMeasure I M g).real (riemannianBallOf g p 1))
    {x : M} (hx : x ∈ riemannianBallOf g p 1) {r : ℝ} (hr : 0 < r) (hr₂ : r ≤ 2) :
    logVolumeRatio g κ x r ≤ Real.log (modelVolume (-κ) (Module.finrank ℝ E) 2 / v) := by
  have hsub : riemannianBallOf g p 1 ⊆ riemannianBallOf g x 2 := by
    intro y hy
    change riemannianEDistOf g p x < ENNReal.ofReal 1 at hx
    change riemannianEDistOf g p y < ENNReal.ofReal 1 at hy
    change riemannianEDistOf g x y < ENNReal.ofReal 2
    rw [riemannianEDistOf_comm] at hx
    exact (riemannianEDistOf_triangle g x p y).trans_lt ((ENNReal.add_lt_add hx hy).trans_eq
      (by norm_num))
  have hcomp := (riemannianBallOf_volume_model_comparison g hg (-κ) hRic x
    (by norm_num : (0 : ℝ) < 2) le_rfl (fun h => (not_lt_of_ge (neg_nonpos.mpr hκ) h).elim)).2
  have hmass := hnc.trans (measureReal_mono hsub (hcomp.trans_lt ENNReal.ofReal_lt_top).ne)
  have hn : 1 ≤ Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have hm : 0 < modelVolume (-κ) (Module.finrank ℝ E) 2 := modelVolume_pos hn (by norm_num)
    ⟨by norm_num, fun h => (not_lt_of_ge (neg_nonpos.mpr hκ) h).elim⟩
  refine (logVolumeRatio_monotoneOn g hg hκ hRic x hr (by norm_num : (0 : ℝ) < 2) hr₂).trans ?_
  unfold logVolumeRatio
  rw [← Real.log_inv, inv_div]
  exact Real.log_le_log (div_pos hm (hv.trans_le hmass)) (div_le_div₀ hm.le le_rfl hv hmass)

/-- Actual logarithmic volume windows at a moving family of conicality tests yield an
explicit, J-independent bound on the number of failed tests among the first J scales. -/
theorem exceptional_cone_scales_card_le_of_volume_rigidity (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) {κ v : ℝ} (hκ : 0 ≤ κ) (hv : 0 < v)
    (hRic : RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-κ)))
    (p : M) (hnc : v ≤ (riemannianVolumeMeasure I M g).real (riemannianBallOf g p 1))
    {x : M} (hx : x ∈ riemannianBallOf g p 1) {γ a D : ℝ≥0}
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (ha : 0 < a) (hD : 0 < D)
    {L δ ε : ℝ} (hL : 1 ≤ L) (hδ : 0 < δ) (hsize : L * (D * a : ℝ≥0) ≤ 2) (m : ℕ)
    (hm : (γ : ℝ) ^ m * L ≤ L⁻¹) :
    letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    letI : PseudoMetricSpace M := g.toPseudoMetricSpace
    letI : MetricSpace M := .ofT0PseudoMetricSpace M
    (∀ i : ℕ, let R := D * geometricRadius a γ i
      logVolumeRatio g κ x (L * R) - logVolumeRatio g κ x ((R : ℝ) / L) ≤ δ →
      HasBasedConeChart 0 ε R x) → ∀ J,
    (exceptionalScales (fun y i => HasBasedConeChart 0 ε (D * geometricRadius a γ i) y) J x).card ≤
      ⌊(m : ℝ) * Real.log (modelVolume (-κ) (Module.finrank ℝ E) 2 / v) / δ⌋₊ := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  intro hh J
  apply exceptionalScales_card_le_of_volume_pinching x (logVolumeRatio g κ x)
    (logVolumeRatio_monotoneOn g hg hκ hRic x) (fun _ hr => logVolumeRatio_nonneg g hg hκ hRic x hr)
    hγ hγ₁ ha hD hL hδ ?_ m hm hh J
  apply logVolumeRatio_le_log_model_div_noncollapse g hg hκ hv hRic p hnc hx _ hsize
  exact mul_pos (zero_lt_one.trans_le hL) (show (0 : ℝ≥0) < D * a from mul_pos hD ha)

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
