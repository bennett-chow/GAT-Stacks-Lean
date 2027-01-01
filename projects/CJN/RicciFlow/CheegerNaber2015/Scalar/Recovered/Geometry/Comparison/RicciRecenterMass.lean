/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Metric.RiemannianMidpoint
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Comparison.RicciHalfBallMass

/-! Uniform transfer of original ball mass to every inner quarter-ball. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure

/-- Explicit dimension-only mass cost for a two-step center change. -/
def ricciRecenterMassBound (n : ℕ) : ℝ :=
  (Real.exp (2 * ((n - 1 : ℕ) : ℝ)) * 4 ^ n) *
    (Real.exp ((n - 1 : ℕ) : ℝ) * 2 ^ n) *
      (Real.exp ((n - 1 : ℕ) : ℝ) * 4 ^ n)

/-- The recentering cost is positive. -/
theorem ricciRecenterMassBound_pos (n : ℕ) : 0 < ricciRecenterMassBound n := by
  unfold ricciRecenterMassBound
  positivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Local Ricci on the original B2 controls its mass by every quarter-ball
centered in B1. An actual minimizing midpoint keeps both comparison balls
inside the original Ricci domain; no Ricci bound outside B2 is used. -/
theorem riemannianBall_two_mass_le_recenter_quarter_mass
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 0 < Module.finrank ℝ E) (o x : M)
    (hx : x ∈ riemannianBallOf g o 1)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ))) :
    (riemannianVolumeMeasure I M g).real (riemannianBallOf g o 2) ≤
      ricciRecenterMassBound (Module.finrank ℝ E) *
        (riemannianVolumeMeasure I M g).real (riemannianBallOf g x (1 / 4)) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let μ := riemannianVolumeMeasure I M g
  let n := Module.finrank ℝ E
  let A := Real.exp (2 * ((n - 1 : ℕ) : ℝ)) * 4 ^ n
  let B := Real.exp ((n - 1 : ℕ) : ℝ) * 2 ^ n
  let C := Real.exp ((n - 1 : ℕ) : ℝ) * 4 ^ n
  have hball (p q : M) (r : ℝ) : q ∈ riemannianBallOf g p r ↔ dist p q < r := by
    change edist p q < ENNReal.ofReal r ↔ _
    rw [edist_lt_ofReal]
  have hx1 : dist o x < 1 := (hball o x 1).mp hx
  obtain ⟨y, hy1, hy2⟩ := exists_riemannian_midpoint g hg o x
  change dist o y = dist o x / 2 at hy1
  change dist y x = dist o x / 2 at hy2
  have hy1' : dist o y < 1 / 2 := by linarith
  have hy2' : dist y x < 1 / 2 := by linarith
  have hcontain (z : M) (hz : dist o z < 1) :
      riemannianBallOf g z 1 ⊆ riemannianBallOf g o 2 := by
    intro w hw
    apply (hball o w 2).mpr
    have ht := dist_triangle o z w
    have hw' := (hball z w 1).mp hw
    linarith
  have hratio (z : M) (hz : dist o z < 1) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
      μ.real (riemannianBallOf g z 1) ≤
        (Real.exp ((n - 1 : ℕ) : ℝ) * (1 / r) ^ n) *
          μ.real (riemannianBallOf g z r) := by
    have hRicz : ricciBoundedBelowOn g (riemannianBallOf g z 1)
        (-((n - 1 : ℕ) : ℝ)) := fun w hw v => hRic w (hcontain z hz hw) v
    have hh := riemannianBall_volume_le_dimension_power g hg hn z hr hr1 le_rfl hRicz
    have hf := riemannianBall_volume_ne_zero_ne_top g hg z hr
    have ht : ENNReal.ofReal (Real.exp ((n - 1 : ℕ) : ℝ) * (1 / r) ^ n) *
        μ (riemannianBallOf g z r) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.2
    have hh' := ENNReal.toReal_mono ht hh
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity :
      0 ≤ Real.exp ((n - 1 : ℕ) : ℝ) * (1 / r) ^ n)] using! hh'
  have hsub1 : riemannianBallOf g o (1 / 2) ⊆ riemannianBallOf g y 1 := by
    intro w hw
    apply (hball y w 1).mpr
    have ht := dist_triangle y o w
    rw [dist_comm y o] at ht
    have hw' := (hball o w (1 / 2)).mp hw
    linarith
  have hsub2 : riemannianBallOf g y (1 / 2) ⊆ riemannianBallOf g x 1 := by
    intro w hw
    apply (hball x w 1).mpr
    have ht := dist_triangle x y w
    rw [dist_comm x y] at ht
    have hw' := (hball y w (1 / 2)).mp hw
    linarith
  have hA : μ.real (riemannianBallOf g o 2) ≤ A * μ.real (riemannianBallOf g o (1 / 2)) :=
    riemannianBall_two_mass_le_half_mass g hg hn o hRic
  have hB : μ.real (riemannianBallOf g y 1) ≤ B * μ.real (riemannianBallOf g y (1 / 2)) := by
    simpa only [one_div_div, div_one] using! hratio y (by linarith) (r := 1 / 2)
      (by norm_num) (by norm_num)
  have hC : μ.real (riemannianBallOf g x 1) ≤ C * μ.real (riemannianBallOf g x (1 / 4)) := by
    simpa only [one_div_div, div_one] using! hratio x hx1 (r := 1 / 4)
      (by norm_num) (by norm_num)
  have hm1 := measureReal_mono hsub1
    (riemannianBall_volume_ne_zero_ne_top g hg y (by norm_num : (0 : ℝ) < 1)).2
  have hm2 := measureReal_mono hsub2
    (riemannianBall_volume_ne_zero_ne_top g hg x (by norm_num : (0 : ℝ) < 1)).2
  have h1 := hA.trans (mul_le_mul_of_nonneg_left (hm1.trans hB) (by positivity : 0 ≤ A))
  have h2 := h1.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hm2.trans hC) (by positivity : 0 ≤ B)) (by positivity : 0 ≤ A))
  simpa only [ricciRecenterMassBound, A, B, C, n, mul_assoc] using! h2
end DifferentialGeometry
