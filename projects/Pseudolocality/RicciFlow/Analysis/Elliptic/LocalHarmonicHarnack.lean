/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Elliptic.NormalizedChengYau
import RicciFlow.Analysis.Elliptic.GradientOscillation
import RicciFlow.Analysis.Elliptic.ChengYauConstant
import RicciFlow.Analysis.Elliptic.LowerSupportChengYau

/-! # Local Cheng--Yau estimate from the actual local Ricci bound -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Analysis.CutoffProfile
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Analysis.Elliptic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Actual logarithmic oscillation on the inner half-ball from only the
local positive harmonic equation and the local Ricci lower bound. -/
theorem local_harmonic_log_oscillation
    (g : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) {κ r : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r)
    (o : M) {u : M → ℝ}
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u (riemannianBallOf g o (2 * r)))
    (hpos : ∀ y ∈ riemannianBallOf g o (2 * r), 0 < u y)
    (hharm : ∀ y ∈ riemannianBallOf g o (2 * r), laplacian (LeviCivita g) g u y = 0)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (2 * r)) (-κ))
    (x y : M) (hx : x ∈ riemannianClosedBallOf g o (r / 2))
    (hy : y ∈ riemannianClosedBallOf g o (r / 2)) :
    |Real.log (u x) - Real.log (u y)| ≤
      localHarmonicGradientConstant (Module.finrank ℝ E) * (1 + r * Real.sqrt κ) := by
  let C := localHarmonicGradientConstant (Module.finrank ℝ E)
  let B := C * (1 / r + Real.sqrt κ)
  have hC : 0 < C := localHarmonicGradientConstant_pos
    (lt_of_lt_of_le (by decide : 0 < 2) hn)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hsub : riemannianBallOf g o r ⊆ riemannianBallOf g o (2 * r) :=
    riemannianBallOf_mono g o (by linarith)
  have hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 (fun z => Real.log (u z)) (riemannianBallOf g o r) :=
    ((hu.log (fun z hz => (hpos z hz).ne')).of_le (by simp)).mono hsub
  have hgrad (z : M) (hz : z ∈ riemannianBallOf g o r) :
      Real.sqrt (g.inner z (gradientFun g (fun w => Real.log (u w)) z)
        (gradientFun g (fun w => Real.log (u w)) z)) ≤ B :=
    local_cheng_yau_gradient_estimate g hc hn hκ hr o hu hpos hharm hRic z (by
      change riemannianEDistOf g o z ≤ ENNReal.ofReal r
      exact le_of_lt hz)
  have hosc (z : M) (hz : z ∈ riemannianClosedBallOf g o (r / 2)) :
      |Real.log (u z) - Real.log (u o)| ≤ B * (r / 2) :=
    abs_sub_le_of_local_gradient_bound g o hf hB hgrad (by positivity) (by linarith) hz
  have htri := abs_sub_le (Real.log (u x)) (Real.log (u o)) (Real.log (u y))
  rw [abs_sub_comm (Real.log (u o)) (Real.log (u y))] at htri
  have hh : |Real.log (u x) - Real.log (u y)| ≤ B * r := by
    linarith [hosc x hx, hosc y hy]
  have heq : B * r = C * (1 + r * Real.sqrt κ) := by
    dsimp only [B]
    field_simp
  exact hh.trans_eq heq

/-- Actual local elliptic Harnack inequality with dimension-only dependence,
valid without connectedness, noncollapsing or global Ricci assumptions. -/
theorem local_harmonic_harnack
    (g : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) {κ r : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r)
    (o : M) {u : M → ℝ}
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u (riemannianBallOf g o (2 * r)))
    (hpos : ∀ y ∈ riemannianBallOf g o (2 * r), 0 < u y)
    (hharm : ∀ y ∈ riemannianBallOf g o (2 * r), laplacian (LeviCivita g) g u y = 0)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (2 * r)) (-κ))
    (x y : M) (hx : x ∈ riemannianClosedBallOf g o (r / 2))
    (hy : y ∈ riemannianClosedBallOf g o (r / 2)) : u x ≤
    Real.exp (localHarmonicGradientConstant (Module.finrank ℝ E) *
      (1 + r * Real.sqrt κ)) * u y := by
  have hmem (z : M) (hz : z ∈ riemannianClosedBallOf g o (r / 2)) :
      z ∈ riemannianBallOf g o (2 * r) :=
    lt_of_le_of_lt hz ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
  have hxpos := hpos x (hmem x hx)
  have hypos := hpos y (hmem y hy)
  have hlog := local_harmonic_log_oscillation g hc hn hκ hr o hu hpos hharm hRic x y hx hy
  have hle := (le_abs_self (Real.log (u x) - Real.log (u y))).trans hlog
  have he := Real.exp_le_exp.mpr (by linarith : Real.log (u x) ≤
    localHarmonicGradientConstant (Module.finrank ℝ E) * (1 + r * Real.sqrt κ) + Real.log (u y))
  simpa only [Real.exp_add, Real.exp_log hxpos, Real.exp_log hypos] using he

end RicciFlow.Analysis.Elliptic
