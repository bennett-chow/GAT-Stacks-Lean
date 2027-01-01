/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Elliptic.LocalHarmonicHarnack
import RicciFlow.Analysis.Elliptic.GradientOscillation
import RicciFlow.Analysis.Elliptic.ChengYauConstant
import RicciFlow.Analysis.Elliptic.LowerSupportChengYau

/-! # Nonnegative local harmonic functions -/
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

/-- Adding a positive constant and taking its size to zero extends the actual
local Harnack inequality to nonnegative harmonic functions. -/
theorem local_nonnegative_harmonic_harnack
    (g : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) {κ r : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r)
    (o : M) {u : M → ℝ}
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u (riemannianBallOf g o (2 * r)))
    (hnonneg : ∀ y ∈ riemannianBallOf g o (2 * r), 0 ≤ u y)
    (hharm : ∀ y ∈ riemannianBallOf g o (2 * r), laplacian (LeviCivita g) g u y = 0)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (2 * r)) (-κ))
    (x y : M) (hx : x ∈ riemannianClosedBallOf g o (r / 2))
    (hy : y ∈ riemannianClosedBallOf g o (r / 2)) : u x ≤
    Real.exp (localHarmonicGradientConstant (Module.finrank ℝ E) *
      (1 + r * Real.sqrt κ)) * u y := by
  let K := Real.exp (localHarmonicGradientConstant (Module.finrank ℝ E) *
    (1 + r * Real.sqrt κ))
  have hK : 0 < K := Real.exp_pos _
  have hU : IsOpen (riemannianBallOf g o (2 * r)) :=
    isOpen_lt (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist g o)
      continuous_const
  have hshift (ε : ℝ) (hε : 0 < ε) : ε + u x ≤ K * (ε + u y) := by
    have hreg : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun z => ε + u z)
        (riemannianBallOf g o (2 * r)) := contMDiffOn_const.add hu
    have hpositive (z : M) (hz : z ∈ riemannianBallOf g o (2 * r)) :
        0 < ε + u z := add_pos_of_pos_of_nonneg hε (hnonneg z hz)
    have heq (z : M) (hz : z ∈ riemannianBallOf g o (2 * r)) :
        laplacian (LeviCivita g) g (fun w => ε + u w) z = 0 := by
      have hun : ∀ᶠ w in 𝓝 z, MDifferentiableAt I 𝓘(ℝ, ℝ) u w := by
        filter_upwards [hU.mem_nhds hz] with w hw
        exact (hu.contMDiffAt (hU.mem_nhds hw)).mdifferentiableAt (by simp)
      rw [laplacian_add_const (LeviCivita g) g ε hun (gradientFun_mdiffOn g hU hu hz)]
      exact hharm z hz
    exact local_harmonic_harnack g hc hn hκ hr o hreg hpositive heq hRic x y hx hy
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hden : 0 < K + 1 := by linarith
  have heps : 0 < δ / (K + 1) := div_pos hδ hden
  have hh := hshift (δ / (K + 1)) heps
  have hid : (K + 1) * (δ / (K + 1)) = δ := mul_div_cancel₀ δ hden.ne'
  dsimp only [K] at hh hid
  nlinarith

end RicciFlow.Analysis.Elliptic
