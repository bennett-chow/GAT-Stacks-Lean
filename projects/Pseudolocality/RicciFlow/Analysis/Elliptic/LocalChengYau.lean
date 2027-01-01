/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Elliptic.DistanceCutoffSupports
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

/-- The actual local harmonic logarithmic gradient estimate. Every cutoff
and lower support is constructed internally from the complete reference
metric and its local Ricci lower bound on the original twice-radius ball. -/
theorem local_cheng_yau_squared_explicit
    (g : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) {κ r Csq : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r)
    (hCsq : 0 ≤ Csq) (hsq : ∀ z : ℝ, deriv value z ^ 2 ≤ Csq * value z)
    (o : M) {u : M → ℝ}
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u (riemannianBallOf g o (2 * r)))
    (hpos : ∀ y ∈ riemannianBallOf g o (2 * r), 0 < u y)
    (hharm : ∀ y ∈ riemannianBallOf g o (2 * r), laplacian (LeviCivita g) g u y = 0)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (2 * r)) (-κ))
    (x : M) (hx : x ∈ riemannianClosedBallOf g o r) :
    g.inner x (gradientFun g (fun z => Real.log (u z)) x)
      (gradientFun g (fun z => Real.log (u z)) x) ≤
      (Module.finrank ℝ E : ℝ) *
        (2 * κ + ((2 / r) * derivBound *
          (2 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / r +
            ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * Real.sqrt κ) +
          (2 / r) ^ 2 * derivBound) +
          ((Module.finrank ℝ E : ℝ) + 2) * ((2 / r) ^ 2 * Csq)) := by
  let : NeZero (Module.finrank ℝ E) := ⟨ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) hn)⟩
  let U := riemannianBallOf g o (2 * r)
  let η := localHarmonicCutoff g o r
  have hU : IsOpen U :=
    isOpen_lt (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist g o)
      continuous_const
  have hsupport : tsupport η ⊆ U := by
    intro y hy
    have hh := localHarmonicCutoff_tsupport_subset g o hr hy
    exact lt_of_le_of_lt hh ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
  have hC := derivBound_nonneg
  apply positive_harmonic_gradient_bound_of_lower_supports g hU hu
    (continuous_localHarmonicCutoff g o r) (localHarmonicCutoff_hasCompactSupport g hc o hr)
    hsupport hpos hharm hκ (by positivity) (by positivity) hRic
    (fun y _ => (localHarmonicCutoff_mem_Icc g o y r).2) ?_ x
    (localHarmonicCutoff_eq_one g o x hr hx)
  intro y hy _
  exact localHarmonicCutoff_lower_support g hc hn hκ hr hCsq hsq o y hy hRic

end RicciFlow.Analysis.Elliptic
