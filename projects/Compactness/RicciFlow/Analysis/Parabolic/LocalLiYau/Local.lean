/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalLiYau.LowerSupports
import RicciFlow.Analysis.Elliptic.DistanceCutoffSupports

/-! # Local Li--Yau control from the original local Ricci hypothesis -/
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Analysis.CutoffProfile
open RicciFlow.Analysis.Elliptic
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Local parameter-two Li--Yau with every compact distance cutoff and lower
support constructed from the actual complete metric. Ricci control is imposed
only on the original twice-radius ball. -/
theorem local_li_yau_explicit
    {D : RealTimeInterval} (g : SmoothRiemannianMetric I M)
    (hc : RiemannianMetricComplete g) (hn : 2 ≤ Module.finrank ℝ E)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (D.regular ×ˢ univ))
    (hslice : ∀ t : ℝ, t ∈ D.carrier → ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (hpos : ∀ t : ℝ, t ∈ D.carrier → ∀ x : M, 0 < u t x)
    (hpde : ∀ t : ℝ, t ∈ D.regular → ∀ x : M,
      HasDerivAt (fun s => u s x) (laplacian (LeviCivita g) g (u t) x) t)
    {T : ℝ} (hT : 0 < T) (hslab : Icc 0 T ⊆ D.regular)
    {κ r Csq : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r)
    (hCsq : 0 ≤ Csq) (hsq : ∀ z : ℝ, deriv value z ^ 2 ≤ Csq * value z)
    (o : M) (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (2 * r)) (-κ))
    (x : M) (hx : x ∈ riemannianClosedBallOf g o r) :
    liYauQuantityWithParameter g 2 (fun τ z => Real.log (u τ z)) T x ≤
      2 * (Module.finrank ℝ E : ℝ) *
        (1 / T + ((2 / r) * derivBound *
          (2 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / r +
            ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * Real.sqrt κ) +
          (2 / r) ^ 2 * derivBound) +
          (2 + 2 * (Module.finrank ℝ E : ℝ)) * ((2 / r) ^ 2 * Csq) + 2 * κ) := by
  let : NeZero (Module.finrank ℝ E) := ⟨ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) hn)⟩
  let η := localHarmonicCutoff g o r
  have hsupport : tsupport η ⊆ riemannianBallOf g o (2 * r) := by
    intro y hy
    have hh := localHarmonicCutoff_tsupport_subset g o hr hy
    exact lt_of_le_of_lt hh ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
  have hC := derivBound_nonneg
  apply liYau_bound_of_lower_supports g u hu hslice hpos hpde hT hslab
    (continuous_localHarmonicCutoff g o r) (localHarmonicCutoff_hasCompactSupport g hc o hr)
    (fun y => localHarmonicCutoff_mem_Icc g o y r) hκ (by positivity) (by positivity)
    (fun y hy => hRic y (hsupport hy)) ?_ x (localHarmonicCutoff_eq_one g o x hr hx)
  intro y hy
  exact localHarmonicCutoff_lower_support g hc hn hκ hr hCsq hsq o y
    (hsupport (subset_tsupport η hy.ne')) hRic

end RicciFlow.Analysis.Parabolic
