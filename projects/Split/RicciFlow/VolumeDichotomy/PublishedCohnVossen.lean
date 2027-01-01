/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.SurfaceScalarBoundNormed
import DifferentialGeometry.Topology.Morse.NormalForm.Local
import RicciFlow.VolumeDichotomy.ScalarSpatialDifferential

/-! Cohn--Vossen in the exact scalar normalization needed by the surface
argument. Chow--Lu--Ni, *Hamilton's Ricci Flow*,
GSM77/tex/chapters/chapter9.tex, equation `yah Cohn Vossen`, gives
∫ S dvol ≤ 4π on a complete noncompact positive-curvature surface (S=2K).
MSM135/tex/chapters/chapter1.tex, the theorem entitled "Conformal structure
of surface with finite total curvature", also states the Cohn--Vossen
inequality for K₊, K₋ and Euler characteristic. This general published
surface theorem is an explicit parameter, never an axiom or scalar bound.
Compact surfaces are handled directly by continuity and compactness. -/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy

/-- The precise general noncompact Cohn--Vossen input, in actual scalar
curvature measure normalization, on the standard smooth surface model. -/
def CohnVossenSurfaceStatement : Prop :=
  ∀ (N : Type u) [TopologicalSpace N]
    [ChartedSpace (DifferentialGeometry.Topology.Morse.MorseModel 2) N]
    [IsManifold 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2) ∞ N]
    [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N],
    ∀ g : SmoothRiemannianMetric 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2) N,
      RiemannianMetricComplete g → (∀ x, 0 < metricScalarAt g x) →
      ¬ IsCompact (univ : Set N) →
      ((riemannianVolumeMeasure
        𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2) N g).withDensity
         (fun x => ENNReal.ofReal (metricScalarAt g x))) univ ≤
        ENNReal.ofReal (4*Real.pi)

variable {N : Type u} [TopologicalSpace N]
  [ChartedSpace (DifferentialGeometry.Topology.Morse.MorseModel 2) N]
  [IsManifold 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2) ∞ N]
  [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2) N)]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- A complete positive surface with actual differential and spatial
noncollapse estimates has bounded scalar. The general total-curvature
input is needed only in the noncompact case. -/
theorem surface_scalar_bounded_of_cohnVossen
    (g : SmoothRiemannianMetric 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2) N)
    (hcomplete : RiemannianMetricComplete g) {η κ : ℝ}
    (hη : 2 ≤ η) (hκ : 0 < κ) (hpos : ∀ x, 0 < metricScalarAt g x)
    (hgrad : SpatialScalarDifferentialBound g η) (hnc : SpatialScalarNoncollapse g κ)
    (hCV : CohnVossenSurfaceStatement.{u}) (p : N) :
    ∃ B : ℝ, ∀ x, metricScalarAt g x ≤ B := by
  classical
  by_cases hc : IsCompact (univ : Set N)
  · obtain ⟨B,hB⟩ := hc.bddAbove_image (metricScalar_smooth g).continuous.continuousOn
    exact ⟨B,fun x => hB ⟨x,mem_univ x,rfl⟩⟩
  · let μ := (riemannianVolumeMeasure
      𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2) N g).withDensity
        (fun x => ENNReal.ofReal (metricScalarAt g x))
    have htotal : μ univ ≤ ENNReal.ofReal (4*Real.pi) := hCV N g hcomplete hpos hc
    let : IsFiniteMeasure μ := ⟨htotal.trans_lt ENNReal.ofReal_lt_top⟩
    exact surface_scalar_bounded_of_finite_total_curvature_normed g
      (by simp [DifferentialGeometry.Topology.Morse.MorseModel]) hcomplete
      (by linarith : 0 < η) hη hκ hpos hgrad hnc p

end RicciFlow.VolumeDichotomy
