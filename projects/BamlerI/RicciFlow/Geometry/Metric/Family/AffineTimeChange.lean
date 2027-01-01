/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.EndpointRegularity
import DifferentialGeometry.Analysis.Integration.Measure.Family.Defs
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # Actual metric families under affine time changes -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Metric.Family
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The original local coefficient extensions pull back under every affine
time change, including reversal. Their domain is the exact preimage of the
original slab; no continuation beyond an original endpoint is introduced. -/
theorem LocallySmoothOn.comp_affine
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hg : LocallySmoothOn g J) (α β : ℝ) :
    LocallySmoothOn (fun t => g (α * t + β)) {t | α * t + β ∈ J} := by
  let Φ : ℝ × M → ℝ × M := fun p => (α * p.1 + β, p.2)
  have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ Φ :=
    ((contMDiff_const.mul contMDiff_fst).add contMDiff_const).prodMk contMDiff_snd
  intro p hp
  obtain ⟨U, hU, l, hl, he⟩ := hg (Φ p) ⟨hp.1, hp.2⟩
  refine ⟨Φ ⁻¹' U, hΦ.continuous.continuousAt.preimage_mem_nhds hU,
    fun z => l (Φ z), ?_, ?_⟩
  · exact hl.comp hΦ.contMDiffOn (fun _ hz => hz)
  · intro z hz hzs
    exact he (Φ z) hz ⟨hzs.1, hzs.2⟩

/-- The actual volume-rate trace changes sign under time reflection. This
identity uses the canonical chart-matrix definition and the unconditional
one-variable derivative transformation, not an assumed evolution equation. -/
theorem traceTimeDerivMetric_reflect [FiniteDimensional ℝ E]
    (g : ℝ → SmoothRiemannianMetric I M) (c t : ℝ) (x : M) :
    traceTimeDerivMetric I (fun s => g (c - s)) t x =
      -traceTimeDerivMetric I g (c - t) x := by
  unfold traceTimeDerivMetric
  have hd (i j : Fin (Module.finrank ℝ E)) :
      deriv (fun s => Tensor.Coordinates.chartGramMatrix (g (c - s)) x x i j) t =
      -deriv (fun s => Tensor.Coordinates.chartGramMatrix (g s) x x i j) (c - t) :=
    deriv_comp_const_sub (fun s => Tensor.Coordinates.chartGramMatrix (g s) x x i j) c t
  simp only [hd]
  have he : (Matrix.of fun i j => -deriv
      (fun s => Tensor.Coordinates.chartGramMatrix (g s) x x i j) (c - t)) =
      -(Matrix.of fun i j => deriv
        (fun s => Tensor.Coordinates.chartGramMatrix (g s) x x i j) (c - t)) := rfl
  rw [he, Matrix.mul_neg, Matrix.trace_neg]

end RicciFlow.Geometry.Metric.Family
