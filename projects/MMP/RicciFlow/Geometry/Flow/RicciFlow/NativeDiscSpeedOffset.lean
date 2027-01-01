/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscGramSpeed

/-! # The fixed offset of the adapted chart volume -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

/-- A single interior clock determines a smooth chart offset.
Only positivity is required of the fixed multiplier itself. -/
def nativeDiscSpeedOffsetContract (h : SmoothRiemannianMetric II M) : Prop :=
  ∀ (T τ : ℝ) (g : ℝ → SmoothRiemannianMetric II M) (W : M → ℝ)
    (f v : ℝ → C^∞⟮II, M; ℝ⟯), τ ∈ Ioo 0 T → (∀ y, 0 < W y) →
    ContMDiffOn (𝓘(ℝ).prod II) 𝓘(ℝ) ∞ (fun p : ℝ × M => f p.1 p.2)
      (Ioo 0 T ×ˢ univ) →
    (∀ t ∈ Ioo 0 T, ∀ y, HasDerivAt (fun r => f r y) (v t y) t) →
    (∀ t ∈ Ioo 0 T, ∀ y, v t y = 2 * Real.log (riemannianVolumeDensity h (g t) y / W y)) →
    ∀ x : M,
      let q := chartAt E x
      let w := fun t => ⇑(f t) ∘ q.symm
      ContDiffOn ℝ ∞ (Function.uncurry w) (Ioo 0 T ×ˢ q.target) ∧
        ∃ H : E → ℝ, ContDiffOn ℝ ∞ H q.target ∧
          ∀ t ∈ Ioo 0 T, ∀ z ∈ q.target,
            HasDerivAt (fun r => w r z) (2 * logDensityE (g t) x z + H z) t

/-- Subtract the density equation at one fixed time. The two
fixed multiplier terms cancel pointwise in the same chart. -/
theorem native_disc_speed_offset (h : SmoothRiemannianMetric II M) :
    nativeDiscSpeedOffsetContract h := by
  intro T τ g W f v ht hp hf hd he x q w
  have hc := contMDiffOn_symm_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I := II) (n := ∞) x)
  have hw : ContDiffOn ℝ ∞ (Function.uncurry w) (Ioo 0 T ×ˢ q.target) :=
    FCapacityPotentialTimeEvolution.contDiffOn_of_contMDiffOn_prod
      (hf.comp ((contMDiffOn_id (s := Ioo 0 T)).prodMap hc) fun _ h => ⟨h.1, mem_univ _⟩)
  have hv : ContDiffOn ℝ ∞ (fun z => v τ (q.symm z)) q.target :=
    ((v τ).contMDiff.comp_contMDiffOn hc).contDiffOn
  have hsub : q.target ⊆ (extChartAt II x).target := by
    rw [extChartAt_target]
    exact fun z hz => ⟨hz, ⟨z, rfl⟩⟩
  let H := fun z => v τ (q.symm z) - 2 * logDensityE (g τ) x z
  have hs : ContDiffOn ℝ ∞ H q.target :=
    hv.sub (contDiffOn_const.mul ((logDensityE_contDiffOn (g τ) x).mono hsub))
  refine ⟨hw, H, hs, ?_⟩
  intro t ht' z hz
  apply (hd t ht' (q.symm z)).congr_deriv
  have hq (s) (hs' : s ∈ Ioo 0 T) : v s (q.symm z) =
      2 * (logDensityE (g s) x z - (logDensityE h x z + Real.log (W (q.symm z)))) :=
    (native_disc_clock_adapted h W (g s) (v s) hp).mp (he s hs') x z (hsub hz)
  unfold H
  rw [hq t ht', hq τ ht]
  ring

end DifferentialGeometry.PDE.RicciFlow
end
