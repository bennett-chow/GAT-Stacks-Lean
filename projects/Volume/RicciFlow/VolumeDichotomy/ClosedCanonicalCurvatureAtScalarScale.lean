/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ClosedCanonicalScalarCylinders

/-! # Proposition 2.1 on a classical singularity model -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2
  PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.sigmaCompact PointedFlowData.t2
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


open Function RicciFlow.Bamler.Structure
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

open RicciFlow.Bamler.Entropy
open ProbabilityTheory
open scoped ENNReal

open RicciFlow.Analysis.Heat.Evolving.Pseudolocality

/-- The uniform scalar gap, curvature radius, all spatial derivatives and the
scalar time derivative. The threshold, relative cutoff, radius coefficient
and derivative constants precede the quantifiers over time and space. -/
theorem CandidateCanonicalLimitWitness.curvature_at_scalar_scale_of_closed_regularity
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hdim : Module.finrank ℝ E = 4)
    {p : M} (hzero : BallVolumeRatioLimit g p 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (h17 : BamlerUnitSplitStaticStatement E N)
    (hmin : HasMinimalRescaledPoleKernels hn (fun x t => κ x t))
    (hexclude : ZeroAVRCylinderExclusionStatement hn) :
    ∃ m f₀ σ c C : ℝ, ∃ Cj : ℕ → ℝ,
      0 < m ∧ 0 < f₀ ∧ 0 < σ ∧ 0 < c ∧ 0 < C ∧ (∀ j, 0 < Cj j) ∧
      (∀ x, m ≤ metricScalarAt g x) ∧ ∀ (t : ℝ) (x : M), t < 1 →
      f₀ ≤ f (canonicalReferencePoint hn t x) →
      metricScalarAt g (canonicalReferencePoint hn t x) ≤ σ * f (canonicalReferencePoint hn t x) →
      let S := scalarCanonicalScalar hn t x
      ENNReal.ofReal (c / Real.sqrt S) ≤ parabolicCurvatureRadius hn t x ∧
        AdmissibleCurvatureCylinderAt hn t x (c / Real.sqrt S) ∧
        (∀ j : ℕ, scalarScaleRmDerivativeNorm hn j t x ≤ Cj j * S^((1 : ℝ) + (j : ℝ)/2)) ∧
        |deriv (fun s => scalarCanonicalScalar hn s x) t| ≤ C * S^2 := by
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; decide⟩
  obtain ⟨m, f₀, σ, c, hm, hf₀, hσ, hc, hlower, hregion⟩ :=
    W.scalar_scale_cylinders_of_closed_regularity hdim hzero κ hcompare h17 hmin hexclude
  obtain ⟨A, hA⟩ := exists_standardLocalShi (I := 𝓘(ℝ, E)) (M := M)
  let Cj := fun j : ℕ => max 1 (A j) / c^(2+j)
  let D := (Module.finrank ℝ E : ℝ)^6 * (max 1 (A 2) / c^4) +
    2 * (Module.finrank ℝ E : ℝ)^4 * (max 1 (A 0) / c^2)^2
  have hCj (j : ℕ) : 0 < Cj j := div_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    (pow_pos hc _)
  refine ⟨m, f₀, σ, c, max 1 D, Cj, hm, hf₀, hσ, hc, lt_of_lt_of_le zero_lt_one
    (le_max_left _ _), hCj, hlower, ?_⟩
  intro t x ht hfx hsx
  obtain ⟨hS, _, hcyl⟩ := hregion t x ht hfx hsx
  refine ⟨hcyl.le_parabolicCurvatureRadius, hcyl,
    allOrders_of_admissibleAt_scalarScale hn A hA ht x hc hS hcyl, ?_⟩
  exact (scalarTimeDerivative_of_admissibleAt_scalarScale hn A hA ht x hc hS hcyl).trans
    (mul_le_mul_of_nonneg_right (le_max_right 1 D) (sq_nonneg _))

end RicciFlow.VolumeDichotomy
