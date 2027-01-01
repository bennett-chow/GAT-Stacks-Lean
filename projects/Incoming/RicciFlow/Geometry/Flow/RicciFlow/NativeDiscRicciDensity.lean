/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscJetRate

/-! # The Ricci tensor in a fixed volume chart -/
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

open DifferentialGeometry.Geometry
open FCapacityCanonicalApproximation FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof
open FCapacityReferenceVolumeRicci FCapacityReferenceVolumeRicciProof

/-- The chart stays fixed as the evaluation point moves.
The density is taken in the canonical real coordinate basis. -/
def nativeDiscRicciDensityContract (g : SmoothRiemannianMetric II M) : Prop :=
  CanonicalKahlerPotential.IsKahler g → ∀ x : M,
    let c := chartAt E x
    let L := logDensityE g x
    ∀ z ∈ c.target,
      let y := c.symm z
      let d := mfderiv II II c.symm z
      ContDiffAt ℝ 2 L z ∧ ∀ v : E, nativeDiscLevi L z v = -ricciTensor g y (d v) (d v)

open private hermitian_reference from RicciFlow.Geometry.Flow.RicciFlow.NativePhysicalTraceMass
open private clock_metric_pair from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockSolution
open private smooth_extension from RicciFlow.Geometry.Flow.RicciFlow.NativeHermitianTest

omit [SigmaCompactSpace M] in
/-- Extend the logarithm only near the evaluation point. Change
charts in its complex Hessian before evaluating the Ricci form. -/
theorem native_disc_ricci_density (g : SmoothRiemannianMetric II M) :
    nativeDiscRicciDensityContract g := by
  intro hg x c L z hz y d
  let Ω := canonicalFundamentalForm g
  have hm : MetricOfForm g Ω := clock_metric_pair g hg
  have h₁ : IsReal11 Ω := (hermitian_reference g hg.1).1
  have h₂ : ∀ p, PosAt Ω p := by
    intro p v hv
    rw [← hm]
    exact g.pos p v hv
  have he : formMetric Ω h₁ h₂ = g := by
    apply SmoothRiemannianMetric.ext_inner
    intro p a w
    exact (formMetric_inner Ω h₁ h₂ p a w).trans (hm p a w).symm
  let l := chartLogDensity Ω h₁ h₂ x
  have hl : L = l ∘ c.symm := by
    unfold l chartLogDensity
    rw [he]
    rfl
  have hy : y ∈ c.source := c.map_target hz
  have hs := chartLogDensity_contMDiffOn Ω h₁ h₂ x
  obtain ⟨f, hf⟩ := smooth_extension (isCompact_singleton (x := y)) c.open_source
    (singleton_subset_iff.mpr hy) l (fun _ hp => hs.contMDiffAt (c.open_source.mem_nhds hp))
  have heq := hf y (mem_singleton _)
  have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := ∞) x
  have hγ := contMDiffAt_symm_of_mem_maximalAtlas hc hz
  have hL : L =ᶠ[𝓝 z] ⇑f ∘ c.symm := by
    rw [hl]
    exact heq.symm.comp_tendsto hγ.continuousAt
  obtain ⟨hsm, hlevi⟩ := native_disc_intrinsic_levi f c.symm z L hγ hL
  refine ⟨hsm, ?_⟩
  intro v
  let a := d v
  have hr := kahlerRicci_eq_volumeRicci Ω h₁ h₂ g hm hg.2
    (isVolumeRicciForm_volumeRicciForm Ω h₁ h₂) y a (J y a)
  have hJ : ricciFormAt g y a (J y a) = ricciTensor g y a a :=
    CanonicalKahlerRicciCompatibility.ricciTensor_canonicalJ g hg.1 hg.2 y a a
  rw [hlevi v, manifoldDdc_eq_localDdc, localDdc_congr heq,
    localDdc_chartLogDensity_eq Ω h₁ h₂ y x (mem_chart_source E y) hy]
  rw [volumeRicciForm_apply, hJ] at hr
  exact neg_eq_iff_eq_neg.mp hr

end DifferentialGeometry.PDE.RicciFlow
end
