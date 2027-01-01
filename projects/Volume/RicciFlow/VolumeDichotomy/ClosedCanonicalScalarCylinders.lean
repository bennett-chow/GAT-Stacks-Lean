/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ClosedCanonicalScalarLower

/-! # Two-sided scalar-scale cylinders from the closed flow -/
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

/-- On every canonical slice, one fixed positive k gives an admissible
two-sided cylinder of radius k/√S about each pole in the transported exterior
region. Its forward end stays strictly before extinction. -/
theorem CandidateCanonicalLimitWitness.scalar_scale_cylinders_of_closed_regularity
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hdim : Module.finrank ℝ E = 4)
    {p : M} (hzero : BallVolumeRatioLimit g p 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (h17 : BamlerUnitSplitStaticStatement E N)
    (hmin : HasMinimalRescaledPoleKernels hn (fun x t => κ x t))
    (hexclude : ZeroAVRCylinderExclusionStatement hn) :
    ∃ m A σ k : ℝ, 0 < m ∧ 0 < A ∧ 0 < σ ∧ 0 < k ∧ (∀ y, m ≤ metricScalarAt g y) ∧
      ∀ (t : ℝ) (x : M), t < 1 →
      A ≤ f (canonicalReferencePoint hn t x) →
      metricScalarAt g (canonicalReferencePoint hn t x) ≤ σ * f (canonicalReferencePoint hn t x) →
      let R := k / Real.sqrt (scalarCanonicalScalar hn t x)
      0 < scalarCanonicalScalar hn t x ∧ R^2 ≤ (1-t)/4 ∧
        AdmissibleCurvatureCylinderAt hn t x R := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; decide⟩
  obtain ⟨ε, hε, hε1, hregular⟩ := W.exists_canonical_coordinate_regularity hdim h17 κ hmin
  have hk := fixedModelKernelInputs_of_positiveSourceComparison hn (fun x t => κ x t)
    (fun x t => inferInstanceAs (IsProbabilityMeasure (κ x t))) hcompare
    (kernelDefectTimeMeasurability_of_kernel hn (fun x t => κ x t) κ (fun _ _ _ => rfl))
  obtain ⟨m, hm, hlower⟩ := scalar_lower_bound_of_canonical_heat_test hn hdim _ hk
    hε hε1 hregular hexclude (ballVolumeRatioLimit_all_centers hn hzero)
  have hesq : ε^2 ≤ ε := by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε1.le)]
  obtain ⟨A, σ, hA, hσ, htest⟩ := singleHeatCoordinateTest_at_scalar_radius hn hdim κ
    hcompare hε hε1 hm hlower hε hesq
  let k := min (ε^2/2) (Real.sqrt m/2)
  have hk : 0 < k := lt_min (by positivity) (by positivity)
  have hkε : k < ε*ε := by
    have h := min_le_left (ε^2/2) (Real.sqrt m/2)
    dsimp only [k]
    nlinarith [sq_pos_of_pos hε]
  have hkm : k^2 ≤ m/4 := by
    have h := sq_le_sq' (show -(Real.sqrt m/2) ≤ k by linarith [Real.sqrt_nonneg m])
      (min_le_right (ε^2/2) (Real.sqrt m/2))
    nlinarith [Real.sq_sqrt hm.le]
  refine ⟨m, A, σ, k, hm, hA, hσ, hk, hlower, ?_⟩
  intro t x ht hAx hratio
  let z := canonicalReferencePoint hn t x
  have hSz : 0 < metricScalarAt g z := hm.trans_le (hlower z)
  have hroot := Real.sqrt_pos.2 hSz
  have hc := hregular z _ (htest z hAx hratio) (k / Real.sqrt (metricScalarAt g z))
    (div_pos hk hroot) (by
    rw [← mul_div_assoc]
    exact div_lt_div_of_pos_right hkε hroot)
  have hscale := scalarCanonicalScalar_reference hn ht x
  have htpos : 0 < 1-t := by linarith
  have hSt : 0 < scalarCanonicalScalar hn t x := by
    rw [hscale]
    exact mul_pos (inv_pos.mpr htpos) hSz
  refine ⟨hSt, ?_, admissible_scalar_radius_at_of_reference hn ht hc⟩
  rw [div_pow, Real.sq_sqrt hSt.le]
  apply (div_le_iff₀ hSt).2
  have hscaled : (1-t) * scalarCanonicalScalar hn t x = metricScalarAt g z := by
    rw [hscale, ← mul_assoc, mul_inv_cancel₀ htpos.ne', one_mul]
  nlinarith [hlower z]

end RicciFlow.VolumeDichotomy
