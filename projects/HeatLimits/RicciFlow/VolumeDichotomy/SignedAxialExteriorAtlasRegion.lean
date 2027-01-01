/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialExteriorAtlasRay

/-! # The canonical intrinsic exterior simple-top region is open -/
noncomputable section
open Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- The intrinsic rank-one support region uses only actual scalar functions,
with strict exterior/scalar margins to furnish open geometric patches. -/
def intrinsicExteriorSimpleTopRegion (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (F : ℝ) : Set M :=
  {x | F < f x ∧ metricScalarAt g x < 5 ∧
    signedPrincipalSpectrum g x (potentialUnitNormal g f x) 2 <
      signedPrincipalSpectrum g x (potentialUnitNormal g f x) 0}

/-- Potential regularity and openness are derived from the normalized soliton
and actual spectrum continuity; no smooth spectrum or chart premise is added. -/
theorem intrinsicExteriorSimpleTopRegion_isOpen [SigmaCompactSpace M]
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {F : ℝ} (hF : 11 ≤ F) : IsOpen (intrinsicExteriorSimpleTopRegion g f F) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hp : 0 < normGradSqFun g f x := by
    have hs := hn.2.2 x
    have hf := hF.trans_lt hx.1
    have hsc := hx.2.1
    linarith
  have hμ0 := signedPrincipalSpectrum_continuousAt g f hdim hp 0
  have hμ2 := signedPrincipalSpectrum_continuousAt g f hdim hp 2
  have hdiff := hμ0.sub hμ2
  have hg : 0 < signedPrincipalSpectrum g x (potentialUnitNormal g f x) 0 -
      signedPrincipalSpectrum g x (potentialUnitNormal g f x) 2 := sub_pos.mpr hx.2.2
  filter_upwards [f.contMDiff.continuous.continuousAt.eventually (isOpen_Ioi.mem_nhds hx.1),
    (metricScalar_smooth g).continuous.continuousAt.eventually (isOpen_Iio.mem_nhds hx.2.1),
    hdiff.eventually (isOpen_Ioi.mem_nhds hg)] with y hyf hyS hyg
  exact ⟨hyf, hyS, sub_pos.mp hyg⟩

end RicciFlow.VolumeDichotomy
