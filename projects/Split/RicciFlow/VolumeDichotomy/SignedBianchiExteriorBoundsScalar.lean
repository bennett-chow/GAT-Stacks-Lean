/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedInnerTopDomain

/-! # Actual scalar coefficient bounds for the canonical Bianchi test -/
noncomputable section
open Bundle Filter Set MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology BigOperators Matrix Matrix.Norms.Frobenius
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual top value, lower trace and Bianchi denominator have uniform
bounds on the small inner ratio band, with no local frame or test chosen. -/
theorem original_inner_bianchi_scalar_bounds_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ c : ℝ, 0 < c ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) c) :
    ∃ D δ₀ : ℝ, 0 < D ∧ 0 < δ₀ ∧ ∀ δ ∈ Ioc 0 δ₀, ∃ F : ℝ, 11 ≤ F ∧
      ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      let μ := signedPrincipalSpectrum g x (potentialUnitNormal g f x)
      (μ 1+μ 2)/μ 0 ≤ 4*δ →
        |μ 0| ≤ 5 ∧ |μ 1+μ 2| ≤ 20 ∧ D ≤ μ 0-(μ 1+μ 2)/2 := by
  obtain ⟨m,FM,hm,hFM,hfloor⟩ := original_intrinsic_top_gap_floor_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude hvol
  obtain ⟨_,δA,_,hδA,hactive⟩ := original_signed_active_ratio_reaction_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude hvol
  refine ⟨3*m,min δA (1/8),by positivity,lt_min hδA (by norm_num),?_⟩
  intro δ hδ
  obtain ⟨FA,_,hA⟩ := hactive δ ⟨hδ.1,hδ.2.trans (min_le_left _ _)⟩
  refine ⟨max FM FA,hFM.trans (le_max_left _ _),?_⟩
  intro x hx hS μ hr
  obtain ⟨_,_,hw,hW,hden⟩ := hfloor x ((le_max_left _ _).trans hx) hS
  have hlow := (hA x ((le_max_right _ _).trans hx) hS hr).1
  have hsmall : δ ≤ (1/8:ℝ) := hδ.2.trans (min_le_right _ _)
  have hratio : (μ 1+μ 2)/μ 0 ≤ 1/2 := by linarith
  have hd := (hden hratio).2
  refine ⟨?_,?_,hd⟩
  · exact (abs_le).2 ⟨by linarith only [hw,hm],hW⟩
  · linarith only [hlow,hsmall]

end RicciFlow.VolumeDichotomy
