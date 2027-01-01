/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedRotationEveryGerm
import RicciFlow.VolumeDichotomy.SignedTopProjectionBoundAny
import RicciFlow.VolumeDichotomy.SignedGapFirstOrderExterior

import RicciFlow.VolumeDichotomy.SignedPrincipalEnergyTransfer
import RicciFlow.VolumeDichotomy.SignedExteriorAxialEnergy
import RicciFlow.VolumeDichotomy.SignedInnerTopDomain
import RicciFlow.VolumeDichotomy.SignedAxialExteriorAtlasGerm

/-! # Upper bound for the physical top-line energy before the joining scale -/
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

/-- The ambient Dirichlet energy of every local unit principal field has a uniform
bound on the small-ratio region, independent of the joining scale and orientation. -/
theorem original_unoriented_axial_energy_bound_on_ratio_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ c : ℝ, 0 < c ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) c) :
    ∃ C δ₀ : ℝ, 0 < C ∧ 0 < δ₀ ∧ ∀ δ ∈ Ioc 0 δ₀, ∃ F : ℝ, 11 ≤ F ∧
      ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
        let μ := fun y => signedPrincipalSpectrum g y (potentialUnitNormal g f y)
        (μ x 1+μ x 2)/μ x 0 ≤ 4*δ →
        ∀ ν n : SmoothTangentField (I := 𝓘(ℝ, E)) (M := M),
          BianchiActualPrincipalGerm g f x ν n →
          let frame := signedDifferentiationFrame g hdim x
          Real.sqrt (∑ i, g.inner x (metricCov g (fun y => n y) x (frame i x))
            (metricCov g (fun y => n y) x (frame i x))) ≤ C := by
  obtain ⟨γ,δ₀,hγ,hδ,hregion⟩ := original_inner_ratio_top_domain_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude hvol
  obtain ⟨Fb,C,hFb,hC,hbound⟩ := original_signed_axial_energy_bound_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude hγ
  refine ⟨C,δ₀,hC,hδ,?_⟩
  intro δ hd
  obtain ⟨Fg,_,hgeo⟩ := hregion δ hd
  refine ⟨max Fb Fg,hFb.trans (le_max_left _ _),?_⟩
  intro x hf hs μ hratio ν n hpr frame
  have hx := (le_max_left _ _).trans hf
  have hp : 0 < normGradSqFun g f x := by linarith only [hn.2.2 x,hFb,hx,hs]
  obtain ⟨v,hv,ho,hdg,_,_⟩ := exists_frame_for_signedPrincipalSpectrum g hdim x _
    (potentialUnitNormal_unit g f x hp)
  change v 0 = potentialUnitNormal g f x at hv
  obtain ⟨G⟩ := exists_potentialSynchronousFrameAt g f x hp (fun j => v j.succ)
    (fun j => by rw [← hv,ho]; exact ite_eq_right (Fin.succ_ne_zero j))
    (fun i j => by simpa only [Fin.succ_inj] using ho i.succ j.succ)
  obtain ⟨hgap,hdom⟩ := hgeo x ((le_max_right _ _).trans hf) hs hratio
  have hd' := G.hodge_center.trans hdg
  have hdom' := hdom v G hdg
  obtain ⟨u,_,hu,hue⟩ := exists_horizontal_unit_top_field g f x _ G (μ x) 0 hd'
    (fun j hj => by linarith only [hgap j hj,hγ]) hdom'
  obtain ⟨_,_,w,_,he⟩ := exists_exterior_smooth_principal_germ g f hdim x hp
    (show μ x 2 < μ x 0 by linarith only [hγ,hgap 2 (by decide)])
  have hsgn := signed_principal_field_germ_eq_or_neg hdim x hp ν n hpr G u w
    (he.mono fun _ hy => hy.2.1) hue
  let t := topCoefficientsField G.horizontal u
  have hsame : (∑ i, g.inner x (metricCov g (fun y => t y) x (frame i x))
      (metricCov g (fun y => t y) x (frame i x))) =
      ∑ i, g.inner x (metricCov g (fun y => n y) x (frame i x))
        (metricCov g (fun y => n y) x (frame i x)) := by
    apply Finset.sum_congr rfl
    exact fun i _ => signed_principal_covariant_energy_congr g n t x hsgn (frame i x)
  rw [← hsame]
  exact hbound x hx hs _ G (μ x) 0 hd' hgap hdom' u hu hue

end RicciFlow.VolumeDichotomy
