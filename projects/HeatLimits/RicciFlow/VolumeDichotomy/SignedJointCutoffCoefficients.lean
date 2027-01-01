/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedJointDivergenceAtlas
import RicciFlow.VolumeDichotomy.SignedAxialExteriorAtlasData
import RicciFlow.VolumeDichotomy.SignedAxialGlobalOriginal

import RicciFlow.VolumeDichotomy.SignedIntrinsicGradientBounds
import RicciFlow.VolumeDichotomy.SignedUnorientedEnergyBound
import RicciFlow.VolumeDichotomy.SignedJointDivergenceDensity
import RicciFlow.VolumeDichotomy.SignedActiveRatioReaction
import RicciFlow.VolumeDichotomy.SignedIntrinsicTopFloor

/-! # Uniform coefficients of the signed cutoff and Gaussian error -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Soliton DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open Bundle
open scoped Manifold ContDiff Topology Matrix BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The cutoff gradient and Gaussian ray error are multiplied by uniformly bounded
physical coefficients. One bound works for every principal orientation, joining
scale and admissible Bianchi coefficient. -/
theorem original_joint_cutoff_coefficients_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ a : ℝ, 0 < a ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) a) :
    ∃ B δ₀ : ℝ, 0 < B ∧ 0 < δ₀ ∧ ∀ δ ∈ Ioc 0 δ₀, ∃ F : ℝ, 11 ≤ F ∧
      ∀ {K : Set M} {k : ℝ} (D : SignedJointDivergenceData g f K k)
        (x : M), x ∈ K → F ≤ f x → metricScalarAt g x ≤ 5 → 0 ≤ k → 20*k*δ ≤ 1 →
      let μ := signedPrincipalSpectrum g x (potentialUnitNormal g f x)
      (μ 1+μ 2)/μ 0 ≤ 4*δ → |D.om x| ≤ B ∧
        ∀ ν n : SmoothTangentField (I := 𝓘(ℝ, E)) (M := M),
        BianchiActualPrincipalGerm g f x ν n →
        let e := signedDifferentiationFrame g hdim x
        let X := Real.sqrt (∑ i, g.inner x (metricCov g (fun y => n y) x (e i x))
          (metricCov g (fun y => n y) x (e i x)))
        X + (μ 2 - μ 1) * Real.sqrt (normGradSqFun g D.w x) ≤ B := by
  obtain ⟨V,δv,hV,hδv,hgrad⟩ := original_signed_spectral_gradients_on_ratio_of_zero_avr hn
    hdim hzero κ hcompare hreg hexclude hvol
  obtain ⟨Xc,δx,hXc,hδx,henergy⟩ := original_unoriented_axial_energy_bound_on_ratio_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude hvol
  obtain ⟨_,δs,_,hδs,hspec⟩ := original_signed_active_ratio_reaction_of_zero_avr hn hdim
    hzero κ hcompare hreg hexclude hvol
  obtain ⟨a,F₀,ha,hF₀,hfloor⟩ := original_intrinsic_top_gap_floor_of_zero_avr hn hdim
    hzero κ hcompare hreg hexclude hvol
  let B := max (100 + 1 / (4*a)) (Xc + V)
  refine ⟨B,min δv (min δx (min δs (1/21))),
    (add_pos hXc hV).trans_le (le_max_right _ _),
    lt_min hδv (lt_min hδx (lt_min hδs (by norm_num))),?_⟩
  intro δ hδ
  obtain ⟨dv,hδ'⟩ := le_min_iff.mp hδ.2
  obtain ⟨dx,hδ''⟩ := le_min_iff.mp hδ'
  obtain ⟨ds,h21⟩ := le_min_iff.mp hδ''
  obtain ⟨Fv,_,hv⟩ := hgrad δ ⟨hδ.1,dv⟩
  obtain ⟨Fx,_,hX⟩ := henergy δ ⟨hδ.1,dx⟩
  obtain ⟨Fs,_,hs⟩ := hspec δ ⟨hδ.1,ds⟩
  refine ⟨max F₀ (max Fv (max Fx Fs)),hF₀.trans (le_max_left _ _),?_⟩
  intro K k D x hx hfx hS hk hkδ μ hr
  obtain ⟨hf₀,hfx'⟩ := max_le_iff.mp hfx
  obtain ⟨hfv,hfx''⟩ := max_le_iff.mp hfx'
  obtain ⟨hfx,hfs⟩ := max_le_iff.mp hfx''
  have hw := D.top_eq.filter_mono (nhds_le_nhdsSet hx)
  have hb := D.trace_eq.filter_mono (nhds_le_nhdsSet hx)
  obtain ⟨_,_,hwlo,hwhi,_⟩ := hfloor x hf₀ hS
  have hwv : D.w x = μ 0 := hw.self_of_nhds
  have hbv : D.b x = μ 1 + μ 2 := hb.self_of_nhds
  change 4*a ≤ μ 0 at hwlo
  change μ 0 ≤ 5 at hwhi
  rw [← hwv] at hwlo hwhi
  have hwpos : 0 < D.w x := by linarith only [ha,hwlo]
  obtain ⟨hbabs,_,_,_,hc,_⟩ := hs x hfs hS hr
  change |μ 1 + μ 2| ≤ 20*δ at hbabs
  rw [← hbv] at hbabs
  have hkb : k * |D.b x| ≤ 1 := by linarith only [mul_le_mul_of_nonneg_left hbabs hk,hkδ]
  constructor
  · rw [D.om_eq.self_of_nhdsSet hx]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (show 0 ≤ 4*(D.w x)^2 by positivity),abs_div,abs_mul,abs_of_nonneg hk,
      abs_of_pos hwpos]
    have hsq := pow_le_pow_left₀ hwpos.le hwhi 2
    have hdiv := div_le_div₀ (by norm_num : (0:ℝ) ≤ 1) hkb (by positivity : (0:ℝ) < 4*a) hwlo
    exact (show 4*(D.w x)^2 + k*|D.b x|/D.w x ≤ 100 + 1/(4*a) by
      linarith only [hsq,hdiv]).trans (le_max_left _ _)
  · intro ν n hpr e X
    have hE := hX x hfx hS hr ν n hpr
    have hV' := hv x hfv hS hr D.w D.b hw hb
    change μ 2 - μ 1 ≤ 21*δ at hc
    have hmul := mul_le_mul_of_nonneg_right (show μ 2 - μ 1 ≤ 1 by linarith only [hc,h21])
      (Real.sqrt_nonneg (normGradSqFun g D.w x))
    exact (show X + _ ≤ Xc + V by
      linarith only [hE,hmul,hV',Real.sqrt_nonneg (normGradSqFun g D.b x)]).trans (le_max_right _ _)

end RicciFlow.VolumeDichotomy
