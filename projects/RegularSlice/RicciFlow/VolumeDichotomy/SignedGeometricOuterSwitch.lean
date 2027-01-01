/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedExteriorOuterAbsorption
import RicciFlow.VolumeDichotomy.SignedGeometricInnerSwitch

/-! # The scalar multiplier on the outer switching region -/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Operator
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Beyond the fixed switching ratio the actual joined excess and active derivative vanish.
One admissible positive exponent and one strict scalar margin work before the scale P. -/
theorem original_signed_outer_scalar_transition_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ c : ℝ, 0 < c ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) c)
    {t : ℝ} (ht : 0 < t) :
    ∃ d p₀ F : ℝ, 0 < d ∧ 0 < p₀ ∧ 11 ≤ F ∧ ∀ᶠ P : ℝ in atTop,
      let ρ := 1/Real.sqrt P
      let δ := 1/(Real.sqrt P)^3
      ∀ x, F ≤ f x → 2 ≤ metricScalarAt g x → metricScalarAt g x ≤ 4 →
        let S := metricScalarAt g x
        let μ := signedPrincipalSpectrum g x (potentialUnitNormal g f x)
        t ≤ (μ 1+μ 2)/μ 0 → ∀ (A α ε : ℝ) (J : ℝ → ℝ),
        signedJoinedExcess μ (S/2) P A α ρ δ ε J = 0 ∧
        signedJoinedSlope μ (S/2) P A α ρ δ ε J = 0 ∧
          ∀ p : ℝ, 0 < p → p ≤ p₀ → ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h →
          (∀ s, 0 < h s) → (∀ s ≤ 2, h s = 1) →
          MonotoneOn (fun s => -s*deriv h s/h s) (Icc 2 3) →
          (∀ s ≥ 3, -s*deriv h s/h s = p) → ∀ T ≥ (4:ℝ),
          h S*(1-ρ)*calibrationOperator g f (halfScalarWeight g) x +
            (1-ρ)*(S/2)*(deriv h S*scalarWeightH g f T x +
              deriv (deriv h) S*normGradSqFun g (metricScalarAt g) x) ≤ -(d/4)*h S := by
  obtain ⟨d,p₀,F,hd,hp₀,hF,hcost⟩ := original_signed_outer_scalar_cost_absorbed_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude hvol ht
  refine ⟨d,p₀,F,hd,hp₀,hF,?_⟩
  have hρ : Tendsto (fun P : ℝ => 1/Real.sqrt P) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have hδ : Tendsto (fun P : ℝ => 4*(1/(Real.sqrt P)^3)) atTop (𝓝 0) := by
    simpa only [div_pow,one_pow,zero_pow (by decide : 3 ≠ 0),mul_zero] using
      (tendsto_const_nhds (x := (4:ℝ))).mul (hρ.pow 3)
  filter_upwards [hρ.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    hδ.eventually (gt_mem_nhds ht)] with P hsmall hscale
  intro ρ δ x hfx hS hS' S μ hratio A α ε J
  have hoff : ¬(μ 1+μ 2)/μ 0 < 4*δ := not_lt.mpr (hscale.le.trans hratio)
  refine ⟨by simp [signedJoinedExcess,hoff],by simp [signedJoinedSlope,hoff],?_⟩
  intro p hp hp' h hh hpos hlow hmon htail T hT
  have hspos : 0 < S := by linarith only [hS]
  have hreg : 0 < normGradSqFun g f x := by linarith only [hn.2.2 x,hF,hfx,hS']
  obtain ⟨v,hv,hON,hd',hu,hz⟩ := exists_frame_for_signedPrincipalSpectrum g hdim x _
    (potentialUnitNormal_unit g f x hreg)
  have hm := signed_multiplier_derivative_bounds_of_monotone_slope hh hpos hlow hmon htail S hspos
  exact hcost x hfx hS hS' v μ hv hON hd' hu hz hratio T p ρ (h S) _ _ hT hp.le hp'
    (by dsimp only [ρ]; positivity) hsmall.le (hpos S).le hm.1 hm.2.1
    ((le_max_left _ _).trans hm.2.2.1)

end RicciFlow.VolumeDichotomy
