/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialMixedCancellationOriginalMagnitudes
import RicciFlow.VolumeDichotomy.SignedAxialMixedCancellationPhysicalEstimate
import RicciFlow.VolumeDichotomy.SignedJointDivergenceAtlas

/-! # Original exterior estimate for the genuine axial top derivative -/
noncomputable section
open Bundle Filter Set MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology BigOperators Matrix
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Original-shrinker specialization for the very same fields supplied by
joint divergence data. Constants precede k and the joining scale; no magnitude
bound or oriented global top field is assumed. -/
theorem original_joint_axial_mixed_physical_estimate_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ a : ℝ, 0 < a ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) a) :
    ∃ A δ₀ : ℝ, 0 < A ∧ 0 < δ₀ ∧ ∀ δ ∈ Ioc 0 δ₀, ∃ F : ℝ, 11 ≤ F ∧
      ∀ (K : Set M) (k : ℝ) (D : SignedJointDivergenceData g f K k)
        (x : M), x ∈ K → F ≤ f x → metricScalarAt g x ≤ 5 → 0 ≤ k →
      let μ := signedPrincipalSpectrum g x (potentialUnitNormal g f x)
      (μ 1+μ 2)/μ 0 ≤ 4*δ → |D.b x| ≤ 1 → k*|D.b x| ≤ 1 →
      ∃ ν n : SmoothTangentField (I := 𝓘(ℝ, E)) (M := M),
        BianchiActualPrincipalGerm g f x ν n ∧
        ((fun y => D.rayFlux y) =ᶠ[𝓝 x] fun y => axialYanoFlux g n y) ∧
        ((D.rayRic : M → ℝ) =ᶠ[𝓝 x] fun y => ricciTensor g y (n y) (n y)) ∧
        (∀ᶠ y in 𝓝 x, D.lowerTensor y = bianchiCenteredLowerTensor g ν n D.w D.b y) ∧
        ((fun y => D.test y) =ᶠ[𝓝 x] fun y => bianchiHorizontalTestField g ν n D.w D.ζ y) ∧
        let frame := signedDifferentiationFrame g hdim x
        let X := Real.sqrt (∑ i, g.inner x (metricCov g (fun y => n y) x (frame i x))
          (metricCov g (fun y => n y) x (frame i x)))
        let v := axialMixedDefectGradient g D.w D.b x
        let Y := Real.sqrt (g.inner x v v)
        let G := Real.sqrt (normGradSqFun g D.w x)
        let Z := bianchiHorizontalTestField g ν n D.w D.ζ x
        let S := LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, E) x)
          ((metricCov g (fun y => n y) x).toLinearMap *
            (metricCov g (fun y => n y) x).toLinearMap) - (axialDivergence g n x)^2
        ∀ m : C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
        |D.om x*S + axialMixedRayResidual g ν n D.w D.b D.ζ k x +
          covDiv0SField g (bianchiCenteredLowerTensor g ν n D.w D.b) x ![Z]| ≤
          A*(X^2+(1+k)*X*Y+|D.b x| *X+|D.b x| *Y+(D.b x)^2+(μ 2-μ 1))+
            A*signedBandError (f x) ∧
        |D.om x*g.inner x (gradFun g m x) (axialYanoFlux g n x)| ≤
          A*Real.sqrt (normGradSqFun g m x)*(X+(μ 2-μ 1)*G) := by
  obtain ⟨C,δ₀,hC,hδ,hmag⟩ := original_axial_mixed_magnitudes_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude hvol
  obtain ⟨A,hA,hbound⟩ := axial_mixed_physical_residual_energy_bound (I := 𝓘(ℝ, E))
    (M := M) C hC
  refine ⟨A,δ₀,hA,hδ,?_⟩
  intro δ hd
  obtain ⟨F,hF,hpoint⟩ := hmag δ hd
  refine ⟨F,hF,?_⟩
  intro K k D x hx hf hs hk μ hr hb hkb
  obtain ⟨ν,n,hpr,hflux,hric,hCt,hZt⟩ := D.local_data x hx
  have hw := D.top_eq.filter_mono (nhds_le_nhdsSet hx)
  have hbt := D.trace_eq.filter_mono (nhds_le_nhdsSet hx)
  have hζ := D.coeff_eq.filter_mono (nhds_le_nhdsSet hx)
  obtain ⟨hν,hnn,hνn,he,hwp,hwC,hi,hden,hX,hY,hG,hN,hDb,hNb,hRw,hRb,hQ,hErr⟩ :=
    hpoint x hf hs hr ν n D.w D.b D.ζ hpr hw hbt hζ hb
  have hc : 0 ≤ μ 2-μ 1 := by
    obtain ⟨_,_,_,_,_,ho,_⟩ := (hpr.self_of_nhds).2
    exact sub_nonneg.mpr ho
  have hkw : |k/D.w x| ≤ C*k := by
    calc
      _ = k*|(D.w x)⁻¹| := by rw [div_eq_mul_inv,abs_mul,abs_of_nonneg hk]
      _ ≤ k*C := mul_le_mul_of_nonneg_left hi hk
      _ = C*k := mul_comm _ _
  have hom : |D.om x| ≤ 4*C ^ 2+C := by
    rw [D.om_eq.self_of_nhdsSet hx]
    have hprod : |k*D.b x/D.w x| ≤ C := by
      calc
        _ = (k*|D.b x|)*|(D.w x)⁻¹| := by
          rw [div_eq_mul_inv,abs_mul,abs_mul,abs_of_nonneg hk]
        _ ≤ 1*C := mul_le_mul hkb hi (abs_nonneg _) (by norm_num)
        _ = C := one_mul _
    have hsq : (D.w x)^2 ≤ C ^ 2 := by
      have hh := (sq_le_sq₀ (abs_nonneg (D.w x)) (by linarith : 0 ≤ C)).2 hwC
      simpa only [sq_abs] using hh
    have htri := abs_sub_le (4*(D.w x)^2) 0 (k*D.b x/D.w x)
    simp only [sub_zero,zero_sub,abs_neg] at htri
    rw [abs_of_nonneg (by positivity : 0 ≤ 4*(D.w x)^2)] at htri
    linarith
  refine ⟨ν,n,hpr,hflux,hric,hCt,hZt,?_⟩
  intro frame X v Y G Z S m
  exact hbound g hdim ν n D.w D.b D.om D.ζ m k (signedBandError (f x)) (μ 2-μ 1) x
    hν hnn hνn hk hc he hb hX hY hG hN hDb hNb hRw hRb hQ hErr hkw hden hwC hom

end RicciFlow.VolumeDichotomy
