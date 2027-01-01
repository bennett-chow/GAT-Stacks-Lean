/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedRegularizedCorrectionSmooth
import RicciFlow.VolumeDichotomy.SignedUniversalRamp
import RicciFlow.VolumeDichotomy.SignedBufferedPrimitive

import RicciFlow.VolumeDichotomy.SignedBufferedPrimitiveFamily
import RicciFlow.VolumeDichotomy.SignedEigenTraceWeight

/-! # Uniform smooth buffered primitives for all positive regularizers -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- On every compact exterior test the original joined operator has a single
smooth representative, also where the slope vanishes or the lower eigenvalues meet.
The Gaussian testing density is integrable for each temperature. -/
theorem original_signed_joined_operator_compact_test_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ c : ℝ, 0 < c ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) c)
    {K : ℝ} (hK : 0 ≤ K) (α : ℝ)
    : ∀ᶠ P : ℝ in atTop,
      let ρ := 1/Real.sqrt P
      let δ := 1/(Real.sqrt P)^3
      ∃ F₀ : ℝ, 11 ≤ F₀ ∧ ∀ F ≥ F₀, ∀ J : ℝ → ℝ, SignedJoiningProfile ρ J →
        ∀ A ∈ Icc 0 (K*P), ∀ ε ∈ Ioc 0 δ,
          let a := halfScalarWeight g
          let U := fun y => (1-ρ)*a y+signedJoinedExcess
            (signedPrincipalSpectrum g y (potentialUnitNormal g f y)) (a y) P A α ρ δ ε J
          let QU := fun y => (1-metricScalarAt g y)*U y-signedScalarDriftAt g f U y
          let K₀ := {y : M | F ≤ f y ∧ metricScalarAt g y ≤ 4}
          ∃ V : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, ((V : M → ℝ) =ᶠ[𝓝ˢ K₀] U) ∧
            (∀ x ∈ K₀, calibrationOperator g f V x = QU x) ∧
            ∀ m : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, HasCompactSupport (m : M → ℝ) →
              tsupport (m : M → ℝ) ⊆ K₀ → ∀ T : ℝ,
              Integrable (fun x => m x*QU x*gaussianWeight (f : M → ℝ) T x)
                (riemannianVolumeMeasure 𝓘(ℝ, E) M g) := by
  filter_upwards [original_signed_buffered_primitive_for_every_ramp hn hdim hzero κ hcompare
    hreg hexclude hvol hK α] with P h
  intro ρ δ
  obtain ⟨F₁,hF₁,hbuf⟩ := h
  refine ⟨F₁+2,by linarith,?_⟩
  intro F hF J hJ A hA ε hε a U QU K₀
  let raw := signedBufferedPrimitive g f J P A α ρ δ (F-2) ε
  have hsmooth := (hbuf (F-2) (by linarith only [hF]) J hJ A hA.1 hA.2 ε hε).1
  let W : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨raw,hsmooth⟩
  let V := (1-ρ) • a+W
  have hg : (V : M → ℝ) =ᶠ[𝓝ˢ K₀] U := by
    rw [Filter.EventuallyEq,eventually_nhdsSet_iff_forall]
    intro x hx
    have hf : F-1 < f x := by linarith only [hx.1]
    have hS : metricScalarAt g x < (17:ℝ)/4 := hx.2.trans_lt (by norm_num)
    filter_upwards [f.contMDiff.continuous.continuousAt.eventually (lt_mem_nhds hf),
      (metricScalar_smooth g).continuous.continuousAt.eventually (gt_mem_nhds hS)] with y hy hyS
    have hc := Real.smoothTransition.one_of_one_le (show 1 ≤ f y-(F-2) by linarith only [hy])
    have hb := Real.smoothTransition.one_of_one_le
      (show 1 ≤ 2*((19:ℝ)/4-metricScalarAt g y) by linarith only [hyS])
    change (1-ρ)*a y+raw y = _
    simp only [raw,signedBufferedPrimitive,hc,hb,one_mul,U,halfScalarWeight_apply,a]
  have ho (x : M) (hx : x ∈ K₀) : calibrationOperator g f V x = QU x := by
    have he := hg.filter_mono (nhds_le_nhdsSet hx)
    exact calibrationOperator_eq_of_smooth_germ g f V
      (V.contMDiff.contMDiffAt.congr_of_eventuallyEq he.symm) he
  refine ⟨V,hg,ho,?_⟩
  intro m hm hmK T
  have hc : Continuous (calibrationOperator g f V) :=
    (((contMDiff_const.sub (metricScalar_smooth g)).mul V.contMDiff).sub
      (weightedLaplacian_contMDiff g f V)).continuous
  have hi := Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
    ((m.contMDiff.continuous.mul hc).mul (gaussianSmoothWeight f T).contMDiff.continuous)
    (show HasCompactSupport (fun x => m x*calibrationOperator g f V x*
      gaussianWeight (f : M → ℝ) T x) from hm.mul_right.mul_right)
  apply hi.congr
  filter_upwards [] with x
  change m x*calibrationOperator g f V x*gaussianWeight (f : M → ℝ) T x = _
  by_cases hx : x ∈ tsupport (m : M → ℝ)
  · rw [ho x (hmK hx)]
  · simp only [image_eq_zero_of_notMem_tsupport hx,zero_mul]

end RicciFlow.VolumeDichotomy
