/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.RadialPoisson
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.LocalH10GradientEnergy

/-! Identifying both Sobolev errors with the actual squared-distance comparison. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal Topology NNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Riemannian Integral.Measure Integral.L2
  Analysis.Parabolic.TensorSpectral
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The zero-trace correction has exactly the original gradient-difference energy on the
smaller ball. Its scalar representative there is the signed pointwise height error. -/
theorem radial_replacement_actual_errors (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (o : M) {R S : ℝ} (hR : 0 < R) (hRS : R < S) :
    let U := riemannianBallOf g o R
    let μ := riemannianVolumeMeasure I M g
    let J := tensorH1ScalarLpNoncompact g
    let f := fun x => (riemannianEDistOf g o x).toReal ^ 2 - S ^ 2
    ∀ (z w : TensorH1Compl g 0 0) (b : M → ℝ), w ∈ scalarH10 g U →
      (J z : M → ℝ) =ᵐ[μ] quadraticBallCutoff g o S →
      (J (w - z) : M → ℝ) =ᵐ[μ] b → ContMDiffOn I 𝓘(ℝ, ℝ) ∞ b U →
      (J w : M → ℝ) =ᵐ[μ.restrict U] (fun x => b x - f x) ∧
        IntegrableOn (fun x => g.inner x (gradFun g b x - gradFun g f x)
          (gradFun g b x - gradFun g f x)) U μ ∧
        (∫ x in U, g.inner x (gradFun g b x - gradFun g f x)
          (gradFun g b x - gradFun g f x) ∂μ) = ‖tensorCovGradL2Compl g 0 0 w‖ ^ 2 := by
  intro U μ J f z w b hw hz hb hs
  let χ := quadraticBallCutoff g o S
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  obtain ⟨_, _, hc, L, hLip⟩ := quadraticBallCutoff_properties g hg o (hR.trans hRS)
  have hid (x : M) (hx : x ∈ U) : -χ x = f x := by
    have hd := (ENNReal.toReal_lt_of_lt_ofReal hx).trans hRS
    simp only [χ, f, quadraticBallCutoff, cappedSquaredDistance, min_eq_right hd.le, neg_sub]
  constructor
  · rw [map_sub] at hb
    filter_upwards [ae_restrict_mem (μ := μ) hU.measurableSet, ae_restrict_of_ae hz,
      ae_restrict_of_ae hb, ae_restrict_of_ae (Lp.coeFn_sub (J w) (J z))] with x hx h₁ h₂ h₃
    have hx' : J w x - J z x = b x := h₃.symm.trans h₂
    change J z x = χ x at h₁
    linarith only [hx', h₁, hid x hx]
  · have hneg : (J (-z) : M → ℝ) =ᵐ[μ] (fun x => -χ x) := by
      rw [map_neg]
      filter_upwards [Lp.coeFn_neg (J z), hz] with x hx h
      exact hx.trans (congrArg Neg.neg h)
    have hnLip (x y : M) : edist (-χ x) (-χ y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y := by
      simpa only [edist_neg_neg] using hLip x y
    have H := tensorH1_scalarH10_actual_gradient_difference_energy g hU hnLip hc.neg
      (fun x hx => Filter.mem_of_superset (hU.mem_nhds hx) (fun y hy => hid y hy))
      (hs.of_le (by simp)) (-z) (w - z)
      hneg hb (by simpa only [sub_neg_eq_add, sub_add_cancel] using hw)
    simpa only [sub_neg_eq_add, sub_add_cancel] using H

end DifferentialGeometry
