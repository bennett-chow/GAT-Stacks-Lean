/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RegularChartHeatPhase
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The kernel characteristic function of an earlier height

The cosine and sine integrals at an earlier slice are the values of the bounded
heat flows from that slice, also when the time domain of interest omits its
left endpoint. Their complex combination recovers a parallel lift on each
regular chart from the Gaussian modulus and the characteristic function at
the selected time.
-/
noncomputable section
open Set Filter MeasureTheory Manifold Bamler
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open scoped Topology Manifold ContDiff
namespace Bamler.MetricFlow
universe u
variable {I J : Set ℝ} {F : MetricFlow.{u} I}

/-- The frequency-one characteristic function of a fixed earlier real height in
the backward kernel from an actual slice point. -/
def kernelHeightPhase (F : MetricFlow.{u} I) (a : I) (b : F.Slice a → ℝ)
    (t : I) (hat : a ≤ t) (x : F.Slice t) : ℂ :=
  ∫ y, Complex.exp ((b y : ℂ)*Complex.I) ∂F.kernel a t hat x

private theorem kernelHeightPhase_parts (F : MetricFlow.{u} I) (a : I) (b : F.Slice a → ℝ)
    (hb : Measurable b) (t : I) (hat : a ≤ t) (x : F.Slice t) :
    (F.kernelHeightPhase a b t hat x).re = ∫ y, Real.cos (b y) ∂F.kernel a t hat x ∧
    (F.kernelHeightPhase a b t hat x).im = ∫ y, Real.sin (b y) ∂F.kernel a t hat x := by
  let μ := F.kernel a t hat x
  let w := fun y => Complex.exp ((b y : ℂ)*Complex.I)
  have hm : Measurable w := Complex.continuous_exp.measurable.comp
    ((Complex.continuous_ofReal.measurable.comp hb).mul_const Complex.I)
  have hI : Integrable w μ := Integrable.of_bound hm.aestronglyMeasurable 1
    (.of_forall fun y => (Complex.norm_exp_ofReal_mul_I _).le)
  constructor
  · change (∫ y, w y ∂μ).re = _
    rw [← show (∫ y, (w y).re ∂μ) = (∫ y, w y ∂μ).re from integral_re hI]
    simp only [w,Complex.exp_ofReal_mul_I_re,μ]
  · change (∫ y, w y ∂μ).im = _
    rw [← show (∫ y, (w y).im ∂μ) = (∫ y, w y ∂μ).im from integral_im hI]
    simp only [w,Complex.exp_ofReal_mul_I_im,μ]

/-- The actual kernel phase of bounded circle-valued initial data at an earlier
time suffices. The real initial height itself can be unbounded. -/
theorem RegularChart.parallel_lift_of_kernel_height_phase (φ : F.RegularChart)
    (hJ : J ⊆ I) (a : I) (ha : ∀ r (hr : r ∈ J), a ≤ (⟨r, hJ hr⟩ : I))
    (b : F.Slice a → ℝ) (hb : Measurable b) (K : ℝ)
    (hmod : ∀ᵐ r : ℝ, ∀ (hr : r ∈ J) (hrφ : r ∈ φ.times) (y : φ.Carrier),
      ‖F.kernelHeightPhase a b ⟨r, hJ hr⟩ (ha r hr) (φ.slice ⟨r, hrφ⟩ y)‖ ^ 2 =
        Real.exp (-2 * K * (r - (a : ℝ))))
    {t : ℝ} (ht : t ∈ interior J) (htφ : t ∈ interior φ.times)
    (f : φ.Carrier → ℝ) (hf : Continuous f)
    (hphase : ∀ y, Complex.exp ((f y : ℂ) * Complex.I) =
      (Real.exp (K * (t - (a : ℝ))) : ℂ) *
        F.kernelHeightPhase a b ⟨t, hJ (interior_subset ht)⟩ (ha t (interior_subset ht))
          (φ.slice ⟨t, interior_subset htφ⟩ y)) :
    ContMDiff (𝓡 φ.dim) 𝓘(ℝ) ∞ f ∧ ∀ y, normGradSqFun (φ.metric t) f y = K ∧
      ∀ v w : TangentSpace (𝓡 φ.dim) y, hessFun (φ.metric t) f y v w = 0 := by
  let C := F.heatFlowFrom a hJ ha (fun y => Real.cos (b y)) (Real.continuous_cos.measurable.comp hb)
    1 (fun y => Real.abs_cos_le_one _)
  let S := F.heatFlowFrom a hJ ha (fun y => Real.sin (b y)) (Real.continuous_sin.measurable.comp hb)
    1 (fun y => Real.abs_sin_le_one _)
  have hc (r : J) (x) : |C.value r x| ≤ 1 := F.abs_heatFlowFrom_value_le a hJ ha
    (fun y => Real.cos (b y)) _ 1 (fun y => Real.abs_cos_le_one _) r x
  have hs (r : J) (x) : |S.value r x| ≤ 1 := F.abs_heatFlowFrom_value_le a hJ ha
    (fun y => Real.sin (b y)) _ 1 (fun y => Real.abs_sin_le_one _) r x
  have hp (r : J) (x) : let z := F.kernelHeightPhase a b ⟨r,hJ r.property⟩ (ha r r.property) x
      z.re = C.value r x ∧ z.im = S.value r x := F.kernelHeightPhase_parts a b hb _ _ x
  refine φ.parallel_lift_of_bounded_heat_flows hJ C S ⟨1,hc⟩ ⟨1,hs⟩ K a ?_ ht htφ f hf ?_ ?_
  · filter_upwards [hmod] with r hr h₁ h₂ y
    have h := hr h₁ h₂ y
    have hz := hp ⟨r,h₁⟩ (φ.slice ⟨r,h₂⟩ y)
    rw [Complex.sq_norm,Complex.normSq_apply,hz.1,hz.2] at h
    simpa only [sq] using h
  · intro y
    have hz := hp ⟨t,interior_subset ht⟩ (φ.slice ⟨t,interior_subset htφ⟩ y)
    simpa only [Complex.exp_ofReal_mul_I_re,Complex.re_ofReal_mul,hz.1] using
      congrArg Complex.re (hphase y)
  · intro y
    have hz := hp ⟨t,interior_subset ht⟩ (φ.slice ⟨t,interior_subset htφ⟩ y)
    simpa only [Complex.exp_ofReal_mul_I_im,Complex.im_ofReal_mul,hz.2] using
      congrArg Complex.im (hphase y)

end Bamler.MetricFlow
