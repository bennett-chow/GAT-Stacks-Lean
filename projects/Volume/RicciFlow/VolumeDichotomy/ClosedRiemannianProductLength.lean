/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRiemannianProductLengthCurve
import DifferentialGeometry.Geometry.Metric.Product.Completeness
import DifferentialGeometry.Geometry.Metric.Euclidean
import DifferentialGeometry.Tensor.Alternating.Bundle.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import DifferentialGeometry.Geometry.Measure.Area.ManifoldEuclidean

/-! # Physical path lengths in the orthogonal real product -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open DifferentialGeometry
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

attribute [local instance] DifferentialGeometry.seminormedAddCommGroupTangentSpace
  DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

/-- The two components of an actual C¹ product curve give its Euclidean speed. -/
theorem metricCurveSpeed_prod_real
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M × ℝ)
    (hγ : ContMDiff 𝓘(ℝ) (I.prod 𝓘(ℝ)) 1 γ) (t : ℝ) :
    metricCurveSpeed (g.prod (euclideanMetric (E := ℝ))) γ t =
      Real.sqrt ((metricCurveSpeed g (fun s => (γ s).1) t) ^ 2 +
        (deriv (fun s => (γ s).2) t) ^ 2) := by
  let A := mfderiv 𝓘(ℝ) I (fun s => (γ s).1) t 1
  let B := deriv (fun s => (γ s).2) t
  let U := mfderiv 𝓘(ℝ) (I.prod 𝓘(ℝ)) γ t 1
  have hm : MDifferentiableAt 𝓘(ℝ) (I.prod 𝓘(ℝ)) γ t :=
    (hγ t).mdifferentiableAt (by norm_num)
  have hm1 : MDifferentiableAt 𝓘(ℝ) I (fun s => (γ s).1) t :=
    mdifferentiableAt_fst.comp t hm
  have hm2 : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (fun s => (γ s).2) t :=
    mdifferentiableAt_snd.comp t hm
  have hr : mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun s => (γ s).2) t 1 = B := by
    rw [mfderiv_eq_fderiv]
    exact fderiv_apply_one_eq_deriv
  have hp : U = (A, mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun s => (γ s).2) t 1) :=
    congrArg (fun L : ℝ →L[ℝ] TangentSpace (I.prod 𝓘(ℝ)) (γ t) => L 1)
      (mfderiv_prodMk (f := fun s => (γ s).1) (g := fun s => (γ s).2) hm1 hm2)
  have hU : U = (A,B) := hp.trans (congrArg (fun r : ℝ => (A,r)) hr)
  have he : (euclideanMetric (E := ℝ)).inner (γ t).2 B B = B ^ 2 := by
    have hc : inner ℝ B B = B ^ 2 := by change B * B = B ^ 2; ring
    exact (euclideanMetric_inner (γ t).2 B B).trans hc
  have hq : (g.prod (euclideanMetric (E := ℝ))).inner (γ t) U U =
      g.inner (γ t).1 A A + B ^ 2 := by
    have hdiag := congrArg
      (fun V : TangentSpace (I.prod 𝓘(ℝ)) (γ t) =>
        (g.prod (euclideanMetric (E := ℝ))).inner (γ t) V V) hU
    exact hdiag.trans ((SmoothRiemannianMetric.prod_inner g
      (euclideanMetric (E := ℝ)) (γ t) (A,B) (A,B)).trans
      (congrArg (fun r : ℝ => g.inner (γ t).1 A A + r) he))
  have hs : (metricCurveSpeed g (fun s => (γ s).1) t) ^ 2 =
      g.inner (γ t).1 A A := Real.sq_sqrt (metric_inner_self_nonneg g _ A)
  exact (congrArg Real.sqrt hq).trans
    (congrArg Real.sqrt (congrArg (fun r : ℝ => r + B ^ 2) hs.symm))

/-- Every actual product curve pays the full Pythagorean displacement. The
finite transverse distance is used as an actual lower bound for projected
curve length, and the signed vertical derivative integrates to displacement. -/
theorem product_curve_integral_ge_hypotenuse
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M × ℝ)
    (hγ : ContMDiff 𝓘(ℝ) (I.prod 𝓘(ℝ)) 1 γ) :
    Real.sqrt ((riemannianEDistOf g (γ 0).1 (γ 1).1).toReal ^ 2 +
      ((γ 1).2 - (γ 0).2) ^ 2) ≤
        ∫ t in (0 : ℝ)..1, metricCurveSpeed (g.prod (euclideanMetric (E := ℝ))) γ t := by
  let η : ℝ → M := fun t => (γ t).1
  let ζ : ℝ → ℝ := fun t => (γ t).2
  have hη : ContMDiff 𝓘(ℝ) I 1 η := contMDiff_fst.comp hγ
  have hζ : ContDiff ℝ 1 ζ := (contMDiff_snd.comp hγ).contDiff
  have hs := continuous_metricCurveSpeed g η hη
  have hv := hζ.continuous_deriv (by norm_num)
  have hlen := riemannianEDistOf_le_metricCurveSpeed_integral g η hη
  have hnon : 0 ≤ ∫ t in (0 : ℝ)..1, metricCurveSpeed g η t :=
    intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => Real.sqrt_nonneg _)
  have hbase : (riemannianEDistOf g (η 0) (η 1)).toReal ≤
      ∫ t in (0 : ℝ)..1, metricCurveSpeed g η t := by
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlen
    rwa [ENNReal.toReal_ofReal hnon] at ht
  have hvertical : (∫ t in (0 : ℝ)..1, deriv ζ t) = ζ 1 - ζ 0 :=
    intervalIntegral.integral_deriv_of_contDiffOn_Icc hζ.contDiffOn (by norm_num)
  have hi := integral_product_speed_ge_hypotenuse
    (metricCurveSpeed g η) (deriv ζ) hs hv _ _ ENNReal.toReal_nonneg hbase hvertical
  have he (t : ℝ) := metricCurveSpeed_prod_real g γ hγ t
  simp_rw [he]
  exact hi

/-- A horizontal C¹ curve of positive physical length has a genuine C¹ lift
whose length is exactly the hypotenuse. Horizontal speed may vanish. -/
theorem product_edist_le_hypotenuse_of_positive_curve_length
    (g : SmoothRiemannianMetric I M) (η : ℝ → M) (hη : ContMDiff 𝓘(ℝ) I 1 η)
    (a c : ℝ) (hL : 0 < ∫ t in (0 : ℝ)..1, metricCurveSpeed g η t) :
    riemannianEDistOf (g.prod (euclideanMetric (E := ℝ))) (η 0,a) (η 1,c) ≤
      ENNReal.ofReal (Real.sqrt ((∫ t in (0 : ℝ)..1, metricCurveSpeed g η t) ^ 2 +
        (c - a) ^ 2)) := by
  let u := metricCurveSpeed g η
  let L := ∫ t in (0 : ℝ)..1, u t
  let δ := c - a
  have hu : Continuous u := continuous_metricCurveSpeed g η hη
  have hLn : L ≠ 0 := ne_of_gt hL
  let β : ℝ → ℝ := fun t => a + (δ / L) * (∫ s in (0 : ℝ)..t, u s)
  have hβ : ContDiff ℝ 1 β := contDiff_const.add
    (contDiff_const.mul (continuous_speed_primitive_contDiff_one u hu))
  have hβd (t : ℝ) : deriv β t = (δ / L) * u t := by
    have hb : HasDerivAt β ((δ / L) * u t) t := by
      have hprimitive : HasDerivAt (fun y => ∫ s in (0 : ℝ)..y, u s) (u t) t :=
        (hu.integral_hasStrictDerivAt 0 t).hasDerivAt
      have hp : HasDerivAt (fun y => (δ / L)*(∫ s in (0 : ℝ)..y, u s))
          ((δ / L)*u t) t := hprimitive.const_mul (δ / L)
      have hs : HasDerivAt β (0 + (δ / L)*u t) t := (hasDerivAt_const t a).add hp
      exact (zero_add ((δ / L)*u t)) ▸ hs
    exact hb.deriv
  have hβ0 : β 0 = a := by simp only [β, intervalIntegral.integral_same, mul_zero, add_zero]
  have hβ1 : β 1 = c := by
    change a + (δ / L) * L = c
    rw [div_mul_cancel₀ δ hLn]
    dsimp only [δ]
    ring
  let Γ : ℝ → M × ℝ := fun t => (η t,β t)
  have hΓ : ContMDiff 𝓘(ℝ) (I.prod 𝓘(ℝ)) 1 Γ := hη.prodMk hβ.contMDiff
  have hs (t : ℝ) : metricCurveSpeed (g.prod (euclideanMetric (E := ℝ))) Γ t =
      Real.sqrt ((u t) ^ 2 + ((δ / L) * u t) ^ 2) := by
    have he := metricCurveSpeed_prod_real g Γ hΓ t
    change metricCurveSpeed (g.prod (euclideanMetric (E := ℝ))) Γ t =
      Real.sqrt ((u t) ^ 2 + (deriv β t) ^ 2) at he
    exact he.trans (congrArg (fun v : ℝ => Real.sqrt ((u t) ^ 2 + v ^ 2)) (hβd t))
  have hl : (∫ t in (0 : ℝ)..1, metricCurveSpeed (g.prod (euclideanMetric (E := ℝ))) Γ t) =
      Real.sqrt (L ^ 2 + δ ^ 2) := by
    calc
      _ = ∫ t in (0 : ℝ)..1, Real.sqrt ((u t) ^ 2 + ((δ / L) * u t) ^ 2) :=
        intervalIntegral.integral_congr (fun t _ => hs t)
      _ = _ := integral_proportional_product_speed u (fun _ => Real.sqrt_nonneg _) δ hL
  have hb := riemannianEDistOf_le_metricCurveSpeed_integral
    (g.prod (euclideanMetric (E := ℝ))) Γ hΓ
  rw [hl] at hb
  simpa only [Γ, hβ0, hβ1] using hb

private theorem product_real_euclidean_distance (a c : ℝ) :
    riemannianEDistOf (euclideanMetric (E := ℝ)) a c = ENNReal.ofReal |a - c| := by
  have hm : euclideanMetric (E := ℝ) = Geometry.standardEuclideanMetric ℝ := rfl
  rw [hm, Geometry.riemannianEDistOf_standardEuclideanMetric, edist_dist, Real.dist_eq]

/-- Every horizontal C¹ competitor gives the sharp upper bound, including
zero-length competitors. No positive-radius or metric-completeness premise
is imposed on the transverse manifold. -/
theorem product_edist_le_hypotenuse_of_curve
    (g : SmoothRiemannianMetric I M) (η : ℝ → M) (hη : ContMDiff 𝓘(ℝ) I 1 η)
    (a c : ℝ) :
    riemannianEDistOf (g.prod (euclideanMetric (E := ℝ))) (η 0,a) (η 1,c) ≤
      ENNReal.ofReal (Real.sqrt ((∫ t in (0 : ℝ)..1, metricCurveSpeed g η t) ^ 2 +
        (c - a) ^ 2)) := by
  by_cases hL : 0 < ∫ t in (0 : ℝ)..1, metricCurveSpeed g η t
  · exact product_edist_le_hypotenuse_of_positive_curve_length g η hη a c hL
  have hn : 0 ≤ ∫ t in (0 : ℝ)..1, metricCurveSpeed g η t :=
    intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => Real.sqrt_nonneg _)
  have hz : (∫ t in (0 : ℝ)..1, metricCurveSpeed g η t) = 0 :=
    le_antisymm (le_of_not_gt hL) hn
  have hbase : riemannianEDistOf g (η 0) (η 1) = 0 :=
    le_antisymm (by simpa only [hz, ENNReal.ofReal_zero] using
      riemannianEDistOf_le_metricCurveSpeed_integral g η hη) (by exact bot_le)
  have ht := riemannianEDistOf_triangle (g.prod (euclideanMetric (E := ℝ)))
    (η 0,a) (η 1,a) (η 1,c)
  rw [riemannianEDistOf_prod_left, riemannianEDistOf_prod_right,
    product_real_euclidean_distance, hbase, zero_add] at ht
  rw [hz, zero_pow (by decide : 2 ≠ 0), zero_add, Real.sqrt_sq_eq_abs]
  simpa only [abs_sub_comm] using ht

end RicciFlow.VolumeDichotomy
