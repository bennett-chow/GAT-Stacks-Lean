module

public import DGExt.Geometry.Flow.RicciFlow.Soliton.Bryant.Defs
public import DGExt.Geometry.Flow.RicciFlow.Soliton.Bryant.ODE
public import DGExt.Geometry.Flow.RicciFlow.Soliton.Steady
public import DifferentialGeometry.Analysis.Calculus.ParametricIntegral
public import DifferentialGeometry.Analysis.Calculus.SmoothExtension.BoundaryDerivLimit
public import DifferentialGeometry.Analysis.Integration.RadialIntegralSmoothness
public import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian
public import DifferentialGeometry.Geometry.Connection.CovariantDerivativeRegularity
public import DifferentialGeometry.Geometry.Curvature.Bochner.OrthonormalFrameTrace
public import DifferentialGeometry.Geometry.Curvature.ContinuousEvaluation
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Basic
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Naturality
public import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.Basic
public import DifferentialGeometry.Geometry.Curvature.RadialPositive
public import DifferentialGeometry.Geometry.Curvature.ScalarPullback
public import DifferentialGeometry.Geometry.Curvature.ScalarSectional
public import DifferentialGeometry.Geometry.Metric.BundleInnerContinuity
public import DifferentialGeometry.Geometry.Metric.CompleteMetricExists
public import DifferentialGeometry.Geometry.Metric.CurveLength.Reparameterization
public import DifferentialGeometry.Geometry.Metric.Euclidean.Construction
public import DifferentialGeometry.Geometry.Metric.Euclidean.Curvature
public import DifferentialGeometry.Geometry.Metric.RadialConnection
public import DifferentialGeometry.Geometry.Metric.RadialCurvature
public import DifferentialGeometry.Geometry.Metric.RadialFrame
public import DifferentialGeometry.Geometry.Operator.Gradient.Basic
public import DifferentialGeometry.Geometry.Operator.HessianComposition
public import DifferentialGeometry.Geometry.Operator.Pullback

/-!
# Construction, uniqueness, positive curvature, and unique tip of the 3D Bryant soliton

This file constructs the three-dimensional Bryant steady gradient Ricci soliton on
`BryantSpace = EuclideanSpace Real (Fin 3)` from the ODE trajectory proved in
`DGExt.Geometry.Flow.RicciFlow.Soliton.Bryant.ODE`, and establishes:

* `bryantSoliton_exists : BryantSolitonExistsStatement` (existence of a concrete
  `bryantMetric` and `bryantPotential` satisfying `IsBryantSoliton`);
* `bryantSoliton_unique : BryantSolitonUniqueStatement` (uniqueness up to positive scaling);
* `bryantSoliton_posCurv : BryantSolitonPositiveCurvatureStatement` (positive sectional curvature);
* `bryantSoliton_tip : BryantSolitonTipStatement` (the origin is the unique critical
  point and global maximum of the scalar curvature).

References:
* Manuscript `paper/generic-type-i.tex`, lines 77, 107–108, 404, 865–869.
* Chow–Lu–Ni, *Hamilton's Ricci Flow*, Chapter 4, Section "Bryant soliton"
  (`chapter4.tex:1037–1158`).
* Chow–Knopf–Lu, *The Ricci Flow: Techniques and Applications, Part I*, Chapter 1,
  Section "Constructing the Bryant steady soliton".
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology InnerProductSpace

namespace DifferentialGeometry.RicciFlow.Soliton

open DifferentialGeometry
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral
open DifferentialGeometry.Analysis.Calculus.SmoothExtension

/-! ## Section 1: Smooth radial functions and radial metrics on `R^3` -/

section EvenRadial

private lemma contDiff_real_of_contDiffOn_univ {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f univ) : ContDiff ℝ ∞ f :=
  contDiffOn_univ.mp hf

/-- If `g : ℝ → ℝ` is smooth and even, then `g' 0 = 0`. -/
lemma deriv_zero_eq_zero_of_even {g : ℝ → ℝ} (hg : DifferentiableAt ℝ g 0)
    (heven : ∀ r : ℝ, g (-r) = g r) : deriv g 0 = 0 := by
  have hg' : HasDerivAt g (deriv g (-0)) (-0) := by
    rw [neg_zero]
    exact hg.hasDerivAt
  have h1 : HasDerivAt (fun r => g (-r)) (deriv g (-0) * (-1)) 0 := by
    have hcomp := hg'.scomp 0 (hasDerivAt_neg' (0 : ℝ))
    simpa [Function.comp_def, mul_comm] using hcomp
  have hfun : (fun r => g (-r)) = g := funext heven
  rw [hfun, neg_zero] at h1
  have heq : deriv g 0 = deriv g 0 * (-1) := (hg.hasDerivAt.unique h1)
  linarith

/-- If `g : ℝ → ℝ` is smooth and even, then `deriv g` is odd. -/
lemma deriv_neg_of_even {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (heven : ∀ r : ℝ, g (-r) = g r) (r : ℝ) : deriv g (-r) = -deriv g r := by
  have h1 : HasDerivAt (fun s => g (-s)) (deriv g (-r) * (-1)) r := by
    have hcomp := (hg (-r)).hasDerivAt.scomp r (hasDerivAt_neg' r)
    simpa [Function.comp_def, mul_comm] using hcomp
  have hfun : (fun s => g (-s)) = g := funext heven
  rw [hfun] at h1
  have heq : deriv g r = deriv g (-r) * (-1) := (hg r).hasDerivAt.unique h1
  linarith

/-- If `g : ℝ → ℝ` is smooth and odd, then `deriv g` is even. -/
lemma deriv_neg_of_odd {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hodd : ∀ r : ℝ, g (-r) = -g r) (r : ℝ) : deriv g (-r) = deriv g r := by
  have h1 : HasDerivAt (fun s => g (-s)) (deriv g (-r) * (-1)) r := by
    have hcomp := (hg (-r)).hasDerivAt.scomp r (hasDerivAt_neg' r)
    simpa [Function.comp_def, mul_comm] using hcomp
  have hfun : (fun s => g (-s)) = fun s => -g s := funext hodd
  rw [hfun] at h1
  have h2 : HasDerivAt (fun s => -g s) (-deriv g r) r := (hg r).hasDerivAt.neg
  have heq : -deriv g r = deriv g (-r) * (-1) := h2.unique h1
  linarith

/-- Half-derivative with respect to `r^2` for an even function:
`evenHalfDeriv g r = (1 / 2) * ∫ u in 0..1, g''(u * r)`. -/
def evenHalfDeriv (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * radialIntegral 0 (deriv (deriv g)) r

lemma evenHalfDeriv_contDiff {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (evenHalfDeriv g) := by
  have hg'' : ContDiff ℝ ∞ (deriv (deriv g)) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hg).2).2
  have hrad := contDiffOn_radialIntegral (E := ℝ) (F := ℝ) (⊤ : ℕ∞) 0
    isOpen_univ (convex_univ.starConvex (mem_univ 0)) hg''.contDiffOn
  exact contDiff_const.mul (contDiff_real_of_contDiffOn_univ hrad)

lemma evenHalfDeriv_even {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (heven : ∀ r : ℝ, g (-r) = g r) (r : ℝ) :
    evenHalfDeriv g (-r) = evenHalfDeriv g r := by
  have hd1 : Differentiable ℝ g := hg.differentiable (by simp)
  have hd2 : Differentiable ℝ (deriv g) :=
    (contDiff_infty_iff_deriv.mp hg).2.differentiable (by simp)
  simp only [evenHalfDeriv, radialIntegral, pow_zero, smul_eq_mul]
  congr 1
  refine intervalIntegral.integral_congr fun u _ => ?_
  have hodd : ∀ t : ℝ, deriv g (-t) = -deriv g t := deriv_neg_of_even hd1 heven
  have heven2 : ∀ t : ℝ, deriv (deriv g) (-t) = deriv (deriv g) t :=
    deriv_neg_of_odd hd2 hodd
  simpa [mul_neg] using heven2 (u * r)

lemma deriv_eq_two_mul_evenHalfDeriv {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (heven : ∀ r : ℝ, g (-r) = g r) (r : ℝ) :
    deriv g r = 2 * r * evenHalfDeriv g r := by
  have hd1 : Differentiable ℝ g := hg.differentiable (by simp)
  have hg' : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
  have hg'' : Continuous (deriv (deriv g)) :=
    (contDiff_infty_iff_deriv.mp hg').2.continuous
  have h0 : deriv g 0 = 0 := deriv_zero_eq_zero_of_even (hd1 0) heven
  have hftc : ∫ t in (0 : ℝ)..r, deriv (deriv g) t = deriv g r - deriv g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => ((hg'.differentiable (by simp)) t).hasDerivAt)
      (hg''.intervalIntegrable 0 r)
  rw [h0, sub_zero] at hftc
  have hsub := intervalIntegral.smul_integral_comp_mul_right (deriv (deriv g)) r
    (a := (0 : ℝ)) (b := 1)
  simp only [zero_mul, one_mul, smul_eq_mul] at hsub
  simp only [evenHalfDeriv, radialIntegral, pow_zero, smul_eq_mul]
  rw [← hftc, ← hsub]
  ring

lemma hasDerivAt_comp_sqrt_of_even {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (heven : ∀ r : ℝ, g (-r) = g r) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t => g (Real.sqrt t)) (evenHalfDeriv g (Real.sqrt s)) s := by
  have hd : HasDerivAt g (deriv g (Real.sqrt s)) (Real.sqrt s) :=
    (hg.differentiable (by simp) _).hasDerivAt
  have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt s)) s := by
    simpa [one_div] using Real.hasDerivAt_sqrt hs.ne'
  have hcomp := hd.comp s hsq
  rw [deriv_eq_two_mul_evenHalfDeriv hg heven (Real.sqrt s)] at hcomp
  have hsqpos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  refine hcomp.congr_deriv ?_
  rw [mul_one_div, mul_div_cancel_left₀ _ (by positivity)]

lemma hasDerivWithinAt_Ici_comp_sqrt_of_even {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (heven : ∀ r : ℝ, g (-r) = g r) :
    HasDerivWithinAt (fun s => g (Real.sqrt s)) (evenHalfDeriv g 0) (Ici 0) 0 := by
  refine hasDerivWithinAt_Ici_of_tendsto_nhdsWithin_Ioi
    (f' := fun s => evenHalfDeriv g (Real.sqrt s)) (a := 0) (b := 1) zero_lt_one ?_ ?_ ?_
  · exact (hg.continuous.comp Real.continuous_sqrt).continuousOn
  · intro s hs
    exact hasDerivAt_comp_sqrt_of_even hg heven hs.1
  · have hcont : Continuous (fun r => evenHalfDeriv g r) := (evenHalfDeriv_contDiff hg).continuous
    have hsq : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) :=
      (Real.continuous_sqrt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans (by simp)
    exact (hcont.tendsto 0).comp hsq

/-- Smoothness lifting of `s ↦ g (√s)` to a `C^k` function on all of `ℝ` by matching the
Taylor polynomial in `s = r^2` on `s < 0`. -/
def evenSqrtLift (k : ℕ) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  if 0 ≤ s then g (Real.sqrt s) else
    ∑ j ∈ Finset.range (k + 1), (evenHalfDeriv^[j] g 0 / (Nat.factorial j : ℝ)) * s ^ j

lemma evenSqrtLift_of_nonneg (k : ℕ) (g : ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    evenSqrtLift k g s = g (Real.sqrt s) := ite_eq_left hs

lemma evenSqrtLift_continuous (k : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    Continuous (evenSqrtLift k g) := by
  rw [continuous_iff_continuousAt]
  intro s
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have heq : evenSqrtLift k g =ᶠ[𝓝 s] fun t => ∑ j ∈ Finset.range (k + 1),
        (evenHalfDeriv^[j] g 0 / (Nat.factorial j : ℝ)) * t ^ j := by
      filter_upwards [Iio_mem_nhds hs] with t ht
      simp [evenSqrtLift, not_le.mpr ht]
    exact ((by fun_prop : Continuous fun t : ℝ => ∑ j ∈ Finset.range (k + 1),
      (evenHalfDeriv^[j] g 0 / (Nat.factorial j : ℝ)) * t ^ j).continuousAt).congr heq.symm
  · have hR : ContinuousWithinAt (evenSqrtLift k g) (Ici 0) 0 := by
      have hc : ContinuousWithinAt (fun t => g (Real.sqrt t)) (Ici 0) 0 :=
        (hg.continuous.comp Real.continuous_sqrt).continuousAt.continuousWithinAt
      exact hc.congr (fun t ht => evenSqrtLift_of_nonneg k g ht)
        (evenSqrtLift_of_nonneg k g le_rfl)
    have hL : ContinuousWithinAt (evenSqrtLift k g) (Iic 0) 0 := by
      let P : ℝ → ℝ := fun t => ∑ j ∈ Finset.range (k + 1),
        (evenHalfDeriv^[j] g 0 / (Nat.factorial j : ℝ)) * t ^ j
      have hc : ContinuousWithinAt P (Iic 0) 0 :=
        (by fun_prop : Continuous P).continuousAt.continuousWithinAt
      have hP0 : evenSqrtLift k g 0 = P 0 := by
        rw [evenSqrtLift_of_nonneg k g le_rfl, Real.sqrt_zero]
        simp [P, Finset.sum_range_succ']
      refine hc.congr (fun t ht => ?_) hP0
      rcases eq_or_lt_of_le (mem_Iic.mp ht) with rfl | ht0
      · exact hP0
      · simp [evenSqrtLift, not_le.mpr ht0, P]
    have hu := hL.union hR
    rwa [Iic_union_Ici, continuousWithinAt_univ] at hu
  · have heq : evenSqrtLift k g =ᶠ[𝓝 s] fun t => g (Real.sqrt t) := by
      filter_upwards [Ioi_mem_nhds hs] with t ht
      exact evenSqrtLift_of_nonneg k g ht.le
    exact ((hg.continuous.comp Real.continuous_sqrt).continuousAt).congr heq.symm

lemma evenSqrtLift_contDiff (k : ℕ) :
    ∀ (g : ℝ → ℝ), ContDiff ℝ ∞ g → (∀ r : ℝ, g (-r) = g r) →
      ContDiff ℝ (k : ℕ∞ω) (evenSqrtLift k g) := by
  induction k with
  | zero =>
    intro g hg _
    exact contDiff_zero.mpr (evenSqrtLift_continuous 0 hg)
  | succ k ih =>
    intro g hg heven
    rw [show ((k + 1 : ℕ) : ℕ∞ω) = (k : ℕ) + 1 by simp, contDiff_succ_iff_deriv]
    have h1 := evenHalfDeriv_contDiff hg
    have h1e := evenHalfDeriv_even hg heven
    have hderiv_all : ∀ s : ℝ,
        HasDerivAt (evenSqrtLift (k + 1) g) (evenSqrtLift k (evenHalfDeriv g) s) s := by
      intro s
      rcases lt_trichotomy s 0 with hs | rfl | hs
      · have heq : evenSqrtLift (k + 1) g =ᶠ[𝓝 s]
            fun t => ∑ j ∈ Finset.range (k + 2),
              (evenHalfDeriv^[j] g 0 / (Nat.factorial j : ℝ)) * t ^ j := by
          filter_upwards [Iio_mem_nhds hs] with t ht
          simp [evenSqrtLift, not_le.mpr ht]
        have hpoly : HasDerivAt
            (fun t : ℝ => ∑ j ∈ Finset.range (k + 2),
              (evenHalfDeriv^[j] g 0 / (Nat.factorial j : ℝ)) * t ^ j)
            (∑ j ∈ Finset.range (k + 1),
              (evenHalfDeriv^[j] (evenHalfDeriv g) 0 / (Nat.factorial j : ℝ)) * s ^ j) s := by
          have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.range (k + 2)) =>
            ((hasDerivAt_pow j s).const_mul
              (evenHalfDeriv^[j] g 0 / (Nat.factorial j : ℝ)))
          refine hsum.congr_deriv ?_
          rw [Finset.sum_range_succ']
          simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Function.iterate_succ_apply, Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
          have hj : (j + 1 : ℝ) ≠ 0 := by positivity
          field_simp [hj]
        have hval : evenSqrtLift k (evenHalfDeriv g) s =
            ∑ j ∈ Finset.range (k + 1),
              (evenHalfDeriv^[j] (evenHalfDeriv g) 0 / (Nat.factorial j : ℝ)) * s ^ j := by
          simp [evenSqrtLift, not_le.mpr hs]
        rw [hval]
        exact hpoly.congr_of_eventuallyEq heq
      · have hR : HasDerivWithinAt (evenSqrtLift (k + 1) g) (evenHalfDeriv g 0) (Ici 0) 0 :=
          (hasDerivWithinAt_Ici_comp_sqrt_of_even hg heven).congr
            (fun t ht => evenSqrtLift_of_nonneg (k + 1) g ht)
            (evenSqrtLift_of_nonneg (k + 1) g le_rfl)
        have hL : HasDerivWithinAt (evenSqrtLift (k + 1) g) (evenHalfDeriv g 0) (Iic 0) 0 := by
          have hpoly : HasDerivAt
              (fun t : ℝ => ∑ j ∈ Finset.range (k + 2),
                (evenHalfDeriv^[j] g 0 / (Nat.factorial j : ℝ)) * t ^ j)
              (evenHalfDeriv g 0) 0 := by
            have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.range (k + 2)) =>
              ((hasDerivAt_pow j (0 : ℝ)).const_mul
                (evenHalfDeriv^[j] g 0 / (Nat.factorial j : ℝ)))
            refine hsum.congr_deriv ?_
            rw [Finset.sum_range_succ']
            simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
            rw [Finset.sum_range_succ']
            simp
          have hpolyW := hpoly.hasDerivWithinAt (s := Iic 0)
          refine hpolyW.congr ?_ ?_
          · intro t ht
            rcases eq_or_lt_of_le (mem_Iic.mp ht) with rfl | ht0
            · rw [evenSqrtLift_of_nonneg (k + 1) g le_rfl, Real.sqrt_zero,
                Finset.sum_range_succ']
              simp
            · simp [evenSqrtLift, not_le.mpr ht0]
          · rw [evenSqrtLift_of_nonneg (k + 1) g le_rfl, Real.sqrt_zero,
              Finset.sum_range_succ']
            simp
        have hu := hL.union hR
        rw [Iic_union_Ici, hasDerivWithinAt_univ] at hu
        have h0 : evenSqrtLift k (evenHalfDeriv g) 0 = evenHalfDeriv g 0 := by
          rw [evenSqrtLift_of_nonneg k (evenHalfDeriv g) le_rfl, Real.sqrt_zero]
        rwa [h0]
      · have heq : evenSqrtLift (k + 1) g =ᶠ[𝓝 s] fun t => g (Real.sqrt t) := by
          filter_upwards [Ioi_mem_nhds hs] with t ht
          exact evenSqrtLift_of_nonneg (k + 1) g ht.le
        have hval : evenSqrtLift k (evenHalfDeriv g) s = evenHalfDeriv g (Real.sqrt s) :=
          evenSqrtLift_of_nonneg k (evenHalfDeriv g) hs.le
        rw [hval]
        exact (hasDerivAt_comp_sqrt_of_even hg heven hs).congr_of_eventuallyEq heq
    refine ⟨fun s => (hderiv_all s).differentiableAt, fun h => by simp at h, ?_⟩
    have hderiv_eq : deriv (evenSqrtLift (k + 1) g) = evenSqrtLift k (evenHalfDeriv g) :=
      funext fun s => (hderiv_all s).deriv
    rw [hderiv_eq]
    exact ih (evenHalfDeriv g) h1 h1e

/-- If `g : ℝ → ℝ` is `C^∞` and even, then `x ↦ g ‖x‖` is `C^∞` on `BryantSpace`. -/
theorem contDiff_norm_comp_of_even {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (heven : ∀ r : ℝ, g (-r) = g r) :
    ContDiff ℝ ∞ (fun x : BryantSpace => g ‖x‖) := by
  rw [contDiff_infty]
  intro n
  have hsq : ContDiff ℝ (n : ℕ∞ω) (fun x : BryantSpace => ‖x‖ ^ 2) :=
    (contDiff_norm_sq ℝ).of_le le_top
  have hlift : ContDiff ℝ (n : ℕ∞ω) (evenSqrtLift n g) := evenSqrtLift_contDiff n g hg heven
  have heq : (fun x : BryantSpace => evenSqrtLift n g (‖x‖ ^ 2)) =
      fun x : BryantSpace => g ‖x‖ := by
    funext x
    rw [evenSqrtLift_of_nonneg n g (sq_nonneg ‖x‖), Real.sqrt_sq (norm_nonneg x)]
  rw [← heq]
  exact hlift.comp hsq

/-- Smooth radial quotient `w(r) / r` for a smooth odd function `w : ℝ → ℝ`:
`oddDivId w r = ∫ u in 0..1, deriv w (u * r)`. -/
def oddDivId (w : ℝ → ℝ) (r : ℝ) : ℝ :=
  radialIntegral 0 (deriv w) r

lemma oddDivId_contDiff {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ (oddDivId w) := by
  have hw' : ContDiff ℝ ∞ (deriv w) := (contDiff_infty_iff_deriv.mp hw).2
  exact contDiff_real_of_contDiffOn_univ
    (contDiffOn_radialIntegral (E := ℝ) (F := ℝ) (⊤ : ℕ∞) 0
      isOpen_univ (convex_univ.starConvex (mem_univ 0)) hw'.contDiffOn)

lemma oddDivId_even {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hodd : ∀ r : ℝ, w (-r) = -w r)
    (r : ℝ) : oddDivId w (-r) = oddDivId w r := by
  have hd : Differentiable ℝ w := hw.differentiable (by simp)
  simp only [oddDivId, radialIntegral, pow_zero, smul_eq_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  simpa [mul_neg] using deriv_neg_of_odd hd hodd (u * r)

@[simp] lemma oddDivId_zero (w : ℝ → ℝ) : oddDivId w 0 = deriv w 0 := by
  simp [oddDivId, radialIntegral_zero]

lemma mul_oddDivId_eq {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hw0 : w 0 = 0) (r : ℝ) :
    r * oddDivId w r = w r := by
  have hw' : Continuous (deriv w) := (contDiff_infty_iff_deriv.mp hw).2.continuous
  have hftc : ∫ t in (0 : ℝ)..r, deriv w t = w r - w 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => ((hw.differentiable (by simp)) t).hasDerivAt) (hw'.intervalIntegrable 0 r)
  rw [hw0, sub_zero] at hftc
  have hsub := intervalIntegral.smul_integral_comp_mul_right (deriv w) r (a := (0 : ℝ)) (b := 1)
  simp only [zero_mul, one_mul, smul_eq_mul] at hsub
  simpa [oddDivId, radialIntegral, pow_zero, smul_eq_mul] using hsub.trans hftc

/-- Smooth division by `r^2` for a smooth even function `h : ℝ → ℝ` with `h 0 = 0`:
`evenDivSq h r = 2 * ∫ u in 0..1, u * evenHalfDeriv h (u * r)`. -/
def evenDivSq (h : ℝ → ℝ) (r : ℝ) : ℝ :=
  2 * radialIntegral 1 (evenHalfDeriv h) r

lemma evenDivSq_contDiff {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (evenDivSq h) := by
  have h1 := evenHalfDeriv_contDiff hh
  exact contDiff_const.mul (contDiff_real_of_contDiffOn_univ
    (contDiffOn_radialIntegral (E := ℝ) (F := ℝ) (⊤ : ℕ∞) 1
      isOpen_univ (convex_univ.starConvex (mem_univ 0)) h1.contDiffOn))

lemma evenDivSq_even {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (heven : ∀ r : ℝ, h (-r) = h r)
    (r : ℝ) : evenDivSq h (-r) = evenDivSq h r := by
  simp only [evenDivSq, radialIntegral, pow_one, smul_eq_mul]
  congr 1
  refine intervalIntegral.integral_congr fun u _ => ?_
  simpa [mul_neg] using congrArg (u * ·) (evenHalfDeriv_even hh heven (u * r))

lemma sq_mul_evenDivSq_eq {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (heven : ∀ r : ℝ, h (-r) = h r)
    (hh0 : h 0 = 0) (r : ℝ) : r ^ 2 * evenDivSq h r = h r := by
  have h1 := evenHalfDeriv_contDiff hh
  have hcont : Continuous (fun t : ℝ => 2 * t * evenHalfDeriv h t) :=
    (continuous_const.mul (continuous_id : Continuous fun t : ℝ => t)).mul h1.continuous
  have hftc : ∫ t in (0 : ℝ)..r, (2 * t * evenHalfDeriv h t) = h r - h 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => ?_)
      (hcont.intervalIntegrable 0 r)
    rw [← deriv_eq_two_mul_evenHalfDeriv hh heven t]
    exact (hh.differentiable (by simp) t).hasDerivAt
  rw [hh0, sub_zero] at hftc
  have hsub := intervalIntegral.smul_integral_comp_mul_right
    (fun t : ℝ => 2 * t * evenHalfDeriv h t) r (a := (0 : ℝ)) (b := 1)
  simp only [zero_mul, one_mul, smul_eq_mul] at hsub
  rw [← hftc, ← hsub]
  simp only [evenDivSq, radialIntegral, pow_one, smul_eq_mul]
  rw [mul_left_comm, ← intervalIntegral.integral_const_mul (r ^ 2),
    ← intervalIntegral.integral_const_mul 2, ← intervalIntegral.integral_const_mul r]
  refine intervalIntegral.integral_congr fun u _ => ?_
  ring

/-- Smooth bilinear field on `BryantSpace` corresponding to a radial metric
`dr^2 + w(r)^2 g_{S^2}` when `w : ℝ → ℝ` is smooth, odd, `w'(0) = 1`, and `w(r) > 0` for `r > 0`. -/
def radialMetricBilinearField (w : ℝ → ℝ) (x : BryantSpace) :
    BryantSpace →L[ℝ] BryantSpace →L[ℝ] ℝ :=
  let q := oddDivId w
  let ψ := evenDivSq (fun t => 1 - q t ^ 2)
  let b : BryantSpace →L[ℝ] BryantSpace →L[ℝ] ℝ := innerSL ℝ
  q ‖x‖ ^ 2 • b + ψ ‖x‖ • (b x).smulRight (b x)

lemma radialMetricBilinearField_eq_radialBilinearField {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hodd : ∀ r : ℝ, w (-r) = -w r) (hw1 : deriv w 0 = 1) {x : BryantSpace} (hx : x ≠ 0) :
    radialMetricBilinearField w x = radialBilinearField w x := by
  have hw0 : w 0 = 0 := by
    have := hodd 0
    rw [neg_zero] at this
    linarith
  let q := oddDivId w
  have hq : ContDiff ℝ ∞ q := oddDivId_contDiff hw
  have hqe : ∀ r : ℝ, q (-r) = q r := oddDivId_even hw hodd
  have h1q0 : (1 - q 0 ^ 2 : ℝ) = 0 := by
    simp [q, hw1]
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hqr : q ‖x‖ = w ‖x‖ / ‖x‖ := by
    have hm := mul_oddDivId_eq hw hw0 ‖x‖
    change ‖x‖ * q ‖x‖ = w ‖x‖ at hm
    field_simp [hr]
    linarith
  have hψr : evenDivSq (fun t => 1 - q t ^ 2) ‖x‖ = (1 - (w ‖x‖ / ‖x‖) ^ 2) / ‖x‖ ^ 2 := by
    have hm := sq_mul_evenDivSq_eq ((contDiff_const.sub (hq.pow 2)))
      (fun t => by simp [hqe t]) h1q0 ‖x‖
    rw [hqr] at hm
    field_simp [hr] at hm ⊢
    linarith
  ext v z
  simp only [radialMetricBilinearField, add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.smulRight_apply, radialBilinearField_apply]
  dsimp only [q] at hqr hψr
  rw [hqr, hψr]
  change (w ‖x‖ / ‖x‖) ^ 2 * ⟪v, z⟫_ℝ +
      (1 - (w ‖x‖ / ‖x‖) ^ 2) / ‖x‖ ^ 2 * (⟪x, v⟫_ℝ * ⟪x, z⟫_ℝ) = _
  ring

lemma radialMetricBilinearField_zero {w : ℝ → ℝ} (hw1 : deriv w 0 = 1) (v z : BryantSpace) :
    radialMetricBilinearField w 0 v z = ⟪v, z⟫_ℝ := by
  simp [radialMetricBilinearField, hw1]
  rfl

lemma radialMetricBilinearField_contDiff {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hodd : ∀ r : ℝ, w (-r) = -w r) :
    ContDiff ℝ ∞ (radialMetricBilinearField w) := by
  let : IsBoundedSMul ℝ (BryantSpace →L[ℝ] BryantSpace →L[ℝ] ℝ) :=
    NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := BryantSpace →L[ℝ] BryantSpace →L[ℝ] ℝ)
  let q := oddDivId w
  have hq : ContDiff ℝ ∞ q := oddDivId_contDiff hw
  have hqe : ∀ r : ℝ, q (-r) = q r := oddDivId_even hw hodd
  have hqnorm : ContDiff ℝ ∞ (fun x : BryantSpace => q ‖x‖ ^ 2) :=
    (contDiff_norm_comp_of_even hq hqe).pow 2
  have hψ : ContDiff ℝ ∞ (evenDivSq (fun t => 1 - q t ^ 2)) :=
    evenDivSq_contDiff (contDiff_const.sub (hq.pow 2))
  have hψe : ∀ r : ℝ, evenDivSq (fun t => 1 - q t ^ 2) (-r) =
      evenDivSq (fun t => 1 - q t ^ 2) r :=
    evenDivSq_even (contDiff_const.sub (hq.pow 2)) (fun t => by simp [hqe t])
  have hψnorm : ContDiff ℝ ∞ (fun x : BryantSpace => evenDivSq (fun t => 1 - q t ^ 2) ‖x‖) :=
    contDiff_norm_comp_of_even hψ hψe
  let b : BryantSpace →L[ℝ] BryantSpace →L[ℝ] ℝ := innerSL ℝ
  have hlin : ContDiff ℝ ∞ (fun x : BryantSpace => (b x).smulRight (b x)) := by
    have hb : ContDiff ℝ ∞ (fun x : BryantSpace => b x) := b.contDiff
    exact hb.smulRight hb
  change ContDiff ℝ ∞ (fun x : BryantSpace => q ‖x‖ ^ 2 • b +
    evenDivSq (fun t => 1 - q t ^ 2) ‖x‖ • (b x).smulRight (b x))
  exact (hqnorm.smul contDiff_const).add (hψnorm.smul hlin)

/-- Smooth Riemannian metric on `BryantSpace` induced by an odd smooth warping function
`w : ℝ → ℝ` with `w'(0) = 1` and `w(r) > 0` for `r > 0`. -/
def radialMetricOfOdd (w : ℝ → ℝ) (hw : ContDiff ℝ ∞ w) (hodd : ∀ r : ℝ, w (-r) = -w r)
    (hw1 : deriv w 0 = 1) (hwpos : ∀ r : ℝ, 0 < r → 0 < w r) :
    SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace :=
  smoothMetricOfBilinearField (radialMetricBilinearField w)
    (fun x v z => by
      by_cases hx : x = 0
      · subst x; simp only [radialMetricBilinearField_zero hw1, real_inner_comm]
      · rw [radialMetricBilinearField_eq_radialBilinearField hw hodd hw1 hx]
        exact radialBilinearField_symm w x v z)
    (fun x v hv => by
      by_cases hx : x = 0
      · subst x
        rw [radialMetricBilinearField_zero hw1, real_inner_self_eq_norm_sq]
        exact sq_pos_of_pos (norm_pos_iff.mpr hv)
      · rw [radialMetricBilinearField_eq_radialBilinearField hw hodd hw1 hx]
        exact radialBilinearField_pos hx (hwpos ‖x‖ (norm_pos_iff.mpr hx)).ne' hv)
    (radialMetricBilinearField_contDiff hw hodd)

lemma radialMetricOfOdd_inner_zero {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hodd : ∀ r : ℝ, w (-r) = -w r) (hw1 : deriv w 0 = 1)
    (hwpos : ∀ r : ℝ, 0 < r → 0 < w r) (v z : BryantSpace) :
    (radialMetricOfOdd w hw hodd hw1 hwpos).inner 0 v z = ⟪v, z⟫_ℝ := by
  unfold radialMetricOfOdd
  rw [smoothMetricOfBilinearField_inner, radialMetricBilinearField_zero hw1]

lemma radialMetricOfOdd_inner_ne_zero {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hodd : ∀ r : ℝ, w (-r) = -w r) (hw1 : deriv w 0 = 1)
    (hwpos : ∀ r : ℝ, 0 < r → 0 < w r) {x : BryantSpace} (hx : x ≠ 0) (v z : BryantSpace) :
    (radialMetricOfOdd w hw hodd hw1 hwpos).inner x v z = radialBilinearField w x v z := by
  unfold radialMetricOfOdd
  rw [smoothMetricOfBilinearField_inner,
    radialMetricBilinearField_eq_radialBilinearField hw hodd hw1 hx]

end EvenRadial

/-! ## Section 2: Asymptotics at `-∞` and uniqueness of the unstable separatrix -/

section BryantAsymptotics

open BryantODE

private lemma hasDerivAt_bryant_u_v {γ : ℝ → State}
    (hγ : ∀ t, HasDerivAt γ (bryantVF (γ t)) t) (t : ℝ) :
    let u := fun s => 1 - (γ s).1
    let v := fun s => (γ s).2 - 2
    HasDerivAt u (v t - u t ^ 2 - u t * v t) t ∧
      HasDerivAt v (2 * u t + v t - 2 * u t ^ 2 - u t * v t) t := by
  have hx := hasDerivAt_fst_at (hγ t)
  have hy := hasDerivAt_snd_at (hγ t)
  constructor
  · have h := (hasDerivAt_const t (1 : ℝ)).sub hx
    refine h.congr_deriv ?_
    ring
  · have h := hy.sub (hasDerivAt_const t (2 : ℝ))
    refine h.congr_deriv ?_
    ring

private lemma strictMono_exp_wlin {γ : ℝ → State}
    (hγ : ∀ t, HasDerivAt γ (bryantVF (γ t)) t)
    (hR : ∀ t, γ t ∈ bryantRegion) :
    let wlin := fun t => (γ t).2 + 2 * (γ t).1 - 4
    (∀ t, HasDerivAt (fun s => Real.exp s * wlin s)
      (Real.exp t * (1 - (γ t).1) * ((γ t).2 - 2)) t) ∧
    (∀ t, 0 < wlin t) := by
  intro wlin
  have hlim : Tendsto (fun s => (γ s).1) atBot (𝓝 1) := by
    have := tendsto_atBot_one_two_of_mem_bryantRegion hγ (fun t _ => hR t)
    exact (continuous_fst.tendsto (1, 2)).comp this
  have hlim2 : Tendsto (fun s => (γ s).2) atBot (𝓝 2) := by
    have := tendsto_atBot_one_two_of_mem_bryantRegion hγ (fun t _ => hR t)
    exact (continuous_snd.tendsto (1, 2)).comp this
  have hder : ∀ t, HasDerivAt (fun s => Real.exp s * wlin s)
      (Real.exp t * (1 - (γ t).1) * ((γ t).2 - 2)) t := by
    intro t
    have hx := hasDerivAt_fst_at (hγ t)
    have hy := hasDerivAt_snd_at (hγ t)
    have hw : HasDerivAt wlin
        ((γ t).1 * ((γ t).2 - 2 * (γ t).1) + 2 * ((γ t).1 * ((γ t).1 - (γ t).2) + 1)) t :=
      (hy.add (hx.const_mul 2)).sub_const 4
    have h := (Real.hasDerivAt_exp t).mul hw
    refine h.congr_deriv ?_
    dsimp only [wlin]
    ring
  have hpos_der : ∀ t, 0 < Real.exp t * (1 - (γ t).1) * ((γ t).2 - 2) := by
    intro t
    have hx1 : 0 < 1 - (γ t).1 := sub_pos.mpr (hR t).2.1
    have hy2 : 0 < (γ t).2 - 2 := sub_pos.mpr (bryantRegion_gt_two (hR t))
    positivity
  have hmono : StrictMono (fun s => Real.exp s * wlin s) :=
    strictMono_of_deriv_pos fun t => (hder t).deriv ▸ hpos_der t
  have hzero : Tendsto (fun s => Real.exp s * wlin s) atBot (𝓝 0) := by
    have hwl : Tendsto wlin atBot (𝓝 0) := by
      have h := (hlim2.add (hlim.const_mul 2)).sub_const 4
      rw [show (2 : ℝ) + 2 * 1 - 4 = 0 by norm_num] at h
      simpa [wlin] using h
    have hexp : Tendsto Real.exp atBot (𝓝 0) := Real.tendsto_exp_atBot
    simpa using hexp.mul hwl
  refine ⟨hder, fun t => ?_⟩
  have hgt : 0 < Real.exp t * wlin t := by
    by_contra hle
    have hle' : Real.exp t * wlin t ≤ 0 := le_of_not_gt hle
    have hlt : Real.exp (t - 1) * wlin (t - 1) < Real.exp t * wlin t := hmono (by linarith)
    have hlim_le : 0 ≤ Real.exp (t - 1) * wlin (t - 1) :=
      le_of_tendsto hzero
        (by filter_upwards [eventually_lt_atBot (t - 1)] with s hs; exact (hmono hs).le)
    linarith
  exact (mul_pos_iff_of_pos_left (Real.exp_pos t)).mp hgt

private lemma tendsto_zero_sub_exp_atBot {f : ℝ → ℝ} (hf : Tendsto f atBot (𝓝 0)) :
    ∀ ε > 0, ∃ T, ∀ t ≤ T, |f t| ≤ ε := by
  intro ε hε
  obtain ⟨T, hT⟩ := eventually_atBot.mp (hf.eventually (Metric.ball_mem_nhds 0 hε))
  exact ⟨T, fun t ht => (by simpa [Real.dist_eq] using (hT t ht).le)⟩

private lemma bryant_u_v_bounds {γ : ℝ → State}
    (hγ : ∀ t, HasDerivAt γ (bryantVF (γ t)) t)
    (hR : ∀ t, γ t ∈ bryantRegion) :
    ∃ T₀ : ℝ, ∀ t ≤ T₀,
      (1 - (γ t).1) + ((γ t).2 - 2) ≤ 1 / 4 ∧
      (γ t).2 - 2 < 3 * (1 - (γ t).1) ∧
      ((γ t).2 + 2 * (γ t).1 - 4) < (1 / 2 : ℝ) * (1 - (γ t).1) := by
  have hlim := tendsto_atBot_one_two_of_mem_bryantRegion hγ (fun t _ => hR t)
  let u := fun t => 1 - (γ t).1
  let v := fun t => (γ t).2 - 2
  have hu0 : Tendsto u atBot (𝓝 0) := by
    have := (continuous_fst.tendsto (1, 2)).comp hlim
    simpa [u] using ((tendsto_const_nhds (x := (1 : ℝ))).sub this)
  have hv0 : Tendsto v atBot (𝓝 0) := by
    have := (continuous_snd.tendsto (1, 2)).comp hlim
    simpa [v] using (this.sub (tendsto_const_nhds (x := (2 : ℝ))))
  obtain ⟨Tu, hTu⟩ := tendsto_zero_sub_exp_atBot hu0 (1 / 20) (by norm_num)
  obtain ⟨Tv, hTv⟩ := tendsto_zero_sub_exp_atBot hv0 (1 / 20) (by norm_num)
  let T₀ := min Tu Tv
  have hub : ∀ t ≤ T₀, 0 < u t ∧ u t ≤ 1 / 20 ∧ 0 < v t ∧ v t ≤ 1 / 20 := by
    intro t ht
    have hu_pos : 0 < u t := sub_pos.mpr (hR t).2.1
    have hv_pos : 0 < v t := sub_pos.mpr (bryantRegion_gt_two (hR t))
    exact ⟨hu_pos, (le_abs_self _).trans (hTu t (ht.trans (min_le_left _ _))),
      hv_pos, (le_abs_self _).trans (hTv t (ht.trans (min_le_right _ _)))⟩
  have h3u : ∀ t ≤ T₀, v t < 3 * u t := by
    intro t₀ ht₀
    by_contra hle
    have hg0 : 3 * u t₀ - v t₀ ≤ 0 := by linarith
    let g := fun t => 3 * u t - v t
    have hg_der : ∀ t, HasDerivAt g
        (2 * (v t - 3 * u t) + u t * (4 - u t - 2 * v t)) t := by
      intro t
      obtain ⟨hdu, hdv⟩ := hasDerivAt_bryant_u_v hγ t
      have h := (hdu.const_mul 3).sub hdv
      refine h.congr_deriv ?_
      dsimp only [u, v]
      ring
    have hg_pos_at_le : ∀ t ≤ T₀, g t ≤ 0 →
        0 < 2 * (v t - 3 * u t) + u t * (4 - u t - 2 * v t) := by
      intro t ht hgt
      obtain ⟨hup, hul, hvp, hvl⟩ := hub t ht
      have hv3u : 0 ≤ v t - 3 * u t := by dsimp [g] at hgt; linarith
      have h4 : 0 < 4 - u t - 2 * v t := by linarith
      nlinarith
    have hg_neg_before : ∀ t < t₀, g t < 0 := by
      intro t ht
      by_contra hge
      have hge' : 0 ≤ g t := le_of_not_gt hge
      have hstart : ∃ a ∈ Ico t t₀, 0 < g a := by
        rcases lt_or_eq_of_le hge' with hgt | heq
        · exact ⟨t, ⟨le_rfl, ht⟩, hgt⟩
        · have hdg : 0 < deriv g t := by
            rw [(hg_der t).deriv]
            exact hg_pos_at_le t (ht.le.trans ht₀) heq.symm.le
          have hslope : Tendsto (slope g t) (𝓝[>] t) (𝓝 (deriv g t)) := by
            rw [(hg_der t).deriv]
            exact (hg_der t).tendsto_slope.mono_left (nhdsGT_le_nhdsNE t)
          have hev := (hslope.eventually (Ioi_mem_nhds hdg)).and (Ioo_mem_nhdsGT ht)
          obtain ⟨a, ha1, ha2⟩ := hev.exists
          have hga : 0 < g a := by
            rw [slope_def_field] at ha1
            have hda : 0 < a - t := sub_pos.mpr ha2.1
            have hmul := mul_pos ha1 hda
            rw [div_mul_cancel₀ _ hda.ne'] at hmul
            linarith [heq]
          exact ⟨a, ⟨ha2.1.le, ha2.2⟩, hga⟩
      obtain ⟨a, haI, hga⟩ := hstart
      have hpos_end : ∀ s ∈ Icc a t₀, 0 < g s := by
        refine pos_of_forall_zero_deriv_pos
          (fun s hs => hg_der s)
          (fun s hs hzs => hg_pos_at_le s (hs.2.trans ht₀) hzs.le) hga
      have := hpos_end t₀ ⟨haI.2.le, le_rfl⟩
      linarith
    have hg_strictMono : StrictMonoOn g (Iic t₀) := by
      refine strictMonoOn_of_deriv_pos (convex_Iic t₀)
        (continuous_iff_continuousAt.mpr fun s => (hg_der s).continuousAt).continuousOn ?_
      intro s hs
      have hst : s < t₀ := by simpa [interior_Iic] using hs
      rw [(hg_der s).deriv]
      exact hg_pos_at_le s (hst.le.trans ht₀) (hg_neg_before s hst).le
    have hlt1 : ∀ s < t₀ - 1, g s < g (t₀ - 1) := fun s hs =>
      hg_strictMono (hs.le.trans (by linarith : t₀ - 1 ≤ t₀)) (by linarith : t₀ - 1 ≤ t₀) hs
    have hg0_lim : Tendsto g atBot (𝓝 0) := by
      simpa [g] using (hu0.const_mul 3).sub hv0
    have hle_lim : 0 ≤ g (t₀ - 1) :=
      le_of_tendsto hg0_lim
        (by filter_upwards [eventually_lt_atBot (t₀ - 1)] with s hs; exact (hlt1 s hs).le)
    have hneg1 : g (t₀ - 1) < 0 := hg_neg_before (t₀ - 1) (by linarith)
    linarith
  have hwlin_lt : ∀ t ≤ T₀, (γ t).2 + 2 * (γ t).1 - 4 < (1 / 2 : ℝ) * u t := by
    intro t ht
    let wlin := fun s => (γ s).2 + 2 * (γ s).1 - 4
    let q := fun s => u s - 2 * wlin s
    have hq_der : ∀ s, HasDerivAt q
        (2 * u s + 3 * wlin s - u s ^ 2 - 3 * u s * v s) s := by
      intro s
      obtain ⟨hdu, hdv⟩ := hasDerivAt_bryant_u_v hγ s
      have hw : HasDerivAt wlin (-wlin s + u s * v s) s := by
        have h := (hdv.sub (hdu.const_mul 2))
        refine h.congr_of_eventuallyEq ?_ |>.congr_deriv ?_
        · exact Eventually.of_forall fun r => by dsimp [wlin, u, v]; ring
        · dsimp [wlin, u, v]; ring
      have h := hdu.sub (hw.const_mul 2)
      refine h.congr_deriv ?_
      dsimp [wlin, u, v]; ring
    have hw_pos := (strictMono_exp_wlin hγ hR).2
    have hq_pos_der : ∀ s ≤ T₀,
        0 < 2 * u s + 3 * wlin s - u s ^ 2 - 3 * u s * v s := by
      intro s hs
      obtain ⟨hup, hul, hvp, hvl⟩ := hub s hs
      have hwp := hw_pos s
      have hv3 : v s < 3 * u s := h3u s hs
      nlinarith
    have hq_strictMono : StrictMonoOn q (Iic T₀) := by
      refine strictMonoOn_of_deriv_pos (convex_Iic T₀)
        (continuous_iff_continuousAt.mpr fun s => (hq_der s).continuousAt).continuousOn ?_
      intro s hs
      have hst : s < T₀ := by simpa [interior_Iic] using hs
      rw [(hq_der s).deriv]
      exact hq_pos_der s hst.le
    have hq0 : Tendsto q atBot (𝓝 0) := by
      have hw0 : Tendsto wlin atBot (𝓝 0) := by
        have hsum := (((continuous_snd.tendsto (1, 2)).comp hlim).add
          (((continuous_fst.tendsto (1, 2)).comp hlim).const_mul 2)).sub_const 4
        rw [show (2 : ℝ) + 2 * 1 - 4 = 0 by norm_num] at hsum
        simpa [wlin] using hsum
      simpa [q] using hu0.sub (hw0.const_mul 2)
    have hq_pos : 0 < q t := by
      have h1 : ∀ s < t - 1, q s < q (t - 1) := fun s hs =>
        hq_strictMono (hs.le.trans (by linarith : t - 1 ≤ T₀)) (by linarith : t - 1 ≤ T₀) hs
      have hle0 : 0 ≤ q (t - 1) :=
        le_of_tendsto hq0
          (by filter_upwards [eventually_lt_atBot (t - 1)] with s hs; exact (h1 s hs).le)
      have hgt : q (t - 1) < q t := hq_strictMono (mem_Iic.mpr (by linarith)) ht (by linarith)
      linarith
    dsimp only [q] at hq_pos
    change u t - 2 * ((γ t).2 + 2 * (γ t).1 - 4) > 0 at hq_pos
    linarith
  refine ⟨T₀, fun t ht => ⟨?_, h3u t ht, hwlin_lt t ht⟩⟩
  obtain ⟨_, hul, _, hvl⟩ := hub t ht
  linarith

/-- Precise asymptotics at `-∞` for any trajectory in `bryantRegion` tending to `(1, 2)`. -/
theorem bryant_trajectory_asymptotics {γ : ℝ → State}
    (hγ : ∀ t, HasDerivAt γ (bryantVF (γ t)) t)
    (hR : ∀ t, γ t ∈ bryantRegion) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ T₂ C₂ : ℝ, 0 < C₂ ∧
      Tendsto (fun t => Real.exp (-2 * t) * (1 - (γ t).1)) atBot (𝓝 c₀) ∧
      ∀ t ≤ T₂,
        (1 - (γ t).1) + ((γ t).2 - 2) ≤ 1 / 4 ∧
        (γ t).2 - 2 < 3 * (1 - (γ t).1) ∧
        ((γ t).2 + 2 * (γ t).1 - 4) < (1 / 2 : ℝ) * (1 - (γ t).1) ∧
        (γ t).2 + 2 * (γ t).1 - 4 ≤ C₂ * Real.exp (3 * t) ∧
        |Real.exp (-2 * t) * (1 - (γ t).1) - c₀| ≤ C₂ * Real.exp t := by
  obtain ⟨T₀, hT₀⟩ := bryant_u_v_bounds hγ hR
  let u := fun t => 1 - (γ t).1
  let v := fun t => (γ t).2 - 2
  let wlin := fun t => (γ t).2 + 2 * (γ t).1 - 4
  have hwpos := (strictMono_exp_wlin hγ hR).2
  have hu_pos : ∀ t, 0 < u t := fun t => sub_pos.mpr (hR t).2.1
  have hu_decay : ∀ t ≤ T₀, u t ≤ u T₀ * Real.exp ((3 / 2 : ℝ) * (t - T₀)) := by
    intro t ht
    let g := fun s => Real.exp (-(3 / 2 : ℝ) * s) * u s
    have hg_der : ∀ s ≤ T₀, HasDerivAt g
        (Real.exp (-(3 / 2 : ℝ) * s) * ((1 / 2 : ℝ) * u s + wlin s - u s * (u s + v s))) s := by
      intro s _
      obtain ⟨hdu, _⟩ := hasDerivAt_bryant_u_v hγ s
      have hexp : HasDerivAt (fun r => Real.exp (-(3 / 2 : ℝ) * r))
          (Real.exp (-(3 / 2 : ℝ) * s) * (-(3 / 2 : ℝ))) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-(3 / 2 : ℝ))).exp
      have h := hexp.mul hdu
      refine h.congr_deriv ?_
      dsimp only [wlin, u, v]
      ring
    have hg_mono : MonotoneOn g (Iic T₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Iic T₀)
        (fun s hs => (hg_der s hs).continuousAt.continuousWithinAt)
        (fun s hs =>
          (hg_der s (interior_subset (s := Iic T₀) hs)).differentiableAt.differentiableWithinAt) ?_
      intro s hs
      have hs' : s ≤ T₀ := interior_subset (s := Iic T₀) hs
      rw [(hg_der s hs').deriv]
      have h1 := (hT₀ s hs').1
      have hwp := (hwpos s).le
      have hup := (hu_pos s).le
      have hfac : 0 ≤ (1 / 2 : ℝ) * u s + wlin s - u s * (u s + v s) := by
        nlinarith
      exact mul_nonneg (Real.exp_pos _).le hfac
    have hle := hg_mono ht le_rfl ht
    dsimp only [g] at hle
    have heq : Real.exp ((3 / 2 : ℝ) * (t - T₀)) =
        Real.exp (-(3 / 2 : ℝ) * T₀) / Real.exp (-(3 / 2 : ℝ) * t) := by
      rw [← Real.exp_sub]
      congr 1
      ring
    rw [heq]
    have hexpt : 0 < Real.exp (-(3 / 2 : ℝ) * t) := Real.exp_pos _
    rw [mul_div_assoc', le_div_iff₀ hexpt]
    linarith [hle]
  let A₀ := u T₀ * Real.exp (-(3 / 2 : ℝ) * T₀)
  have hA₀ : 0 < A₀ := mul_pos (hu_pos T₀) (Real.exp_pos _)
  have hu_exp : ∀ t ≤ T₀, u t ≤ A₀ * Real.exp ((3 / 2 : ℝ) * t) := by
    intro t ht
    have h := hu_decay t ht
    have he : u T₀ * Real.exp ((3 / 2 : ℝ) * (t - T₀)) = A₀ * Real.exp ((3 / 2 : ℝ) * t) := by
      dsimp only [A₀]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rwa [he] at h
  have hwlin_bound : ∀ t ≤ T₀, wlin t ≤ (3 / 4 : ℝ) * A₀ ^ 2 * Real.exp (3 * t) := by
    intro t ht
    obtain ⟨hder_ew, _⟩ := strictMono_exp_wlin hγ hR
    have hder_diff : ∀ s ≤ T₀,
        HasDerivAt (fun r => Real.exp r * wlin r - (3 / 4 : ℝ) * A₀ ^ 2 * Real.exp (4 * r))
          (Real.exp s * u s * v s - 3 * A₀ ^ 2 * Real.exp (4 * s)) s := by
      intro s _
      have hexp4 : HasDerivAt (fun r => (3 / 4 : ℝ) * A₀ ^ 2 * Real.exp (4 * r))
          (3 * A₀ ^ 2 * Real.exp (4 * s)) s := by
        have h := (((hasDerivAt_id' s).const_mul (4 : ℝ)).exp).const_mul ((3 / 4 : ℝ) * A₀ ^ 2)
        refine h.congr_deriv ?_
        ring
      exact (hder_ew s).sub hexp4
    have hanti : AntitoneOn (fun r => Real.exp r * wlin r -
        (3 / 4 : ℝ) * A₀ ^ 2 * Real.exp (4 * r)) (Iic T₀) := by
      refine antitoneOn_of_deriv_nonpos (convex_Iic T₀)
        (fun s hs => (hder_diff s hs).continuousAt.continuousWithinAt)
        (fun s hs =>
          (hder_diff s (interior_subset (s := Iic T₀) hs)).differentiableAt.differentiableWithinAt)
        ?_
      intro s hs
      have hs' : s ≤ T₀ := interior_subset (s := Iic T₀) hs
      rw [(hder_diff s hs').deriv]
      have hv3 := (hT₀ s hs').2.1
      have hus := hu_exp s hs'
      have hup := (hu_pos s).le
      have hprod : u s * v s ≤ 3 * u s ^ 2 := by nlinarith
      have hsq : u s ^ 2 ≤ A₀ ^ 2 * Real.exp (3 * s) := by
        have := pow_le_pow_left₀ hup hus 2
        rw [mul_pow, ← Real.exp_nat_mul] at this
        simpa [show (2 : ℝ) * (3 / 2 * s) = 3 * s by ring] using this
      have hexp4 : Real.exp s * Real.exp (3 * s) = Real.exp (4 * s) := by
        rw [← Real.exp_add]; congr 1; ring
      nlinarith [Real.exp_pos s, hexp4]
    have hlim_zero : Tendsto (fun r => Real.exp r * wlin r -
        (3 / 4 : ℝ) * A₀ ^ 2 * Real.exp (4 * r)) atBot (𝓝 0) := by
      have hw0 : Tendsto wlin atBot (𝓝 0) := by
        have hlim := tendsto_atBot_one_two_of_mem_bryantRegion hγ (fun r _ => hR r)
        have hsum := (((continuous_snd.tendsto (1, 2)).comp hlim).add
          (((continuous_fst.tendsto (1, 2)).comp hlim).const_mul 2)).sub_const 4
        rw [show (2 : ℝ) + 2 * 1 - 4 = 0 by norm_num] at hsum
        simpa [wlin] using hsum
      have h1 : Tendsto (fun r => Real.exp r * wlin r) atBot (𝓝 0) := by
        simpa using Real.tendsto_exp_atBot.mul hw0
      have h2 : Tendsto (fun r => (3 / 4 : ℝ) * A₀ ^ 2 * Real.exp (4 * r)) atBot (𝓝 0) := by
        have h4 : Tendsto (fun r : ℝ => 4 * r) atBot atBot :=
          tendsto_const_mul_atBot_of_pos (by norm_num) |>.mpr tendsto_id
        simpa using (Real.tendsto_exp_atBot.comp h4).const_mul ((3 / 4 : ℝ) * A₀ ^ 2)
      simpa using h1.sub h2
    have hle0 : Real.exp t * wlin t - (3 / 4 : ℝ) * A₀ ^ 2 * Real.exp (4 * t) ≤ 0 := by
      refine ge_of_tendsto hlim_zero ?_
      filter_upwards [eventually_le_atBot t] with r hr
      exact hanti (hr.trans ht) ht hr
    have heq4 : Real.exp (4 * t) = Real.exp t * Real.exp (3 * t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [heq4] at hle0
    nlinarith [Real.exp_pos t]
  let K : ℝ := (3 / 4 : ℝ) * A₀ ^ 2 + 4 * A₀ ^ 2
  have hK : 0 < K := by positivity
  let φ : ℝ → ℝ := fun t => Real.exp (-2 * t) * u t
  have hφ_der : ∀ s ≤ T₀, HasDerivAt φ
      (Real.exp (-2 * s) * (wlin s - u s * (u s + v s))) s := by
    intro s _
    obtain ⟨hdu, _⟩ := hasDerivAt_bryant_u_v hγ s
    have hexp : HasDerivAt (fun r => Real.exp (-2 * r)) (Real.exp (-2 * s) * (-2)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-2 : ℝ)).exp
    have h := hexp.mul hdu
    refine h.congr_deriv ?_
    dsimp only [wlin, u, v]
    ring
  have hφ_der_bound : ∀ s ≤ T₀, |deriv φ s| ≤ K * Real.exp s := by
    intro s hs
    rw [(hφ_der s hs).deriv, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hw1 := hwlin_bound s hs
    have hwp := (hwpos s).le
    have hv3 := (hT₀ s hs).2.1
    have hus := hu_exp s hs
    have hup := (hu_pos s).le
    have hvp : 0 ≤ v s := (sub_pos.mpr (bryantRegion_gt_two (hR s))).le
    have hsq : u s ^ 2 ≤ A₀ ^ 2 * Real.exp (3 * s) := by
      have := pow_le_pow_left₀ hup hus 2
      rw [mul_pow, ← Real.exp_nat_mul] at this
      simpa [show (2 : ℝ) * (3 / 2 * s) = 3 * s by ring] using this
    have huv : u s * (u s + v s) ≤ 4 * A₀ ^ 2 * Real.exp (3 * s) := by nlinarith
    have habs : |wlin s - u s * (u s + v s)| ≤ K * Real.exp (3 * s) := by
      rw [abs_le]
      have huv_nn : 0 ≤ u s * (u s + v s) := mul_nonneg hup (add_nonneg hup hvp)
      constructor <;> dsimp only [K] <;> linarith
    calc Real.exp (-2 * s) * |wlin s - u s * (u s + v s)|
        ≤ Real.exp (-2 * s) * (K * Real.exp (3 * s)) :=
          mul_le_mul_of_nonneg_left habs (Real.exp_pos _).le
      _ = K * Real.exp s := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          ring
  have hφ_cauchy : ∀ a b : ℝ, a ≤ b → b ≤ T₀ → |φ b - φ a| ≤ K * Real.exp b := by
    intro a b hab hb
    have hcont : ContinuousOn φ (Icc a b) :=
      fun s hs => (hφ_der s (hs.2.trans hb)).continuousAt.continuousWithinAt
    have hint : IntervalIntegrable (deriv φ) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      refine IntegrableOn.mono_set (ContinuousOn.integrableOn_Icc ?_) Ioc_subset_Icc_self
      intro s hs
      have hcon : ContinuousOn (fun r => Real.exp (-2 * r) * (wlin r - u r * (u r + v r)))
          (Icc a b) := by
        have hγc : Continuous γ := continuous_iff_continuousAt.mpr fun r => (hγ r).continuousAt
        have huc : Continuous u := continuous_const.sub (continuous_fst.comp hγc)
        have hvc : Continuous v := (continuous_snd.comp hγc).sub continuous_const
        have hwc : Continuous wlin :=
          ((continuous_snd.comp hγc).add (continuous_const.mul (continuous_fst.comp hγc))).sub
            continuous_const
        exact ((Continuous.comp Real.continuous_exp (continuous_const.mul continuous_id)).mul
          (hwc.sub (huc.mul (huc.add hvc)))).continuousOn
      exact (hcon s hs).congr (fun r hr => (hφ_der r (hr.2.trans hb)).deriv)
        (hφ_der s (hs.2.trans hb)).deriv
    have hftc : ∫ s in a..b, deriv φ s = φ b - φ a := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont ?_ hint
      intro s hs
      have hds := hφ_der s (hs.2.le.trans hb)
      rw [hds.deriv]
      exact hds
    rw [← hftc]
    have hnorm : |∫ s in a..b, deriv φ s| ≤ ∫ s in a..b, |deriv φ s| :=
      intervalIntegral.abs_integral_le_integral_abs hab
    have hmono : ∫ s in a..b, |deriv φ s| ≤ ∫ s in a..b, K * Real.exp s := by
      refine intervalIntegral.integral_mono_on hab hint.abs
        ((continuous_const.mul Real.continuous_exp).intervalIntegrable a b) ?_
      intro s hs
      exact hφ_der_bound s (hs.2.trans hb)
    have hint_exp : ∫ s in a..b, K * Real.exp s = K * Real.exp b - K * Real.exp a := by
      rw [intervalIntegral.integral_const_mul, integral_exp]
      ring
    have hpos_a : 0 ≤ K * Real.exp a := mul_nonneg hK.le (Real.exp_pos a).le
    linarith
  have hcauchySeq : CauchySeq (fun n : ℕ => φ (T₀ - n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ : ∃ N : ℕ, K * Real.exp (T₀ - N) < ε := by
      have hlim : Tendsto (fun n : ℕ => K * Real.exp (T₀ - (n : ℝ))) atTop (𝓝 0) := by
        have hsub : Tendsto (fun n : ℕ => T₀ - (n : ℝ)) atTop atBot := by
          rw [tendsto_atBot]
          intro b
          rw [eventually_atTop]
          obtain ⟨N, hN⟩ := exists_nat_gt (T₀ - b)
          refine ⟨N, fun n hn => ?_⟩
          have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        simpa using (Real.tendsto_exp_atBot.comp hsub).const_mul K
      exact (hlim.eventually (Iio_mem_nhds hε)).exists
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    wlog hmn : m ≤ n generalizing m n
    · rw [abs_sub_comm]
      exact this n hn m hm (le_of_not_ge hmn)
    have hle1 : T₀ - (n : ℝ) ≤ T₀ - (m : ℝ) := by
      have : (m : ℝ) ≤ n := by exact_mod_cast hmn
      linarith
    have hle2 : T₀ - (m : ℝ) ≤ T₀ := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hcb := hφ_cauchy (T₀ - n) (T₀ - m) hle1 hle2
    have hexp_le : Real.exp (T₀ - (m : ℝ)) ≤ Real.exp (T₀ - (N : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have : (N : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    calc |φ (T₀ - m) - φ (T₀ - n)| ≤ K * Real.exp (T₀ - (m : ℝ)) := hcb
      _ ≤ K * Real.exp (T₀ - (N : ℝ)) := by gcongr
      _ < ε := hN
  obtain ⟨c₀, hc₀_seq⟩ := cauchySeq_tendsto_of_complete hcauchySeq
  have hc₀_lim : Tendsto φ atBot (𝓝 c₀) := by
    rw [Metric.tendsto_nhds] at hc₀_seq ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hc₀_seq (ε / 2) (by positivity))
    obtain ⟨N₂, hN₂⟩ : ∃ N₂ : ℕ, K * Real.exp (T₀ - N₂) < ε / 2 := by
      have hlim : Tendsto (fun n : ℕ => K * Real.exp (T₀ - (n : ℝ))) atTop (𝓝 0) := by
        have hsub : Tendsto (fun n : ℕ => T₀ - (n : ℝ)) atTop atBot := by
          rw [tendsto_atBot]
          intro b
          rw [eventually_atTop]
          obtain ⟨N, hN⟩ := exists_nat_gt (T₀ - b)
          refine ⟨N, fun n hn => ?_⟩
          have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        simpa using (Real.tendsto_exp_atBot.comp hsub).const_mul K
      exact (hlim.eventually (Iio_mem_nhds (by positivity))).exists
    let N := max N₁ N₂
    rw [eventually_atBot]
    refine ⟨T₀ - N, fun t ht => ?_⟩
    rw [Real.dist_eq]
    have hTN : T₀ - (N : ℝ) ≤ T₀ := by linarith [Nat.cast_nonneg (α := ℝ) N]
    have h1 := hφ_cauchy t (T₀ - N) ht hTN
    have h2 : K * Real.exp (T₀ - (N : ℝ)) < ε / 2 := by
      have hle : T₀ - (N : ℝ) ≤ T₀ - (N₂ : ℝ) := by
        have : (N₂ : ℝ) ≤ N := by exact_mod_cast le_max_right N₁ N₂
        linarith
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) hK.le) hN₂
    have h3 : |φ (T₀ - N) - c₀| < ε / 2 := by
      simpa [Real.dist_eq] using hN₁ N (le_max_left N₁ N₂)
    calc |φ t - c₀| = |(φ t - φ (T₀ - N)) + (φ (T₀ - N) - c₀)| := by ring_nf
      _ ≤ |φ t - φ (T₀ - N)| + |φ (T₀ - N) - c₀| := abs_add_le _ _
      _ = |φ (T₀ - N) - φ t| + |φ (T₀ - N) - c₀| := by rw [abs_sub_comm]
      _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt h1 h2) h3
      _ = ε := by ring
  have hc₀_diff : ∀ t ≤ T₀, |φ t - c₀| ≤ K * Real.exp t := by
    intro t ht
    have hlim : Tendsto (fun s => |φ t - φ s|) atBot (𝓝 |φ t - c₀|) :=
      (continuous_abs.comp (continuous_const.sub continuous_id)).tendsto c₀ |>.comp hc₀_lim
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_le_atBot t] with s hs
    exact hφ_cauchy s t hs ht
  have hc₀_pos : 0 < c₀ := by
    have hc₀_nonneg : 0 ≤ c₀ := ge_of_tendsto hc₀_lim
      (Eventually.of_forall fun t => mul_nonneg (Real.exp_pos _).le (hu_pos t).le)
    by_contra hc0
    have hc0_eq : c₀ = 0 := le_antisymm (not_lt.mp hc0) hc₀_nonneg
    have h_upper : ∀ t ≤ T₀, u t ≤ K * Real.exp (3 * t) := by
      intro t ht
      have h1 := hc₀_diff t ht
      rw [hc0_eq, sub_zero, abs_of_pos (mul_pos (Real.exp_pos _) (hu_pos t))] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (2 * t)).le
      have he1 : Real.exp (2 * t) * (Real.exp (-2 * t) * u t) = u t := by
        rw [← mul_assoc, ← Real.exp_add]
        simp
      have he2 : Real.exp (2 * t) * (K * Real.exp t) = K * Real.exp (3 * t) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring
      rwa [he1, he2] at hmul
    have h_lower : ∀ t ≤ T₀, u T₀ * Real.exp ((5 / 2 : ℝ) * (t - T₀)) ≤ u t := by
      intro t ht
      let g := fun s => Real.exp (-(5 / 2 : ℝ) * s) * u s
      have hg_der : ∀ s ≤ T₀, HasDerivAt g
          (Real.exp (-(5 / 2 : ℝ) * s) * (wlin s - (1 / 2 : ℝ) * u s - u s * (u s + v s))) s := by
        intro s _
        obtain ⟨hdu, _⟩ := hasDerivAt_bryant_u_v hγ s
        have hexp : HasDerivAt (fun r => Real.exp (-(5 / 2 : ℝ) * r))
            (Real.exp (-(5 / 2 : ℝ) * s) * (-(5 / 2 : ℝ))) s := by
          simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-(5 / 2 : ℝ))).exp
        have h := hexp.mul hdu
        refine h.congr_deriv ?_
        dsimp only [wlin, u, v]
        ring
      have hg_anti : AntitoneOn g (Iic T₀) := by
        refine antitoneOn_of_deriv_nonpos (convex_Iic T₀)
          (fun s hs => (hg_der s hs).continuousAt.continuousWithinAt)
          (fun s hs =>
            (hg_der s (interior_subset (s := Iic T₀) hs)).differentiableAt.differentiableWithinAt)
          ?_
        intro s hs
        have hs' : s ≤ T₀ := interior_subset (s := Iic T₀) hs
        rw [(hg_der s hs').deriv]
        have hw_lt := (hT₀ s hs').2.2
        have hup := (hu_pos s).le
        have hvp : 0 ≤ v s := (sub_pos.mpr (bryantRegion_gt_two (hR s))).le
        have hfac : wlin s - (1 / 2 : ℝ) * u s - u s * (u s + v s) ≤ 0 := by nlinarith
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hfac
      have hle := hg_anti ht le_rfl ht
      dsimp only [g] at hle
      have heq : Real.exp ((5 / 2 : ℝ) * (t - T₀)) =
          Real.exp (-(5 / 2 : ℝ) * T₀) / Real.exp (-(5 / 2 : ℝ) * t) := by
        rw [← Real.exp_sub]; congr 1; ring
      rw [heq, mul_div_assoc', div_le_iff₀ (Real.exp_pos _)]
      linarith [hle]
    let B := u T₀ * Real.exp (-(5 / 2 : ℝ) * T₀)
    have hB : 0 < B := mul_pos (hu_pos T₀) (Real.exp_pos _)
    have hbot : ∀ t ≤ T₀, B ≤ K * Real.exp ((1 / 2 : ℝ) * t) := by
      intro t ht
      have h1 := h_lower t ht
      have h2 := h_upper t ht
      have h3 : B * Real.exp ((5 / 2 : ℝ) * t) ≤ K * Real.exp (3 * t) := by
        have he : u T₀ * Real.exp ((5 / 2 : ℝ) * (t - T₀)) = B * Real.exp ((5 / 2 : ℝ) * t) := by
          dsimp only [B]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        linarith
      have he3 : Real.exp (3 * t) = Real.exp ((5 / 2 : ℝ) * t) * Real.exp ((1 / 2 : ℝ) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [he3] at h3
      nlinarith [Real.exp_pos ((5 / 2 : ℝ) * t)]
    have hlim_zero : Tendsto (fun t : ℝ => K * Real.exp ((1 / 2 : ℝ) * t)) atBot (𝓝 0) := by
      have hhalf : Tendsto (fun t : ℝ => (1 / 2 : ℝ) * t) atBot atBot :=
        tendsto_const_mul_atBot_of_pos (by norm_num) |>.mpr tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp hhalf).const_mul K
    have hB_le : B ≤ 0 := by
      refine ge_of_tendsto hlim_zero ?_
      filter_upwards [eventually_le_atBot T₀] with t ht
      exact hbot t ht
    linarith
  let C₂ := max ((3 / 4 : ℝ) * A₀ ^ 2) K
  have hC₂ : 0 < C₂ := lt_of_lt_of_le hK (le_max_right _ _)
  refine ⟨c₀, hc₀_pos, T₀, C₂, hC₂, hc₀_lim, fun t ht => ?_⟩
  refine ⟨(hT₀ t ht).1, (hT₀ t ht).2.1, (hT₀ t ht).2.2, ?_, ?_⟩
  · exact (hwlin_bound t ht).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · exact (hc₀_diff t ht).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

/-- **Uniqueness of the unstable separatrix up to time translation.**
Any two global integral curves of `bryantVF` staying in `bryantRegion` differ by a constant time
shift. -/
theorem exists_shift_eq_of_mem_bryantRegion {γ₁ γ₂ : ℝ → State}
    (hγ₁ : IsIntegralCurve γ₁ (fun _ => bryantVF))
    (hR₁ : ∀ t, γ₁ t ∈ bryantRegion)
    (hγ₂ : IsIntegralCurve γ₂ (fun _ => bryantVF))
    (hR₂ : ∀ t, γ₂ t ∈ bryantRegion) :
    ∃ τ : ℝ, ∀ t : ℝ, γ₁ t = γ₂ (t + τ) := by
  obtain ⟨c₁, hc₁, T₁, C₁, hC₁, hlim₁, hbd₁⟩ := bryant_trajectory_asymptotics hγ₁ hR₁
  obtain ⟨c₂, hc₂, T₂, C₂, hC₂, hlim₂, hbd₂⟩ := bryant_trajectory_asymptotics hγ₂ hR₂
  let τ : ℝ := (1 / 2 : ℝ) * Real.log (c₁ / c₂)
  let η : ℝ → State := fun t => γ₂ (t + τ)
  have hη : IsIntegralCurve η (fun _ => bryantVF) := by
    intro t
    have h := (hγ₂ (t + τ)).comp_add_const t τ
    simpa [η, Function.comp_def] using h
  have hRη : ∀ t, η t ∈ bryantRegion := fun t => hR₂ (t + τ)
  have hexp2τ : Real.exp (2 * τ) = c₁ / c₂ := by
    dsimp [τ]
    rw [show 2 * ((1 / 2 : ℝ) * Real.log (c₁ / c₂)) = Real.log (c₁ / c₂) by ring,
      Real.exp_log (div_pos hc₁ hc₂)]
  have hlim_η : Tendsto (fun t => Real.exp (-2 * t) * (1 - (η t).1)) atBot (𝓝 c₁) := by
    have hsub : Tendsto (fun t : ℝ => t + τ) atBot atBot :=
      tendsto_id.atBot_add tendsto_const_nhds
    have h1 := hlim₂.comp hsub
    have h2 : (fun t => Real.exp (-2 * t) * (1 - (η t).1)) =
        fun t => (c₁ / c₂) * (Real.exp (-2 * (t + τ)) * (1 - (γ₂ (t + τ)).1)) := by
      funext t
      rw [← hexp2τ]
      have hadd : Real.exp (-2 * t) = Real.exp (2 * τ) * Real.exp (-2 * (t + τ)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hadd, mul_assoc]
    rw [h2]
    simpa [div_mul_cancel₀ c₁ hc₂.ne'] using h1.const_mul (c₁ / c₂)
  let u₁ := fun t => 1 - (γ₁ t).1
  let v₁ := fun t => (γ₁ t).2 - 2
  let w₁ := fun t => v₁ t - 2 * u₁ t
  let u₂ := fun t => 1 - (η t).1
  let v₂ := fun t => (η t).2 - 2
  let w₂ := fun t => v₂ t - 2 * u₂ t
  let Δu := fun t => u₁ t - u₂ t
  let Δw := fun t => w₁ t - w₂ t
  let Tstar := min T₁ (T₂ - τ)
  let C_diff := max C₁ (max ((c₁ / c₂) * C₂ * Real.exp τ) (C₂ * Real.exp (3 * τ)))
  have hC_diff : 0 < C_diff := lt_of_lt_of_le hC₁ (le_max_left _ _)
  let C_u := c₁ + C_diff * Real.exp Tstar
  have hC_u : 0 < C_u := by positivity
  have hbounds : ∀ t ≤ Tstar,
      0 < u₁ t ∧ u₁ t ≤ C_u * Real.exp (2 * t) ∧ 0 < v₁ t ∧ v₁ t < 3 * u₁ t ∧
      0 < u₂ t ∧ u₂ t ≤ C_u * Real.exp (2 * t) ∧ 0 < v₂ t ∧ v₂ t < 3 * u₂ t ∧
      |Real.exp (-2 * t) * Δu t| ≤ 2 * C_diff * Real.exp t ∧
      |Δw t| ≤ 2 * C_diff * Real.exp (3 * t) := by
    intro t ht
    have ht₁ : t ≤ T₁ := ht.trans (min_le_left _ _)
    have ht₂ : t + τ ≤ T₂ := by linarith [ht.trans (min_le_right _ _)]
    have hb₁ := hbd₁ t ht₁
    have hb₂ := hbd₂ (t + τ) ht₂
    have hu₁p : 0 < u₁ t := sub_pos.mpr (hR₁ t).2.1
    have hv₁p : 0 < v₁ t := sub_pos.mpr (bryantRegion_gt_two (hR₁ t))
    have hu₂p : 0 < u₂ t := sub_pos.mpr (hRη t).2.1
    have hv₂p : 0 < v₂ t := sub_pos.mpr (bryantRegion_gt_two (hRη t))
    have hdiff₁ : |Real.exp (-2 * t) * u₁ t - c₁| ≤ C_diff * Real.exp t :=
      hb₁.2.2.2.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    have hdiff₂ : |Real.exp (-2 * t) * u₂ t - c₁| ≤ C_diff * Real.exp t := by
      have heq : Real.exp (-2 * t) * u₂ t - c₁ =
          (c₁ / c₂) * (Real.exp (-2 * (t + τ)) * (1 - (γ₂ (t + τ)).1) - c₂) := by
        have hadd : Real.exp (-2 * t) = Real.exp (2 * τ) * Real.exp (-2 * (t + τ)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hadd, hexp2τ]
        dsimp only [u₂, η]
        field_simp [hc₂.ne']
      rw [heq, abs_mul, abs_of_pos (div_pos hc₁ hc₂)]
      have hexp_t : Real.exp (t + τ) = Real.exp τ * Real.exp t := by
        rw [Real.exp_add, mul_comm]
      calc (c₁ / c₂) * |Real.exp (-2 * (t + τ)) * (1 - (γ₂ (t + τ)).1) - c₂|
          ≤ (c₁ / c₂) * (C₂ * Real.exp (t + τ)) := by gcongr; exact hb₂.2.2.2.2
        _ = ((c₁ / c₂) * C₂ * Real.exp τ) * Real.exp t := by rw [hexp_t]; ring
        _ ≤ C_diff * Real.exp t := by
            gcongr
            exact (le_max_left _ _).trans (le_max_right _ _)
    have hu₁_le : u₁ t ≤ C_u * Real.exp (2 * t) := by
      have h1 := (abs_le.mp hdiff₁).2
      have h2 : Real.exp (-2 * t) * u₁ t ≤ c₁ + C_diff * Real.exp Tstar := by
        have hexp : Real.exp t ≤ Real.exp Tstar := Real.exp_le_exp.mpr ht
        linarith [mul_le_mul_of_nonneg_left hexp hC_diff.le]
      have hmul := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (2 * t)).le
      have he : Real.exp (2 * t) * (Real.exp (-2 * t) * u₁ t) = u₁ t := by
        rw [← mul_assoc, ← Real.exp_add]; simp
      rwa [he, mul_comm (Real.exp (2 * t)) C_u] at hmul
    have hu₂_le : u₂ t ≤ C_u * Real.exp (2 * t) := by
      have h1 := (abs_le.mp hdiff₂).2
      have h2 : Real.exp (-2 * t) * u₂ t ≤ c₁ + C_diff * Real.exp Tstar := by
        have hexp : Real.exp t ≤ Real.exp Tstar := Real.exp_le_exp.mpr ht
        linarith [mul_le_mul_of_nonneg_left hexp hC_diff.le]
      have hmul := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (2 * t)).le
      have he : Real.exp (2 * t) * (Real.exp (-2 * t) * u₂ t) = u₂ t := by
        rw [← mul_assoc, ← Real.exp_add]; simp
      rwa [he, mul_comm (Real.exp (2 * t)) C_u] at hmul
    have hΔu : |Real.exp (-2 * t) * Δu t| ≤ 2 * C_diff * Real.exp t := by
      have heq : Real.exp (-2 * t) * Δu t =
          (Real.exp (-2 * t) * u₁ t - c₁) - (Real.exp (-2 * t) * u₂ t - c₁) := by
        dsimp only [Δu]; ring
      rw [heq]
      calc |(Real.exp (-2 * t) * u₁ t - c₁) - (Real.exp (-2 * t) * u₂ t - c₁)|
          ≤ |Real.exp (-2 * t) * u₁ t - c₁| + |Real.exp (-2 * t) * u₂ t - c₁| := abs_sub _ _
        _ ≤ C_diff * Real.exp t + C_diff * Real.exp t := add_le_add hdiff₁ hdiff₂
        _ = 2 * C_diff * Real.exp t := by ring
    have hw₁p : 0 < w₁ t := by
      convert (strictMono_exp_wlin hγ₁ hR₁).2 t using 1
      dsimp only [w₁, u₁, v₁]; ring
    have hw₂p : 0 < w₂ t := by
      convert (strictMono_exp_wlin hη hRη).2 t using 1
      dsimp only [w₂, u₂, v₂]; ring
    have hw₁_le : w₁ t ≤ C_diff * Real.exp (3 * t) := by
      have h1 : w₁ t = (γ₁ t).2 + 2 * (γ₁ t).1 - 4 := by dsimp [w₁, u₁, v₁]; ring
      rw [h1]
      exact hb₁.2.2.2.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    have hw₂_le : w₂ t ≤ C_diff * Real.exp (3 * t) := by
      have h1 : w₂ t = (γ₂ (t + τ)).2 + 2 * (γ₂ (t + τ)).1 - 4 := by dsimp [w₂, u₂, v₂, η]; ring
      rw [h1]
      have hexp3 : Real.exp (3 * (t + τ)) = Real.exp (3 * τ) * Real.exp (3 * t) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (γ₂ (t + τ)).2 + 2 * (γ₂ (t + τ)).1 - 4
          ≤ C₂ * Real.exp (3 * (t + τ)) := hb₂.2.2.2.1
        _ = (C₂ * Real.exp (3 * τ)) * Real.exp (3 * t) := by rw [hexp3]; ring
        _ ≤ C_diff * Real.exp (3 * t) := by
            gcongr
            exact (le_max_right _ _).trans (le_max_right _ _)
    have hΔw : |Δw t| ≤ 2 * C_diff * Real.exp (3 * t) := by
      dsimp only [Δw]
      calc |w₁ t - w₂ t| ≤ |w₁ t| + |w₂ t| := abs_sub _ _
        _ = w₁ t + w₂ t := by rw [abs_of_pos hw₁p, abs_of_pos hw₂p]
        _ ≤ 2 * C_diff * Real.exp (3 * t) := by linarith
    exact ⟨hu₁p, hu₁_le, hv₁p, hb₁.2.1, hu₂p, hu₂_le, hv₂p, hb₂.2.1, hΔu, hΔw⟩
  let D : ℝ → ℝ := fun t => |Δu t| + |Δw t|
  let S : ℝ → Set ℝ := fun t => { x | ∃ s ≤ t, x = Real.exp (-2 * s) * D s }
  have hS_bdd : ∀ t ≤ Tstar, BddAbove (S t) := by
    intro t ht
    refine ⟨4 * C_diff * Real.exp t, ?_⟩
    rintro x ⟨s, hs, rfl⟩
    have hbs := hbounds s (hs.trans ht)
    have h1 : |Real.exp (-2 * s) * Δu s| = Real.exp (-2 * s) * |Δu s| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h2 : Real.exp (-2 * s) * |Δw s| ≤ 2 * C_diff * Real.exp s := by
      have hmul := mul_le_mul_of_nonneg_left hbs.2.2.2.2.2.2.2.2.2 (Real.exp_pos (-2 * s)).le
      have he : Real.exp (-2 * s) * (2 * C_diff * Real.exp (3 * s)) = 2 * C_diff * Real.exp s := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      rwa [he] at hmul
    have h3 : Real.exp (-2 * s) * D s ≤ 4 * C_diff * Real.exp s := by
      dsimp only [D]
      rw [mul_add]
      linarith [h1, hbs.2.2.2.2.2.2.2.2.1, h2]
    calc Real.exp (-2 * s) * D s ≤ 4 * C_diff * Real.exp s := h3
      _ ≤ 4 * C_diff * Real.exp t := by gcongr
  let M : ℝ → ℝ := fun t => sSup (S t)
  have hM_nonneg : ∀ t, 0 ≤ M t := fun t => by
    apply Real.sSup_nonneg
    rintro x ⟨s, _, rfl⟩
    exact mul_nonneg (Real.exp_pos _).le (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have hle_M : ∀ s t, s ≤ t → t ≤ Tstar → Real.exp (-2 * s) * D s ≤ M t := fun s t hs ht =>
    le_csSup (hS_bdd t ht) ⟨s, hs, rfl⟩
  have hcontraction : ∀ t ≤ Tstar, M t ≤ 12 * C_u * Real.exp (2 * t) * M t := by
    intro t ht
    have hΔw_der : ∀ r, HasDerivAt (fun s => Real.exp s * Δw s)
        (Real.exp r * (u₁ r * v₁ r - u₂ r * v₂ r)) r := by
      intro r
      obtain ⟨hdu₁, hdv₁⟩ := hasDerivAt_bryant_u_v hγ₁ r
      obtain ⟨hdu₂, hdv₂⟩ := hasDerivAt_bryant_u_v hη r
      have hw₁d : HasDerivAt w₁ (-w₁ r + u₁ r * v₁ r) r := by
        refine (hdv₁.sub (hdu₁.const_mul 2)).congr_deriv ?_
        dsimp only [w₁, u₁, v₁]; ring
      have hw₂d : HasDerivAt w₂ (-w₂ r + u₂ r * v₂ r) r := by
        refine (hdv₂.sub (hdu₂.const_mul 2)).congr_deriv ?_
        dsimp only [w₂, u₂, v₂]; ring
      have h := (Real.hasDerivAt_exp r).mul (hw₁d.sub hw₂d)
      refine h.congr_deriv ?_
      dsimp only [Pi.sub_apply]
      ring
    have hΔu_der : ∀ r, HasDerivAt (fun s => Real.exp (-2 * s) * Δu s)
        (Real.exp (-2 * r) * (Δw r - (u₁ r ^ 2 - u₂ r ^ 2) - (u₁ r * v₁ r - u₂ r * v₂ r))) r := by
      intro r
      obtain ⟨hdu₁, _⟩ := hasDerivAt_bryant_u_v hγ₁ r
      obtain ⟨hdu₂, _⟩ := hasDerivAt_bryant_u_v hη r
      have hexp : HasDerivAt (fun s => Real.exp (-2 * s)) (Real.exp (-2 * r) * (-2)) r := by
        simpa [mul_comm] using ((hasDerivAt_id' r).const_mul (-2 : ℝ)).exp
      have h := hexp.mul (hdu₁.sub hdu₂)
      refine h.congr_deriv ?_
      dsimp only [Δu, Δw, w₁, w₂, u₁, v₁, u₂, v₂, η, Pi.sub_apply]
      ring
    have hΔw_bd : ∀ s ≤ t, |Δw s| ≤ 3 * C_u * Real.exp (4 * s) * M t := by
      intro s hs
      have hst : s ≤ Tstar := hs.trans ht
      have hder_bd : ∀ r ≤ s, |deriv (fun z => Real.exp z * Δw z) r| ≤
          15 * C_u * Real.exp (5 * r) * M t := by
        intro r hr
        have hrt : r ≤ Tstar := hr.trans hst
        have hbr := hbounds r hrt
        rw [(hΔw_der r).deriv, abs_mul, abs_of_pos (Real.exp_pos _)]
        have heq : u₁ r * v₁ r - u₂ r * v₂ r =
            Δu r * v₁ r + u₂ r * (2 * Δu r + Δw r) := by
          dsimp only [Δu, Δw, w₁, w₂]; ring
        have huv_bd : |u₁ r * v₁ r - u₂ r * v₂ r| ≤ 5 * C_u * Real.exp (2 * r) * D r := by
          rw [heq]
          have hv1 : |v₁ r| ≤ 3 * C_u * Real.exp (2 * r) := by
            rw [abs_of_pos hbr.2.2.1]
            linarith [hbr.2.2.2.1, hbr.2.1]
          have hu2 : |u₂ r| ≤ C_u * Real.exp (2 * r) := by
            rw [abs_of_pos hbr.2.2.2.2.1]
            exact hbr.2.2.2.2.2.1
          calc |Δu r * v₁ r + u₂ r * (2 * Δu r + Δw r)|
              ≤ |Δu r| * |v₁ r| + |u₂ r| * (2 * |Δu r| + |Δw r|) := by
                calc _ ≤ |Δu r * v₁ r| + |u₂ r * (2 * Δu r + Δw r)| := abs_add_le _ _
                  _ = |Δu r| * |v₁ r| + |u₂ r| * |2 * Δu r + Δw r| := by rw [abs_mul, abs_mul]
                  _ ≤ |Δu r| * |v₁ r| + |u₂ r| * (2 * |Δu r| + |Δw r|) := by
                    gcongr
                    calc |2 * Δu r + Δw r| ≤ |2 * Δu r| + |Δw r| := abs_add_le _ _
                      _ = 2 * |Δu r| + |Δw r| := by rw [abs_mul, abs_of_pos (by norm_num)]
            _ ≤ |Δu r| * (3 * C_u * Real.exp (2 * r)) +
                  (C_u * Real.exp (2 * r)) * (2 * |Δu r| + |Δw r|) := by gcongr
            _ ≤ 5 * C_u * Real.exp (2 * r) * (|Δu r| + |Δw r|) := by
                nlinarith [Real.exp_pos (2 * r), abs_nonneg (Δu r), abs_nonneg (Δw r)]
        have hDr : D r ≤ Real.exp (2 * r) * M t := by
          have := hle_M r t (hr.trans hs) ht
          have hmul := mul_le_mul_of_nonneg_left this (Real.exp_pos (2 * r)).le
          have he : Real.exp (2 * r) * (Real.exp (-2 * r) * D r) = D r := by
            rw [← mul_assoc, ← Real.exp_add]; simp
          rwa [he] at hmul
        have hexp5 : Real.exp r * (Real.exp (2 * r) * Real.exp (2 * r)) = Real.exp (5 * r) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc Real.exp r * |u₁ r * v₁ r - u₂ r * v₂ r|
            ≤ Real.exp r * (5 * C_u * Real.exp (2 * r) * (Real.exp (2 * r) * M t)) := by
              gcongr
              exact huv_bd.trans (mul_le_mul_of_nonneg_left hDr (by positivity))
          _ = 5 * C_u * Real.exp (5 * r) * M t := by rw [← hexp5]; ring
          _ ≤ 15 * C_u * Real.exp (5 * r) * M t := by
              have h0 : 0 ≤ C_u * Real.exp (5 * r) * M t :=
                mul_nonneg (mul_nonneg hC_u.le (Real.exp_pos _).le) (hM_nonneg t)
              linarith
      have hftc : ∀ a ≤ s, |Real.exp s * Δw s - Real.exp a * Δw a| ≤
          3 * C_u * Real.exp (5 * s) * M t := by
        intro a has
        have hcont : ContinuousOn (fun z => Real.exp z * Δw z) (Icc a s) :=
          fun z _ => (hΔw_der z).continuousAt.continuousWithinAt
        have hint : IntervalIntegrable (deriv (fun z => Real.exp z * Δw z)) volume a s := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le has]
          refine IntegrableOn.mono_set (ContinuousOn.integrableOn_Icc ?_) Ioc_subset_Icc_self
          have hcon : Continuous (fun r => Real.exp r * (u₁ r * v₁ r - u₂ r * v₂ r)) := by
            have hγ₁c : Continuous γ₁ :=
              continuous_iff_continuousAt.mpr fun r => (hγ₁ r).continuousAt
            have hηc : Continuous η := continuous_iff_continuousAt.mpr fun r => (hη r).continuousAt
            have hu₁c : Continuous u₁ := continuous_const.sub (continuous_fst.comp hγ₁c)
            have hv₁c : Continuous v₁ := (continuous_snd.comp hγ₁c).sub continuous_const
            have hu₂c : Continuous u₂ := continuous_const.sub (continuous_fst.comp hηc)
            have hv₂c : Continuous v₂ := (continuous_snd.comp hηc).sub continuous_const
            exact Real.continuous_exp.mul ((hu₁c.mul hv₁c).sub (hu₂c.mul hv₂c))
          exact hcon.continuousOn.congr (fun r _ => (hΔw_der r).deriv)
        have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le has hcont
          (fun z _ => (hΔw_der z).deriv ▸ (hΔw_der z)) hint
        rw [← hi]
        have habs : |∫ z in a..s, deriv (fun z => Real.exp z * Δw z) z| ≤
            ∫ z in a..s, |deriv (fun z => Real.exp z * Δw z) z| :=
          intervalIntegral.abs_integral_le_integral_abs has
        have hmono : ∫ z in a..s, |deriv (fun z => Real.exp z * Δw z) z| ≤
            ∫ z in a..s, 15 * C_u * Real.exp (5 * z) * M t := by
          refine intervalIntegral.integral_mono_on has hint.abs ?_ fun z hz => hder_bd z hz.2
          exact ((continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))).mul continuous_const).intervalIntegrable a s
        have hint_exp : ∫ z in a..s, 15 * C_u * Real.exp (5 * z) * M t =
            3 * C_u * M t * (Real.exp (5 * s) - Real.exp (5 * a)) := by
          have h1 : (fun z : ℝ => 15 * C_u * Real.exp (5 * z) * M t) =
              fun z => (3 * C_u * M t) * (5 * Real.exp (5 * z)) := by
            funext z; ring
          rw [h1, intervalIntegral.integral_const_mul]
          have hftc2 : ∫ z in a..s, (5 * Real.exp (5 * z)) =
              Real.exp (5 * s) - Real.exp (5 * a) := by
            refine intervalIntegral.integral_eq_sub_of_hasDerivAt
              (f := fun z : ℝ => Real.exp (5 * z)) (fun z _ => ?_) ?_
            · simpa [mul_comm] using ((hasDerivAt_id' z).const_mul (5 : ℝ)).exp
            · exact (continuous_const.mul (Real.continuous_exp.comp
                (continuous_const.mul continuous_id))).intervalIntegrable a s
          rw [hftc2]
        have hpos_a : 0 ≤ 3 * C_u * M t * Real.exp (5 * a) :=
          mul_nonneg (mul_nonneg (by positivity) (hM_nonneg t)) (Real.exp_pos _).le
        linarith [habs, hmono, hint_exp, hpos_a]
      have hlim_ew : Tendsto (fun a => |Real.exp s * Δw s - Real.exp a * Δw a|) atBot
          (𝓝 |Real.exp s * Δw s|) := by
        have h0 : Tendsto (fun a => Real.exp a * Δw a) atBot (𝓝 0) := by
          have hw0 : Tendsto Δw atBot (𝓝 0) := by
            refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
              (by
                have h3 : Tendsto (fun r : ℝ => 3 * r) atBot atBot :=
                  tendsto_const_mul_atBot_of_pos (by norm_num) |>.mpr tendsto_id
                simpa using (Real.tendsto_exp_atBot.comp h3).const_mul (2 * C_diff))
              (Eventually.of_forall fun _ => abs_nonneg _) ?_
            filter_upwards [eventually_le_atBot Tstar] with a ha
            exact (hbounds a ha).2.2.2.2.2.2.2.2.2
          simpa using Real.tendsto_exp_atBot.mul hw0
        simpa [Function.comp_def] using (continuous_abs.tendsto (Real.exp s * Δw s - 0)).comp
          ((tendsto_const_nhds (x := Real.exp s * Δw s)).sub h0)
      have hew_s : Real.exp s * |Δw s| ≤ 3 * C_u * Real.exp (5 * s) * M t := by
        rw [← abs_of_pos (Real.exp_pos s), ← abs_mul]
        refine le_of_tendsto hlim_ew ?_
        filter_upwards [eventually_le_atBot s] with a ha
        exact hftc a ha
      have hexp5 : Real.exp (5 * s) = Real.exp s * Real.exp (4 * s) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp5] at hew_s
      nlinarith [Real.exp_pos s]
    have hstep : ∀ s ≤ t, Real.exp (-2 * s) * D s ≤ 12 * C_u * Real.exp (2 * t) * M t := by
      intro s hs
      have hst : s ≤ Tstar := hs.trans ht
      have hΔu_bd : Real.exp (-2 * s) * |Δu s| ≤ 5 * C_u * Real.exp (2 * s) * M t := by
        have hder_bd : ∀ r ≤ s, |deriv (fun z => Real.exp (-2 * z) * Δu z) r| ≤
            10 * C_u * Real.exp (2 * r) * M t := by
          intro r hr
          have hrt : r ≤ Tstar := hr.trans hst
          have hbr := hbounds r hrt
          rw [(hΔu_der r).deriv, abs_mul, abs_of_pos (Real.exp_pos _)]
          have hΔw_r := hΔw_bd r (hr.trans hs)
          have hDr : D r ≤ Real.exp (2 * r) * M t := by
            have := hle_M r t (hr.trans hs) ht
            have hmul := mul_le_mul_of_nonneg_left this (Real.exp_pos (2 * r)).le
            have he : Real.exp (2 * r) * (Real.exp (-2 * r) * D r) = D r := by
              rw [← mul_assoc, ← Real.exp_add]; simp
            rwa [he] at hmul
          have hu1 : u₁ r ≤ C_u * Real.exp (2 * r) := hbr.2.1
          have hu2 : u₂ r ≤ C_u * Real.exp (2 * r) := hbr.2.2.2.2.2.1
          have hu1_sq : |u₁ r ^ 2 - u₂ r ^ 2| ≤ 2 * C_u * Real.exp (2 * r) * D r := by
            rw [show u₁ r ^ 2 - u₂ r ^ 2 = (u₁ r + u₂ r) * Δu r by dsimp [Δu]; ring, abs_mul]
            have hsum : |u₁ r + u₂ r| ≤ 2 * C_u * Real.exp (2 * r) := by
              rw [abs_of_pos (add_pos hbr.1 hbr.2.2.2.2.1)]
              linarith
            have hDu : |Δu r| ≤ D r := le_add_of_nonneg_right (abs_nonneg _)
            calc |u₁ r + u₂ r| * |Δu r| ≤ (2 * C_u * Real.exp (2 * r)) * D r :=
                mul_le_mul hsum hDu (abs_nonneg _) (by positivity)
              _ = 2 * C_u * Real.exp (2 * r) * D r := by ring
          have huv_bd : |u₁ r * v₁ r - u₂ r * v₂ r| ≤ 5 * C_u * Real.exp (2 * r) * D r := by
            have heq : u₁ r * v₁ r - u₂ r * v₂ r =
                Δu r * v₁ r + u₂ r * (2 * Δu r + Δw r) := by
              dsimp only [Δu, Δw, w₁, w₂]; ring
            rw [heq]
            have hv1 : |v₁ r| ≤ 3 * C_u * Real.exp (2 * r) := by
              rw [abs_of_pos hbr.2.2.1]
              linarith [hbr.2.2.2.1, hbr.2.1]
            have hu2' : |u₂ r| ≤ C_u * Real.exp (2 * r) := by
              rw [abs_of_pos hbr.2.2.2.2.1]; exact hu2
            calc |Δu r * v₁ r + u₂ r * (2 * Δu r + Δw r)|
                ≤ |Δu r| * |v₁ r| + |u₂ r| * (2 * |Δu r| + |Δw r|) := by
                  calc _ ≤ |Δu r * v₁ r| + |u₂ r * (2 * Δu r + Δw r)| := abs_add_le _ _
                    _ = |Δu r| * |v₁ r| + |u₂ r| * |2 * Δu r + Δw r| := by rw [abs_mul, abs_mul]
                    _ ≤ |Δu r| * |v₁ r| + |u₂ r| * (2 * |Δu r| + |Δw r|) := by
                      gcongr
                      calc |2 * Δu r + Δw r| ≤ |2 * Δu r| + |Δw r| := abs_add_le _ _
                        _ = 2 * |Δu r| + |Δw r| := by rw [abs_mul, abs_of_pos (by norm_num)]
              _ ≤ |Δu r| * (3 * C_u * Real.exp (2 * r)) +
                    (C_u * Real.exp (2 * r)) * (2 * |Δu r| + |Δw r|) := by gcongr
              _ ≤ 5 * C_u * Real.exp (2 * r) * D r := by
                  dsimp only [D]
                  nlinarith [Real.exp_pos (2 * r), abs_nonneg (Δu r), abs_nonneg (Δw r)]
          have hsum_err : |Δw r - (u₁ r ^ 2 - u₂ r ^ 2) - (u₁ r * v₁ r - u₂ r * v₂ r)| ≤
              10 * C_u * Real.exp (4 * r) * M t := by
            have hexp4 : Real.exp (4 * r) = Real.exp (2 * r) * Real.exp (2 * r) := by
              rw [← Real.exp_add]; congr 1; ring
            calc |Δw r - (u₁ r ^ 2 - u₂ r ^ 2) - (u₁ r * v₁ r - u₂ r * v₂ r)|
                ≤ |Δw r| + |u₁ r ^ 2 - u₂ r ^ 2| + |u₁ r * v₁ r - u₂ r * v₂ r| := by
                  calc _ ≤ |Δw r - (u₁ r ^ 2 - u₂ r ^ 2)| + |u₁ r * v₁ r - u₂ r * v₂ r| :=
                        abs_sub _ _
                    _ ≤ |Δw r| + |u₁ r ^ 2 - u₂ r ^ 2| + |u₁ r * v₁ r - u₂ r * v₂ r| := by
                        gcongr; exact abs_sub _ _
              _ ≤ 3 * C_u * Real.exp (4 * r) * M t +
                    2 * C_u * Real.exp (2 * r) * (Real.exp (2 * r) * M t) +
                    5 * C_u * Real.exp (2 * r) * (Real.exp (2 * r) * M t) := by
                  exact add_le_add (add_le_add hΔw_r
                    (hu1_sq.trans (mul_le_mul_of_nonneg_left hDr (by positivity))))
                    (huv_bd.trans (mul_le_mul_of_nonneg_left hDr (by positivity)))
              _ = 10 * C_u * Real.exp (4 * r) * M t := by rw [hexp4]; ring
          have hexp2 : Real.exp (-2 * r) * Real.exp (4 * r) = Real.exp (2 * r) := by
            rw [← Real.exp_add]; congr 1; ring
          calc Real.exp (-2 * r) * |Δw r - (u₁ r ^ 2 - u₂ r ^ 2) - (u₁ r * v₁ r - u₂ r * v₂ r)|
              ≤ Real.exp (-2 * r) * (10 * C_u * Real.exp (4 * r) * M t) := by gcongr
            _ = 10 * C_u * (Real.exp (-2 * r) * Real.exp (4 * r)) * M t := by ring
            _ = 10 * C_u * Real.exp (2 * r) * M t := by rw [hexp2]
        have hftc : ∀ a ≤ s, |Real.exp (-2 * s) * Δu s - Real.exp (-2 * a) * Δu a| ≤
            5 * C_u * Real.exp (2 * s) * M t := by
          intro a has
          have hcont : ContinuousOn (fun z => Real.exp (-2 * z) * Δu z) (Icc a s) :=
            fun z _ => (hΔu_der z).continuousAt.continuousWithinAt
          have hint :
              IntervalIntegrable (deriv (fun z => Real.exp (-2 * z) * Δu z)) volume a s := by
            rw [intervalIntegrable_iff_integrableOn_Ioc_of_le has]
            refine IntegrableOn.mono_set (ContinuousOn.integrableOn_Icc ?_) Ioc_subset_Icc_self
            have hcon : Continuous (fun r => Real.exp (-2 * r) *
                (Δw r - (u₁ r ^ 2 - u₂ r ^ 2) - (u₁ r * v₁ r - u₂ r * v₂ r))) := by
              have hγ₁c : Continuous γ₁ :=
                continuous_iff_continuousAt.mpr fun r => (hγ₁ r).continuousAt
              have hηc : Continuous η :=
                continuous_iff_continuousAt.mpr fun r => (hη r).continuousAt
              have hu₁c : Continuous u₁ := continuous_const.sub (continuous_fst.comp hγ₁c)
              have hv₁c : Continuous v₁ := (continuous_snd.comp hγ₁c).sub continuous_const
              have hu₂c : Continuous u₂ := continuous_const.sub (continuous_fst.comp hηc)
              have hv₂c : Continuous v₂ := (continuous_snd.comp hηc).sub continuous_const
              have hw₁c : Continuous w₁ := hv₁c.sub (continuous_const.mul hu₁c)
              have hw₂c : Continuous w₂ := hv₂c.sub (continuous_const.mul hu₂c)
              exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
                (((hw₁c.sub hw₂c).sub ((hu₁c.pow 2).sub (hu₂c.pow 2))).sub
                  ((hu₁c.mul hv₁c).sub (hu₂c.mul hv₂c)))
            exact hcon.continuousOn.congr (fun r _ => (hΔu_der r).deriv)
          have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le has hcont
            (fun z _ => (hΔu_der z).deriv ▸ (hΔu_der z)) hint
          rw [← hi]
          have habs : |∫ z in a..s, deriv (fun z => Real.exp (-2 * z) * Δu z) z| ≤
              ∫ z in a..s, |deriv (fun z => Real.exp (-2 * z) * Δu z) z| :=
            intervalIntegral.abs_integral_le_integral_abs has
          have hmono : ∫ z in a..s, |deriv (fun z => Real.exp (-2 * z) * Δu z) z| ≤
              ∫ z in a..s, 10 * C_u * Real.exp (2 * z) * M t := by
            refine intervalIntegral.integral_mono_on has hint.abs ?_ fun z hz => hder_bd z hz.2
            exact ((continuous_const.mul (Real.continuous_exp.comp
              (continuous_const.mul continuous_id))).mul continuous_const).intervalIntegrable a s
          have hint_exp : ∫ z in a..s, 10 * C_u * Real.exp (2 * z) * M t =
              5 * C_u * M t * (Real.exp (2 * s) - Real.exp (2 * a)) := by
            have h1 : (fun z : ℝ => 10 * C_u * Real.exp (2 * z) * M t) =
                fun z => (5 * C_u * M t) * (2 * Real.exp (2 * z)) := by
              funext z; ring
            rw [h1, intervalIntegral.integral_const_mul]
            have hftc2 : ∫ z in a..s, (2 * Real.exp (2 * z)) =
                Real.exp (2 * s) - Real.exp (2 * a) := by
              refine intervalIntegral.integral_eq_sub_of_hasDerivAt
                (f := fun z : ℝ => Real.exp (2 * z)) (fun z _ => ?_) ?_
              · simpa [mul_comm] using ((hasDerivAt_id' z).const_mul (2 : ℝ)).exp
              · exact (continuous_const.mul (Real.continuous_exp.comp
                  (continuous_const.mul continuous_id))).intervalIntegrable a s
            rw [hftc2]
          have hpos_a : 0 ≤ 5 * C_u * M t * Real.exp (2 * a) :=
            mul_nonneg (mul_nonneg (by positivity) (hM_nonneg t)) (Real.exp_pos _).le
          linarith [habs, hmono, hint_exp, hpos_a]
        have hlim_eu : Tendsto (fun a => |Real.exp (-2 * s) * Δu s - Real.exp (-2 * a) * Δu a|)
            atBot (𝓝 |Real.exp (-2 * s) * Δu s|) := by
          have h0 : Tendsto (fun a => Real.exp (-2 * a) * Δu a) atBot (𝓝 0) := by
            refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
              (by simpa using Real.tendsto_exp_atBot.const_mul (2 * C_diff))
              (Eventually.of_forall fun _ => abs_nonneg _) ?_
            filter_upwards [eventually_le_atBot Tstar] with a ha
            exact (hbounds a ha).2.2.2.2.2.2.2.2.1
          simpa [Function.comp_def] using
            (continuous_abs.tendsto (Real.exp (-2 * s) * Δu s - 0)).comp
              ((tendsto_const_nhds (x := Real.exp (-2 * s) * Δu s)).sub h0)
        have heu_s : Real.exp (-2 * s) * |Δu s| ≤ 5 * C_u * Real.exp (2 * s) * M t := by
          rw [← abs_of_pos (Real.exp_pos (-2 * s)), ← abs_mul]
          refine le_of_tendsto hlim_eu ?_
          filter_upwards [eventually_le_atBot s] with a ha
          exact hftc a ha
        exact heu_s
      have hΔw_s := hΔw_bd s hs
      have hΔw_e : Real.exp (-2 * s) * |Δw s| ≤ 3 * C_u * Real.exp (2 * s) * M t := by
        have hmul := mul_le_mul_of_nonneg_left hΔw_s (Real.exp_pos (-2 * s)).le
        have hexp_rw : Real.exp (-2 * s) * (3 * C_u * Real.exp (4 * s) * M t) =
            3 * C_u * (Real.exp (-2 * s) * Real.exp (4 * s)) * M t := by ring
        have hexp_eq : Real.exp (-2 * s) * Real.exp (4 * s) = Real.exp (2 * s) := by
          rw [← Real.exp_add]; congr 1; ring
        rwa [hexp_rw, hexp_eq] at hmul
      have hexp_st : Real.exp (2 * s) ≤ Real.exp (2 * t) := Real.exp_le_exp.mpr (by linarith)
      have hsum_s : Real.exp (-2 * s) * D s ≤ 8 * C_u * Real.exp (2 * s) * M t := by
        dsimp only [D]
        rw [mul_add]
        linarith
      calc Real.exp (-2 * s) * D s ≤ 8 * C_u * Real.exp (2 * s) * M t := hsum_s
        _ ≤ 8 * C_u * Real.exp (2 * t) * M t := by gcongr; exact hM_nonneg t
        _ ≤ 12 * C_u * Real.exp (2 * t) * M t := by
            have h0 : 0 ≤ C_u * Real.exp (2 * t) * M t :=
              mul_nonneg (mul_nonneg hC_u.le (Real.exp_pos _).le) (hM_nonneg t)
            linarith
    exact csSup_le ⟨_, ⟨t, le_rfl, rfl⟩⟩ (by rintro x ⟨s, hs, rfl⟩; exact hstep s hs)
  obtain ⟨t₀, ht₀_le, ht₀_small⟩ : ∃ t₀ ≤ Tstar, 12 * C_u * Real.exp (2 * t₀) ≤ 1 / 2 := by
    have hlim : Tendsto (fun t : ℝ => 12 * C_u * Real.exp (2 * t)) atBot (𝓝 0) := by
      have h2 : Tendsto (fun t : ℝ => 2 * t) atBot atBot :=
        tendsto_const_mul_atBot_of_pos (by norm_num) |>.mpr tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp h2).const_mul (12 * C_u)
    obtain ⟨T', hT'⟩ :=
      eventually_atBot.mp (hlim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    exact ⟨min T' Tstar, min_le_right _ _, hT' _ (min_le_left _ _)⟩
  have hM0 : M t₀ = 0 := by
    have h1 := hcontraction t₀ ht₀_le
    have h2 : 12 * C_u * Real.exp (2 * t₀) * M t₀ ≤ (1 / 2) * M t₀ :=
      mul_le_mul_of_nonneg_right ht₀_small (hM_nonneg t₀)
    linarith [hM_nonneg t₀]
  have hD0 : D t₀ = 0 := by
    have h1 := hle_M t₀ t₀ le_rfl ht₀_le
    rw [hM0] at h1
    have hnonneg : 0 ≤ D t₀ := add_nonneg (abs_nonneg _) (abs_nonneg _)
    nlinarith [Real.exp_pos (-2 * t₀)]
  have heq_t₀ : γ₁ t₀ = η t₀ := by
    have hdu : Δu t₀ = 0 := by
      have : |Δu t₀| ≤ 0 := by dsimp [D] at hD0; linarith [abs_nonneg (Δw t₀)]
      exact abs_nonpos_iff.mp this
    have hdw : Δw t₀ = 0 := by
      have : |Δw t₀| ≤ 0 := by dsimp [D] at hD0; linarith [abs_nonneg (Δu t₀)]
      exact abs_nonpos_iff.mp this
    ext
    · dsimp only [Δu, u₁, u₂] at hdu; linarith
    · dsimp only [Δw, w₁, w₂, v₁, v₂] at hdw; linarith [hdu]
  refine ⟨τ, fun t => ?_⟩
  let a := min t t₀ - 1
  let b := max t t₀ + 1
  have hab : t₀ ∈ Ioo a b := ⟨by dsimp [a]; linarith [min_le_right t t₀],
    by dsimp [b]; linarith [le_max_right t t₀]⟩
  have hcont₁ : ContinuousOn γ₁ (Icc a b) :=
    (continuous_iff_continuousAt.mpr fun s => (hγ₁ s).continuousAt).continuousOn
  have hcont₂ : ContinuousOn η (Icc a b) :=
    (continuous_iff_continuousAt.mpr fun s => (hη s).continuousAt).continuousOn
  let Ymax := max (max ((γ₁ b).2) ((η b).2)) 2 + 1
  let B : Set State := Icc 0 1 ×ˢ Icc 2 Ymax
  have hB_conv : Convex ℝ B := (convex_Icc _ _).prod (convex_Icc _ _)
  have hB_cpt : IsCompact B := isCompact_Icc.prod isCompact_Icc
  obtain ⟨K, hK⟩ := ContDiffOn.exists_lipschitzOnWith contDiff_bryantVF.contDiffOn
    (by norm_num) hB_conv hB_cpt
  have hmem₁ : ∀ s ∈ Ioo a b, γ₁ s ∈ B := by
    intro s hs
    have hRs := hR₁ s
    have hmono := strictMonoOn_snd_of_mem_bryantRegion (t₀ := a) (fun r _ => hγ₁ r)
      (fun r _ => hR₁ r)
    have hys : (γ₁ s).2 ≤ (γ₁ b).2 :=
      (hmono (mem_Ici.mpr hs.1.le) (mem_Ici.mpr (hs.1.le.trans hs.2.le)) hs.2).le
    refine ⟨⟨hRs.1.le, hRs.2.1.le⟩, ⟨(bryantRegion_gt_two hRs).le, ?_⟩⟩
    have hY₁ : (γ₁ b).2 ≤ Ymax := by
      dsimp [Ymax]
      linarith [le_max_left ((γ₁ b).2) ((η b).2), le_max_left (max ((γ₁ b).2) ((η b).2)) (2 : ℝ)]
    exact hys.trans hY₁
  have hmem₂ : ∀ s ∈ Ioo a b, η s ∈ B := by
    intro s hs
    have hRs := hRη s
    have hmono := strictMonoOn_snd_of_mem_bryantRegion (t₀ := a) (fun r _ => hη r)
      (fun r _ => hRη r)
    have hys : (η s).2 ≤ (η b).2 :=
      (hmono (mem_Ici.mpr hs.1.le) (mem_Ici.mpr (hs.1.le.trans hs.2.le)) hs.2).le
    refine ⟨⟨hRs.1.le, hRs.2.1.le⟩, ⟨(bryantRegion_gt_two hRs).le, ?_⟩⟩
    have hY₂ : (η b).2 ≤ Ymax := by
      dsimp [Ymax]
      linarith [le_max_right ((γ₁ b).2) ((η b).2), le_max_left (max ((γ₁ b).2) ((η b).2)) (2 : ℝ)]
    exact hys.trans hY₂
  have heqOn := ODE_solution_unique_of_mem_Icc
    (v := fun _ p => bryantVF p) (s := fun _ => B) (K := K)
    (fun _ _ => hK) hab hcont₁ (fun s _ => hγ₁ s) hmem₁
    hcont₂ (fun s _ => hη s) hmem₂ heq_t₀
  exact heqOn ⟨by dsimp [a]; linarith [min_le_left t t₀],
    by dsimp [b]; linarith [le_max_left t t₀]⟩

end BryantAsymptotics

/-! ## Section 2B: Smooth radial metric and potential functions on `ℝ` -/

section BryantSmoothFunctions

open BryantODE

private lemma contDiffOn_succ_of_hasDerivAt {k : ℕ} {U : Set ℝ} (hU : IsOpen U) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ U, HasDerivAt f (f' x) x) (hf' : ContDiffOn ℝ k f' U) :
    ContDiffOn ℝ (k + 1 : ℕ) f U := by
  rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen hU]
  refine ⟨fun x hx => (hf x hx).differentiableAt.differentiableWithinAt,
    fun h => by simp at h, ?_⟩
  exact hf'.congr fun x hx => (hf x hx).deriv

private lemma hasDerivAt_intervalIntegral_right_Ioo {a b : ℝ} {c : ℝ} {f : ℝ → ℝ}
    (h0 : (0 : ℝ) ∈ Ioo a b) (hf : ContinuousOn f (Ioo a b)) {τ : ℝ} (hτ : τ ∈ Ioo a b) :
    HasDerivAt (fun x => c + ∫ σ in (0 : ℝ)..x, f σ) (f τ) τ := by
  have hsub : uIcc 0 τ ⊆ Ioo a b := by
    intro σ hσ
    rcases le_total 0 τ with h | h
    · rw [uIcc_of_le h] at hσ
      exact ⟨lt_of_lt_of_le h0.1 hσ.1, lt_of_le_of_lt hσ.2 hτ.2⟩
    · rw [uIcc_of_ge h] at hσ
      exact ⟨lt_of_lt_of_le hτ.1 hσ.1, lt_of_le_of_lt hσ.2 h0.2⟩
  have hint : IntervalIntegrable f volume 0 τ := (hf.mono hsub).intervalIntegrable
  have hcontAt : ContinuousAt f τ := hf.continuousAt (isOpen_Ioo.mem_nhds hτ)
  have hmeas : StronglyMeasurableAtFilter f (𝓝 τ) volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hf τ hτ
  exact (intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt).const_add c

private lemma contDiffOn_intervalIntegral_succ_of_contDiffOn {k : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {c : ℝ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ k f (Ioo (-δ) δ)) :
    ContDiffOn ℝ (k + 1 : ℕ) (fun τ => c + ∫ σ in (0 : ℝ)..τ, f σ) (Ioo (-δ) δ) := by
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  exact contDiffOn_succ_of_hasDerivAt isOpen_Ioo
    (fun _ hτ => hasDerivAt_intervalIntegral_right_Ioo h0 hf.continuousOn hτ) hf

private lemma contDiffOn_radialPowIntegral {n : ℕ∞} {δ : ℝ} (_hδ : 0 < δ)
    (m : ℕ) {g : ℝ → ℝ} (hg : ContDiffOn ℝ n g (Ioo (-δ) δ)) :
    ContDiffOn ℝ n (fun τ => ∫ θ in (0 : ℝ)..1, θ ^ m * g (θ ^ 2 * τ)) (Ioo (-δ) δ) := by
  let U : Set ℝ := Ioo (-δ) δ
  let Ω : Set (ℝ × ℝ) := { z | z.2 ^ 2 * z.1 ∈ Ioo (-δ) δ }
  have hΩ_open : IsOpen Ω := isOpen_Ioo.preimage ((continuous_snd.pow 2).mul continuous_fst)
  have hsub : U ×ˢ Icc (0 : ℝ) 1 ⊆ Ω := by
    rintro ⟨τ, θ⟩ ⟨hτ, hθ⟩
    change θ ^ 2 * τ ∈ Ioo (-δ) δ
    have hθ2 : 0 ≤ θ ^ 2 ∧ θ ^ 2 ≤ 1 := ⟨sq_nonneg θ, by nlinarith [hθ.1, hθ.2]⟩
    have hτ_abs : |τ| < δ := abs_lt.mpr hτ
    rw [mem_Ioo, ← abs_lt, abs_mul, abs_of_nonneg hθ2.1]
    calc θ ^ 2 * |τ| ≤ 1 * |τ| := mul_le_mul_of_nonneg_right hθ2.2 (abs_nonneg τ)
      _ = |τ| := one_mul _
      _ < δ := hτ_abs
  have hf : ContDiffOn ℝ n (fun z : ℝ × ℝ => z.2 ^ m * g (z.2 ^ 2 * z.1)) Ω :=
    ((contDiff_snd.pow m).contDiffOn).mul
      (hg.comp ((contDiff_snd.pow 2).mul contDiff_fst).contDiffOn fun _ hz => hz)
  have h := DifferentialGeometry.Analysis.contDiffOn_integral_of_isCompact
    n isCompact_Icc volume isOpen_Ioo hΩ_open hsub hf
  refine h.congr fun τ _ => ?_
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), ← integral_Icc_eq_integral_Ioc]

private lemma hasDerivAt_radialTauIntegral6 {δ : ℝ} (hδ : 0 < δ) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ioo (-δ) δ)) {τ : ℝ} (hτ : τ ∈ Ioo (-δ) δ) :
    HasDerivAt (fun x => x * ∫ θ in (0 : ℝ)..1, θ ^ 6 * g (θ ^ 2 * x))
      ((1 / 2 : ℝ) * g τ - (5 / 2 : ℝ) * ∫ θ in (0 : ℝ)..1, θ ^ 6 * g (θ ^ 2 * τ)) τ := by
  let J : ℝ → ℝ := fun x => x * ∫ θ in (0 : ℝ)..1, θ ^ 6 * g (θ ^ 2 * x)
  let J' : ℝ → ℝ :=
    fun x => (1 / 2 : ℝ) * g x - (5 / 2 : ℝ) * ∫ θ in (0 : ℝ)..1, θ ^ 6 * g (θ ^ 2 * x)
  have hcont_int : ContinuousOn (fun x => ∫ θ in (0 : ℝ)..1, θ ^ 6 * g (θ ^ 2 * x))
      (Ioo (-δ) δ) :=
    contDiffOn_zero.mp
      (contDiffOn_radialPowIntegral (n := (0 : ℕ∞)) hδ 6 (contDiffOn_zero.mpr hg))
  have h0mem : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hJ_cont : ContinuousAt J 0 :=
    continuousAt_id.mul (hcont_int.continuousAt (isOpen_Ioo.mem_nhds h0mem))
  have hJ'_cont : ContinuousAt J' 0 :=
    (continuousAt_const.mul (hg.continuousAt (isOpen_Ioo.mem_nhds h0mem))).sub
      (continuousAt_const.mul (hcont_int.continuousAt (isOpen_Ioo.mem_nhds h0mem)))
  have hpos_deriv : ∀ x ∈ Ioo 0 δ, HasDerivAt J (J' x) x := by
    intro x hx
    have hx_pos : 0 < x := hx.1
    let F : ℝ → ℝ := fun x' => ∫ v in (0 : ℝ)..x', v ^ 2 * Real.sqrt v * g v
    let D : ℝ → ℝ := fun x' => 2 * x' ^ 2 * Real.sqrt x'
    have hEq : ∀ x' ∈ Ioo 0 δ, J x' = F x' / D x' := by
      intro x' hx'
      have hx'p : 0 < x' := hx'.1
      let φ : ℝ → ℝ := fun θ => θ ^ 2 * x'
      let φ' : ℝ → ℝ := fun θ => 2 * θ * x'
      have hφ_deriv : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt φ (φ' θ) θ := by
        intro θ _
        have hd := ((hasDerivAt_id' θ).pow 2).mul_const x'
        refine hd.congr_deriv ?_
        dsimp [φ']; ring
      have hφ_cont : ContinuousOn φ' (uIcc 0 1) :=
        ((continuous_const.mul continuous_id).mul continuous_const).continuousOn
      have hφ_img : ∀ v ∈ φ '' uIcc (0 : ℝ) 1, v ∈ Ioo (-δ) δ := by
        rintro v ⟨θ, hθ, rfl⟩
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hθ
        have h1 : 0 ≤ θ ^ 2 * x' := mul_nonneg (sq_nonneg θ) hx'p.le
        have h2 : θ ^ 2 * x' ≤ 1 * x' :=
          mul_le_mul_of_nonneg_right (by nlinarith [hθ.1, hθ.2]) hx'p.le
        exact ⟨by linarith [hδ, h1], by linarith [hx'.2, h2]⟩
      have hf_cont : ContinuousOn (fun v => v ^ 2 * Real.sqrt v * g v) (φ '' uIcc (0 : ℝ) 1) :=
        (((continuous_pow 2).mul Real.continuous_sqrt).continuousOn).mul (hg.mono hφ_img)
      have hsub := intervalIntegral.integral_comp_mul_deriv' hφ_deriv hφ_cont hf_cont
      dsimp only [φ, φ', Function.comp_def] at hsub
      simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, one_pow, one_mul] at hsub
      have hint_eq : ∫ θ in (0 : ℝ)..1,
          (θ ^ 2 * x') ^ 2 * Real.sqrt (θ ^ 2 * x') * g (θ ^ 2 * x') * (2 * θ * x') =
          (2 * x' ^ 3 * Real.sqrt x') * ∫ θ in (0 : ℝ)..1, θ ^ 6 * g (θ ^ 2 * x') := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun θ hθ => ?_
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hθ
        rw [Real.sqrt_mul (sq_nonneg θ), Real.sqrt_sq hθ.1]
        ring
      rw [hint_eq] at hsub
      change (2 * x' ^ 3 * Real.sqrt x') *
        ∫ θ in (0 : ℝ)..1, θ ^ 6 * g (θ ^ 2 * x') = F x' at hsub
      have hDx' : D x' ≠ 0 := by dsimp [D]; positivity
      have hJeq : J x' = x' * ∫ θ in (0 : ℝ)..1, θ ^ 6 * g (θ ^ 2 * x') := rfl
      rw [hJeq, eq_div_iff hDx']
      calc (x' * ∫ θ in (0 : ℝ)..1, θ ^ 6 * g (θ ^ 2 * x')) * D x'
          = (2 * x' ^ 3 * Real.sqrt x') * ∫ θ in (0 : ℝ)..1, θ ^ 6 * g (θ ^ 2 * x') := by
              dsimp [D]; ring
        _ = F x' := hsub
    have hF_deriv : HasDerivAt F (x ^ 2 * Real.sqrt x * g x) x := by
      have hsub : uIcc 0 x ⊆ Ioo (-δ) δ := by
        rw [uIcc_of_le hx_pos.le]
        intro v hv
        exact ⟨by linarith [hδ, hv.1], by linarith [hx.2, hv.2]⟩
      have hcont : ContinuousOn (fun v => v ^ 2 * Real.sqrt v * g v) (uIcc 0 x) :=
        (((continuous_pow 2).mul Real.continuous_sqrt).continuousOn).mul (hg.mono hsub)
      have hx_mem : x ∈ Ioo (-δ) δ := ⟨lt_trans (neg_lt_zero.mpr hδ) hx_pos, hx.2⟩
      have hcontAt : ContinuousAt (fun v => v ^ 2 * Real.sqrt v * g v) x :=
        (((continuous_pow 2).mul Real.continuous_sqrt).continuousAt).mul
          (hg.continuousAt (isOpen_Ioo.mem_nhds hx_mem))
      have hmeas : StronglyMeasurableAtFilter
          (fun v => v ^ 2 * Real.sqrt v * g v) (𝓝 x) volume :=
        ⟨Ioo (-δ) δ, isOpen_Ioo.mem_nhds hx_mem,
          ((((continuous_pow 2).mul Real.continuous_sqrt).continuousOn).mul hg).aestronglyMeasurable
            measurableSet_Ioo⟩
      exact intervalIntegral.integral_hasDerivAt_right hcont.intervalIntegrable hmeas hcontAt
    have hD_deriv : HasDerivAt D (5 * x * Real.sqrt x) x := by
      have hsq : HasDerivAt (fun x' => Real.sqrt x') (1 / (2 * Real.sqrt x)) x :=
        Real.hasDerivAt_sqrt hx_pos.ne'
      have hd := (((hasDerivAt_id' x).pow 2).const_mul 2).mul hsq
      refine hd.congr_deriv ?_
      have hsq_sq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx_pos.le
      field_simp [hx_pos.ne', (Real.sqrt_pos.mpr hx_pos).ne']
      simp [hsq_sq]; ring
    have hDx : D x ≠ 0 := by dsimp [D]; positivity
    have hdiv := hF_deriv.div hD_deriv hDx
    have hJ'_eq :
        ((x ^ 2 * Real.sqrt x * g x * D x - F x * (5 * x * Real.sqrt x)) / D x ^ 2) = J' x := by
      have hFx_eq : F x = D x * J x := by rw [hEq x hx, mul_div_cancel₀ _ hDx]
      rw [hFx_eq]
      dsimp only [J', J, D]
      have hsqrt_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
      field_simp [hx_pos.ne', hsqrt_ne]
    rw [hJ'_eq] at hdiv
    exact hdiv.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) fun x' hx' => hEq x' hx')
  have hneg_deriv : ∀ x ∈ Ioo (-δ) 0, HasDerivAt J (J' x) x := by
    intro x hx
    have hx_neg : x < 0 := hx.2
    have hnx_pos : 0 < -x := neg_pos.mpr hx_neg
    let F : ℝ → ℝ := fun x' => ∫ v in (0 : ℝ)..x', v ^ 2 * Real.sqrt (-v) * g v
    let D : ℝ → ℝ := fun x' => 2 * x' ^ 2 * Real.sqrt (-x')
    have hEq : ∀ x' ∈ Ioo (-δ) 0, J x' = F x' / D x' := by
      intro x' hx'
      have hx'n : x' < 0 := hx'.2
      let φ : ℝ → ℝ := fun θ => θ ^ 2 * x'
      let φ' : ℝ → ℝ := fun θ => 2 * θ * x'
      have hφ_deriv : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt φ (φ' θ) θ := by
        intro θ _
        have hd := ((hasDerivAt_id' θ).pow 2).mul_const x'
        refine hd.congr_deriv ?_
        dsimp [φ']; ring
      have hφ_cont : ContinuousOn φ' (uIcc 0 1) :=
        ((continuous_const.mul continuous_id).mul continuous_const).continuousOn
      have hφ_img : ∀ v ∈ φ '' uIcc (0 : ℝ) 1, v ∈ Ioo (-δ) δ := by
        rintro v ⟨θ, hθ, rfl⟩
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hθ
        have h1 : θ ^ 2 * x' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg θ) hx'n.le
        have h2 : x' ≤ θ ^ 2 * x' := by
          have := mul_le_mul_of_nonpos_right (by nlinarith [hθ.1, hθ.2] : θ ^ 2 ≤ 1) hx'n.le
          linarith
        exact ⟨by linarith [hx'.1, h2], by linarith [hδ, h1]⟩
      have hf_cont : ContinuousOn (fun v => v ^ 2 * Real.sqrt (-v) * g v) (φ '' uIcc (0 : ℝ) 1) :=
        (((continuous_pow 2).mul (Real.continuous_sqrt.comp continuous_neg)).continuousOn).mul
          (hg.mono hφ_img)
      have hsub := intervalIntegral.integral_comp_mul_deriv' hφ_deriv hφ_cont hf_cont
      dsimp only [φ, φ', Function.comp_def] at hsub
      simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, one_pow, one_mul] at hsub
      have hint_eq : ∫ θ in (0 : ℝ)..1,
          (θ ^ 2 * x') ^ 2 * Real.sqrt (-(θ ^ 2 * x')) * g (θ ^ 2 * x') * (2 * θ * x') =
          (2 * x' ^ 3 * Real.sqrt (-x')) * ∫ θ in (0 : ℝ)..1, θ ^ 6 * g (θ ^ 2 * x') := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun θ hθ => ?_
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hθ
        rw [show -(θ ^ 2 * x') = θ ^ 2 * (-x') by ring,
          Real.sqrt_mul (sq_nonneg θ), Real.sqrt_sq hθ.1]
        ring
      rw [hint_eq] at hsub
      change (2 * x' ^ 3 * Real.sqrt (-x')) *
        ∫ θ in (0 : ℝ)..1, θ ^ 6 * g (θ ^ 2 * x') = F x' at hsub
      have hDx' : D x' ≠ 0 := by
        dsimp [D]
        exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hx'n.ne))
          (Real.sqrt_pos.mpr (neg_pos.mpr hx'n)).ne'
      have hJeq : J x' = x' * ∫ θ in (0 : ℝ)..1, θ ^ 6 * g (θ ^ 2 * x') := rfl
      rw [hJeq, eq_div_iff hDx']
      calc (x' * ∫ θ in (0 : ℝ)..1, θ ^ 6 * g (θ ^ 2 * x')) * D x'
          = (2 * x' ^ 3 * Real.sqrt (-x')) * ∫ θ in (0 : ℝ)..1, θ ^ 6 * g (θ ^ 2 * x') := by
              dsimp [D]; ring
        _ = F x' := hsub
    have hF_deriv : HasDerivAt F (x ^ 2 * Real.sqrt (-x) * g x) x := by
      have hsub : uIcc 0 x ⊆ Ioo (-δ) δ := by
        rw [uIcc_of_ge hx_neg.le]
        intro v hv
        exact ⟨by linarith [hx.1, hv.1], by linarith [hδ, hv.2]⟩
      have hcont : ContinuousOn (fun v => v ^ 2 * Real.sqrt (-v) * g v) (uIcc 0 x) :=
        (((continuous_pow 2).mul (Real.continuous_sqrt.comp continuous_neg)).continuousOn).mul
          (hg.mono hsub)
      have hx_mem : x ∈ Ioo (-δ) δ := ⟨hx.1, lt_trans hx_neg hδ⟩
      have hcontAt : ContinuousAt (fun v => v ^ 2 * Real.sqrt (-v) * g v) x :=
        (((continuous_pow 2).mul (Real.continuous_sqrt.comp continuous_neg)).continuousAt).mul
          (hg.continuousAt (isOpen_Ioo.mem_nhds hx_mem))
      have hmeas : StronglyMeasurableAtFilter
          (fun v => v ^ 2 * Real.sqrt (-v) * g v) (𝓝 x) volume :=
        ⟨Ioo (-δ) δ, isOpen_Ioo.mem_nhds hx_mem,
          ((((continuous_pow 2).mul (Real.continuous_sqrt.comp continuous_neg)).continuousOn).mul
            hg).aestronglyMeasurable measurableSet_Ioo⟩
      exact intervalIntegral.integral_hasDerivAt_right hcont.intervalIntegrable hmeas hcontAt
    have hD_deriv : HasDerivAt D (5 * x * Real.sqrt (-x)) x := by
      have hsq : HasDerivAt (fun x' => Real.sqrt (-x')) (-1 / (2 * Real.sqrt (-x))) x := by
        have := (Real.hasDerivAt_sqrt hnx_pos.ne').comp x (hasDerivAt_neg x)
        refine this.congr_deriv ?_
        ring
      have hd := (((hasDerivAt_id' x).pow 2).const_mul 2).mul hsq
      refine hd.congr_deriv ?_
      have hsq_sq : Real.sqrt (-x) ^ 2 = -x := Real.sq_sqrt hnx_pos.le
      field_simp [hx_neg.ne', (Real.sqrt_pos.mpr hnx_pos).ne']
      simp [hsq_sq]; ring
    have hDx : D x ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hx_neg.ne))
        (Real.sqrt_pos.mpr hnx_pos).ne'
    have hdiv := hF_deriv.div hD_deriv hDx
    have hJ'_eq : ((x ^ 2 * Real.sqrt (-x) * g x * D x - F x * (5 * x * Real.sqrt (-x))) /
        D x ^ 2) = J' x := by
      have hFx_eq : F x = D x * J x := by rw [hEq x hx, mul_div_cancel₀ _ hDx]
      rw [hFx_eq]
      dsimp only [J', J, D]
      have hsqrt_ne : Real.sqrt (-x) ≠ 0 := (Real.sqrt_pos.mpr hnx_pos).ne'
      field_simp [hx_neg.ne', hsqrt_ne]
      rw [mul_div_cancel_left₀ _ hx_neg.ne]
    rw [hJ'_eq] at hdiv
    exact hdiv.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) fun x' hx' => hEq x' hx')
  rcases lt_trichotomy τ 0 with hτn | rfl | hτp
  · exact hneg_deriv τ ⟨hτ.1, hτn⟩
  · exact hasDerivAt_of_hasDerivAt_on_Ioo_left_right_of_continuousAt
      (neg_lt_zero.mpr hδ) hδ hneg_deriv hpos_deriv hJ_cont hJ'_cont
  · exact hpos_deriv τ ⟨hτp, hτ.2⟩

private lemma contDiffOn_succ_radialTauIntegral6 {k : ℕ} {δ : ℝ} (hδ : 0 < δ) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ k g (Ioo (-δ) δ)) :
    ContDiffOn ℝ (k + 1 : ℕ)
      (fun τ => τ * ∫ θ in (0 : ℝ)..1, θ ^ 6 * g (θ ^ 2 * τ)) (Ioo (-δ) δ) := by
  refine contDiffOn_succ_of_hasDerivAt isOpen_Ioo
    (fun _ hτ => hasDerivAt_radialTauIntegral6 hδ hg.continuousOn hτ) ?_
  exact (contDiffOn_const.mul hg).sub
    (contDiffOn_const.mul (contDiffOn_radialPowIntegral hδ 6 hg))

private lemma contDiffOn_strictMono_inv {U : Set ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f U) (hpos : ∀ x ∈ U, 0 < deriv f x) :
    ∃ g : ℝ → ℝ,
      IsOpen (f '' U) ∧
      ContDiffOn ℝ ∞ g (f '' U) ∧
      (∀ x ∈ U, g (f x) = x) ∧
      (∀ y ∈ f '' U, g y ∈ U ∧ f (g y) = y) ∧
      (∀ y ∈ f '' U, HasDerivAt g (deriv f (g y))⁻¹ y) := by
  have hmono : StrictMonoOn f U := by
    refine strictMonoOn_of_deriv_pos hU_conv hf.continuousOn ?_
    intro x hx
    exact hpos x (interior_subset hx)
  classical
  let g : ℝ → ℝ := fun y => if hy : ∃ x ∈ U, f x = y then Classical.choose hy else 0
  have hg_mem : ∀ y ∈ f '' U, g y ∈ U ∧ f (g y) = y := by
    intro y hy
    have hex : ∃ x ∈ U, f x = y := hy
    dsimp only [g]
    split_ifs
    exact Classical.choose_spec ‹_›
  have hgf : ∀ x ∈ U, g (f x) = x := by
    intro x hx
    have hspec := hg_mem (f x) ⟨x, hx, rfl⟩
    exact hmono.injOn hspec.1 hx hspec.2
  have hV_open : IsOpen (f '' U) := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open x hx
    have hIcc : Icc (x - ε / 2) (x + ε / 2) ⊆ U := fun z hz => hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hz.1, hz.2])
    have hlt1 : f (x - ε / 2) < f x := hmono (hIcc ⟨le_rfl, by linarith⟩) hx (by linarith)
    have hlt2 : f x < f (x + ε / 2) := hmono hx (hIcc ⟨by linarith, le_rfl⟩) (by linarith)
    refine mem_of_superset (Ioo_mem_nhds hlt1 hlt2) ?_
    intro y' hy'
    have himg : y' ∈ f '' Icc (x - ε / 2) (x + ε / 2) := by
      apply intermediate_value_Icc (by linarith : x - ε / 2 ≤ x + ε / 2)
        (hf.continuousOn.mono hIcc)
      exact ⟨hy'.1.le, hy'.2.le⟩
    obtain ⟨z, hz, rfl⟩ := himg
    exact ⟨z, hIcc hz, rfl⟩
  have hg_mono : StrictMonoOn g (f '' U) := by
    intro y₁ hy₁ y₂ hy₂ hlt
    have h1 := hg_mem y₁ hy₁
    have h2 := hg_mem y₂ hy₂
    by_contra hle
    have hge : g y₂ ≤ g y₁ := le_of_not_gt hle
    rcases lt_or_eq_of_le hge with hlt' | heq
    · have := hmono h2.1 h1.1 hlt'
      linarith [h1.2, h2.2]
    · have : y₂ = y₁ := by rw [← h2.2, heq, h1.2]
      linarith
  have hg_cont : ContinuousOn g (f '' U) := by
    rw [Metric.continuousOn_iff]
    intro y hy ε hε
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨ε', hε', hball⟩ := Metric.isOpen_iff.mp hU_open x hx
    let δ := min (ε / 2) (ε' / 2)
    have hδ : 0 < δ := by positivity
    have hIcc : Icc (x - δ) (x + δ) ⊆ U := fun z hz => hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hδε : δ ≤ ε' / 2 := min_le_right _ _
      constructor <;> linarith [hz.1, hz.2])
    have hlt1 : f (x - δ) < f x := hmono (hIcc ⟨le_rfl, by linarith⟩) hx (by linarith)
    have hlt2 : f x < f (x + δ) := hmono hx (hIcc ⟨by linarith, le_rfl⟩) (by linarith)
    let η := min (f x - f (x - δ)) (f (x + δ) - f x)
    have hη : 0 < η := lt_min (sub_pos.mpr hlt1) (sub_pos.mpr hlt2)
    refine ⟨η, hη, fun z hz_mem hz => ?_⟩
    rw [Real.dist_eq] at hz ⊢
    have h1 : f (x - δ) < z := by
      linarith [(abs_lt.mp hz).1, min_le_left (f x - f (x - δ)) (f (x + δ) - f x)]
    have h2 : z < f (x + δ) := by
      linarith [(abs_lt.mp hz).2, min_le_right (f x - f (x - δ)) (f (x + δ) - f x)]
    have hlow : x - δ < g z := by
      rw [← hgf (x - δ) (hIcc ⟨le_rfl, by linarith⟩)]
      exact hg_mono ⟨x - δ, hIcc ⟨le_rfl, by linarith⟩, rfl⟩ hz_mem h1
    have hhigh : g z < x + δ := by
      rw [← hgf (x + δ) (hIcc ⟨by linarith, le_rfl⟩)]
      exact hg_mono hz_mem ⟨x + δ, hIcc ⟨by linarith, le_rfl⟩, rfl⟩ h2
    rw [hgf x hx]
    have hδε : δ ≤ ε / 2 := min_le_left _ _
    rw [abs_lt]
    constructor <;> linarith
  have hg_deriv : ∀ y ∈ f '' U, HasDerivAt g (deriv f (g y))⁻¹ y := by
    intro y hy
    have hyU := hg_mem y hy
    have hfd := (hf.differentiableOn (by simp) _ hyU.1).differentiableAt (hU_open.mem_nhds hyU.1)
    have hf_slope : Tendsto (slope f (g y)) (𝓝[≠] (g y)) (𝓝 (deriv f (g y))) :=
      hfd.hasDerivAt.tendsto_slope
    have hg_tendsto : Tendsto g (𝓝[≠] y) (𝓝[≠] (g y)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(hg_cont.continuousAt (hV_open.mem_nhds hy)).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [inter_mem_nhdsWithin _ (hV_open.mem_nhds hy), self_mem_nhdsWithin] with
        y' hy' hy'_ne
      intro heq
      exact hy'_ne (by rw [← (hg_mem y' hy'.2).2, heq, hyU.2] : y' = y)
    have hinv_slope : Tendsto (fun y' => (slope f (g y) (g y'))⁻¹) (𝓝[≠] y)
        (𝓝 (deriv f (g y))⁻¹) :=
      (hf_slope.comp hg_tendsto).inv₀ (hpos _ hyU.1).ne'
    rw [hasDerivAt_iff_tendsto_slope]
    refine hinv_slope.congr' ?_
    filter_upwards [inter_mem_nhdsWithin _ (hV_open.mem_nhds hy), self_mem_nhdsWithin] with
      y' hy' hy'_ne
    have hneq : g y' ≠ g y :=
      fun heq => hy'_ne (by rw [← (hg_mem y' hy'.2).2, heq, hyU.2] : y' = y)
    rw [slope_def_field, slope_def_field, (hg_mem y' hy'.2).2, hyU.2, inv_div]
  have hg_smooth : ∀ k : ℕ, ContDiffOn ℝ k g (f '' U) := by
    intro k
    induction k with
    | zero => exact contDiffOn_zero.mpr hg_cont
    | succ k ih =>
      refine contDiffOn_succ_of_hasDerivAt hV_open hg_deriv ?_
      have hfd_smooth : ContDiffOn ℝ ∞ (deriv f) U :=
        ((contDiffOn_infty_iff_deriv_of_isOpen hU_open).mp hf).2
      have hcomp := (hfd_smooth.of_le (by simp)).comp ih
        (fun y hy => (hg_mem y hy).1)
      exact hcomp.inv fun y hy => (hpos _ (hg_mem y hy).1).ne'
  refine ⟨g, hV_open, ?_, hgf, hg_mem, hg_deriv⟩
  rw [contDiffOn_infty]
  exact fun k => hg_smooth k

private noncomputable def bryantTraj : ℝ → State :=
  Classical.choose BryantODE.bryantUnstableTrajectoryExists

private lemma bryantTraj_spec :
    IsIntegralCurve bryantTraj (fun _ => bryantVF) ∧
      (∀ t, bryantTraj t ∈ bryantRegion) ∧ Tendsto bryantTraj atBot (𝓝 (1, 2)) :=
  Classical.choose_spec BryantODE.bryantUnstableTrajectoryExists

private lemma bryantTraj_asymptotics_spec :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ T₂ C₂ : ℝ, 0 < C₂ ∧
      Tendsto (fun t => Real.exp (-2 * t) * (1 - (bryantTraj t).1)) atBot (𝓝 c₀) ∧
      ∀ t ≤ T₂,
        (1 - (bryantTraj t).1) + ((bryantTraj t).2 - 2) ≤ 1 / 4 ∧
        (bryantTraj t).2 - 2 < 3 * (1 - (bryantTraj t).1) ∧
        ((bryantTraj t).2 + 2 * (bryantTraj t).1 - 4) < (1 / 2 : ℝ) * (1 - (bryantTraj t).1) ∧
        (bryantTraj t).2 + 2 * (bryantTraj t).1 - 4 ≤ C₂ * Real.exp (3 * t) ∧
        |Real.exp (-2 * t) * (1 - (bryantTraj t).1) - c₀| ≤ C₂ * Real.exp t :=
  bryant_trajectory_asymptotics bryantTraj_spec.1 bryantTraj_spec.2.1

private noncomputable def bryantC0 : ℝ := Classical.choose bryantTraj_asymptotics_spec

private lemma bryantC0_pos : 0 < bryantC0 :=
  (Classical.choose_spec bryantTraj_asymptotics_spec).1

private noncomputable def bryantT2 : ℝ :=
  Classical.choose (Classical.choose_spec bryantTraj_asymptotics_spec).2

private noncomputable def bryantC2 : ℝ :=
  Classical.choose (Classical.choose_spec
    (Classical.choose_spec bryantTraj_asymptotics_spec).2)

private lemma bryantC2_spec :
    0 < bryantC2 ∧
      Tendsto (fun t => Real.exp (-2 * t) * (1 - (bryantTraj t).1)) atBot (𝓝 bryantC0) ∧
      ∀ t ≤ bryantT2,
        (1 - (bryantTraj t).1) + ((bryantTraj t).2 - 2) ≤ 1 / 4 ∧
        (bryantTraj t).2 - 2 < 3 * (1 - (bryantTraj t).1) ∧
        ((bryantTraj t).2 + 2 * (bryantTraj t).1 - 4) <
          (1 / 2 : ℝ) * (1 - (bryantTraj t).1) ∧
        (bryantTraj t).2 + 2 * (bryantTraj t).1 - 4 ≤ bryantC2 * Real.exp (3 * t) ∧
        |Real.exp (-2 * t) * (1 - (bryantTraj t).1) - bryantC0| ≤ bryantC2 * Real.exp t :=
  Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec bryantTraj_asymptotics_spec).2)

private noncomputable def bryantMA : ℝ := bryantC0 + 1
private noncomputable def bryantMC : ℝ := (2 / 5 : ℝ) * bryantMA ^ 2 + 1

private lemma bryantDelta_exists :
    ∃ δ : ℝ, 0 < δ ∧
      δ ≤ 1 / 2 ∧
      δ ≤ Real.exp (2 * bryantT2) ∧
      bryantC2 * Real.sqrt δ ≤ 1 ∧
      (1 / 5 : ℝ) * Real.sqrt δ * bryantMA * bryantC2 ≤ 1 ∧
      (1 / 2 : ℝ) * δ * (bryantMC + 3 * bryantMA ^ 2 + δ * bryantMA * bryantMC) ≤ 1 ∧
      (1 / 7 : ℝ) * δ * bryantMA * bryantMC ≤ 1 ∧
      (1 + ((4 / 5 : ℝ) * bryantMA + (1 / 5 : ℝ) * δ * bryantMC)) *
        ((1 / 2 : ℝ) * δ * (1 + 6 * bryantMA + δ * bryantMC + δ * bryantMA)) +
        (1 / 5 : ℝ) * δ * bryantMA ≤ 1 / 2 := by
  let MA := bryantMA
  let MC := bryantMC
  let LA := (4 / 5 : ℝ) * MA + (1 / 5 : ℝ) * MC
  let K1 := (1 / 2 : ℝ) * (1 + 6 * MA + MC + MA)
  let denom1 := max (bryantC2 ^ 2) ((1 / 5 * MA * bryantC2) ^ 2) + 1
  let denom2 := (MC + 3 * MA ^ 2 + MA * MC) + MA * MC + ((1 + LA) * K1 + (1 / 5 : ℝ) * MA) * 2 + 2
  let δ := min (min (1 / 2) (Real.exp (2 * bryantT2))) (min (1 / denom1) (1 / denom2))
  have hMA : 0 < MA := by dsimp [MA, bryantMA]; linarith [bryantC0_pos]
  have hMC : 0 < MC := by dsimp [MC, bryantMC]; positivity
  have hdenom1 : 1 ≤ denom1 := by
    have hmax : 0 ≤ max (bryantC2 ^ 2) ((1 / 5 * MA * bryantC2) ^ 2) :=
      le_max_of_le_left (sq_nonneg _)
    dsimp [denom1]; linarith
  have hdenom2 : 2 ≤ denom2 := by
    have hnn : 0 ≤ (MC + 3 * MA ^ 2 + MA * MC) + MA * MC +
        ((1 + LA) * K1 + (1 / 5 : ℝ) * MA) * 2 := by
      dsimp [LA, K1]; positivity
    dsimp [denom2]; linarith
  have hδ_pos : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδT2 : δ ≤ Real.exp (2 * bryantT2) := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_d1 : δ ≤ 1 / denom1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_d2 : δ ≤ 1 / denom2 := (min_le_right _ _).trans (min_le_right _ _)
  have hsqrt1 : bryantC2 * Real.sqrt δ ≤ 1 := by
    have hC2 : 0 ≤ bryantC2 := bryantC2_spec.1.le
    have hsq : (bryantC2 * Real.sqrt δ) ^ 2 ≤ 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hδ_pos.le, one_pow]
      have h1 : bryantC2 ^ 2 ≤ denom1 :=
        (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
      have h2 : δ * denom1 ≤ 1 := (le_div_iff₀ (by linarith)).mp hδ_d1
      nlinarith
    exact le_of_sq_le_sq hsq (by norm_num)
  have hsqrt2 : (1 / 5 : ℝ) * Real.sqrt δ * MA * bryantC2 ≤ 1 := by
    have hC2 : 0 ≤ bryantC2 := bryantC2_spec.1.le
    have hsq : ((1 / 5 : ℝ) * MA * bryantC2 * Real.sqrt δ) ^ 2 ≤ 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hδ_pos.le, one_pow]
      have h1 : (1 / 5 * MA * bryantC2) ^ 2 ≤ denom1 :=
        (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
      have h2 : δ * denom1 ≤ 1 := (le_div_iff₀ (by linarith)).mp hδ_d1
      nlinarith
    have := le_of_sq_le_sq hsq (by norm_num)
    linarith
  have hle_inv2 : δ * denom2 ≤ 1 := (le_div_iff₀ (by linarith)).mp hδ_d2
  have hδ_le1 : δ ≤ 1 := hδ1.trans (by norm_num)
  have hMAMC : 0 ≤ MA * MC := mul_nonneg hMA.le hMC.le
  refine ⟨δ, hδ_pos, hδ1, hδT2, hsqrt1, hsqrt2, ?_, ?_, ?_⟩
  · have hsum_nn : 0 ≤ MC + 3 * MA ^ 2 + δ * MA * MC := by positivity
    have hsum_le : MC + 3 * MA ^ 2 + δ * MA * MC ≤ MC + 3 * MA ^ 2 + MA * MC := by
      have : δ * (MA * MC) ≤ 1 * (MA * MC) := mul_le_mul_of_nonneg_right hδ_le1 hMAMC
      linarith
    have hstep : (1 / 2 : ℝ) * δ * (MC + 3 * MA ^ 2 + δ * MA * MC) ≤
        δ * (MC + 3 * MA ^ 2 + MA * MC) := by
      calc (1 / 2 : ℝ) * δ * (MC + 3 * MA ^ 2 + δ * MA * MC)
          ≤ δ * (MC + 3 * MA ^ 2 + δ * MA * MC) :=
            mul_le_mul_of_nonneg_right (by linarith) hsum_nn
        _ ≤ δ * (MC + 3 * MA ^ 2 + MA * MC) :=
            mul_le_mul_of_nonneg_left hsum_le hδ_pos.le
    have : δ * (MC + 3 * MA ^ 2 + MA * MC) ≤ δ * denom2 := by
      gcongr
      dsimp [denom2]
      linarith [show 0 ≤ MA * MC + ((1 + LA) * K1 + (1 / 5 : ℝ) * MA) * 2 + 2 by
        dsimp [LA, K1]; positivity]
    linarith
  · have h17 : (1 / 7 : ℝ) * δ * MA * MC ≤ δ * (MA * MC) := by
      have : (1 / 7 : ℝ) * (δ * (MA * MC)) ≤ 1 * (δ * (MA * MC)) :=
        mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hδ_pos.le hMAMC)
      linarith
    have : δ * (MA * MC) ≤ δ * denom2 := by
      gcongr; dsimp [denom2]; linarith [show 0 ≤ (MC + 3 * MA ^ 2 + MA * MC) +
        ((1 + LA) * K1 + (1 / 5 : ℝ) * MA) * 2 + 2 by dsimp [LA, K1]; positivity]
    linarith
  · have hK1_bd : (1 / 2 : ℝ) * δ * (1 + 6 * MA + δ * MC + δ * MA) ≤ δ * K1 := by
      have h1 : δ * MC ≤ MC := by nlinarith
      have h2 : δ * MA ≤ MA := by nlinarith
      dsimp [K1]
      have h3 : (1 / 2 : ℝ) * (1 + 6 * MA + δ * MC + δ * MA) ≤
          (1 / 2 : ℝ) * (1 + 6 * MA + MC + MA) := by
        linarith
      have := mul_le_mul_of_nonneg_left h3 hδ_pos.le
      linarith
    have hLA_bd : (4 / 5 : ℝ) * MA + (1 / 5 : ℝ) * δ * MC ≤ LA := by
      have h1 : δ * MC ≤ MC := by nlinarith
      dsimp [LA]; linarith
    have hprod : (1 + ((4 / 5 : ℝ) * MA + (1 / 5 : ℝ) * δ * MC)) *
        ((1 / 2 : ℝ) * δ * (1 + 6 * MA + δ * MC + δ * MA)) +
        (1 / 5 : ℝ) * δ * MA ≤ δ * ((1 + LA) * K1 + (1 / 5 : ℝ) * MA) := by
      have hnn1 : 0 ≤ 1 + ((4 / 5 : ℝ) * MA + (1 / 5 : ℝ) * δ * MC) := by positivity
      have hnn2 : 0 ≤ (1 / 2 : ℝ) * δ * (1 + 6 * MA + δ * MC + δ * MA) := by positivity
      have hmul : (1 + ((4 / 5 : ℝ) * MA + (1 / 5 : ℝ) * δ * MC)) *
          ((1 / 2 : ℝ) * δ * (1 + 6 * MA + δ * MC + δ * MA)) ≤ (1 + LA) * (δ * K1) :=
        mul_le_mul (by linarith) hK1_bd hnn2 (by dsimp [LA]; positivity)
      linarith
    have hle_half : 2 * (δ * ((1 + LA) * K1 + (1 / 5 : ℝ) * MA)) ≤ δ * denom2 := by
      dsimp [denom2]
      have hnn : 0 ≤ MC + 3 * MA ^ 2 + MA * MC + MA * MC + 2 := by positivity
      nlinarith
    linarith

private noncomputable def bryantDelta : ℝ := Classical.choose bryantDelta_exists

private lemma bryantDelta_spec :
    0 < bryantDelta ∧
      bryantDelta ≤ 1 / 2 ∧
      bryantDelta ≤ Real.exp (2 * bryantT2) ∧
      bryantC2 * Real.sqrt bryantDelta ≤ 1 ∧
      (1 / 5 : ℝ) * Real.sqrt bryantDelta * bryantMA * bryantC2 ≤ 1 ∧
      (1 / 2 : ℝ) * bryantDelta *
        (bryantMC + 3 * bryantMA ^ 2 + bryantDelta * bryantMA * bryantMC) ≤ 1 ∧
      (1 / 7 : ℝ) * bryantDelta * bryantMA * bryantMC ≤ 1 ∧
      (1 + ((4 / 5 : ℝ) * bryantMA + (1 / 5 : ℝ) * bryantDelta * bryantMC)) *
        ((1 / 2 : ℝ) * bryantDelta *
          (1 + 6 * bryantMA + bryantDelta * bryantMC + bryantDelta * bryantMA)) +
        (1 / 5 : ℝ) * bryantDelta * bryantMA ≤ 1 / 2 :=
  Classical.choose_spec bryantDelta_exists

private noncomputable def bryantPhi1 (A C : ℝ → ℝ) (τ : ℝ) : ℝ :=
  bryantC0 + (1 / 2 : ℝ) * ∫ σ in (0 : ℝ)..τ, (C σ - 3 * A σ ^ 2 - σ * A σ * C σ)

private noncomputable def bryantPhi2 (A C : ℝ → ℝ) (τ : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..1,
    θ ^ 4 * (2 * A (θ ^ 2 * τ) ^ 2 + θ ^ 2 * τ * A (θ ^ 2 * τ) * C (θ ^ 2 * τ))

private noncomputable def bryantPicardSeq : ℕ → (ℝ → ℝ) × (ℝ → ℝ)
  | 0 => (fun _ => bryantC0, fun _ => 0)
  | n + 1 =>
    let p := bryantPicardSeq n
    let A1 := bryantPhi1 p.1 p.2
    (A1, bryantPhi2 A1 p.2)

private lemma continuousOn_bryantPhi1 {A C : ℝ → ℝ}
    (hA : ContinuousOn A (Icc (-bryantDelta) bryantDelta))
    (hC : ContinuousOn C (Icc (-bryantDelta) bryantDelta)) :
    ContinuousOn (bryantPhi1 A C) (Icc (-bryantDelta) bryantDelta) := by
  have hδ := bryantDelta_spec.1
  have h0 : (0 : ℝ) ∈ Icc (-bryantDelta) bryantDelta := ⟨by linarith, by linarith⟩
  have hf : ContinuousOn (fun σ => C σ - 3 * A σ ^ 2 - σ * A σ * C σ)
      (Icc (-bryantDelta) bryantDelta) :=
    (hC.sub (continuousOn_const.mul (hA.pow 2))).sub
      ((continuousOn_id.mul hA).mul hC)
  have hint : ∀ x ∈ Icc (-bryantDelta) bryantDelta,
      IntervalIntegrable (fun σ => C σ - 3 * A σ ^ 2 - σ * A σ * C σ) volume 0 x := by
    intro x hx
    refine (hf.mono ?_).intervalIntegrable
    intro σ hσ
    rcases le_total 0 x with h | h
    · rw [uIcc_of_le h] at hσ
      exact ⟨by linarith [hδ, hσ.1], by linarith [hx.2, hσ.2]⟩
    · rw [uIcc_of_ge h] at hσ
      exact ⟨by linarith [hx.1, hσ.1], by linarith [hδ, hσ.2]⟩
  have hcont_int : ContinuousOn
      (fun τ => ∫ σ in (0 : ℝ)..τ, (C σ - 3 * A σ ^ 2 - σ * A σ * C σ))
      (Icc (-bryantDelta) bryantDelta) := by
    intro τ hτ
    have hcont_at : ContinuousWithinAt
        (fun τ' => ∫ σ in (0 : ℝ)..τ', (C σ - 3 * A σ ^ 2 - σ * A σ * C σ))
        (Icc (-bryantDelta) bryantDelta) τ := by
      have : Fact (τ ∈ Icc (-bryantDelta) bryantDelta) := ⟨hτ⟩
      have hmeas : StronglyMeasurableAtFilter
          (fun σ => C σ - 3 * A σ ^ 2 - σ * A σ * C σ)
          (𝓝[Icc (-bryantDelta) bryantDelta] τ) volume :=
        ⟨Icc (-bryantDelta) bryantDelta, self_mem_nhdsWithin,
          hf.aestronglyMeasurable measurableSet_Icc⟩
      have hder : HasDerivWithinAt
          (fun τ' => ∫ σ in (0 : ℝ)..τ', (C σ - 3 * A σ ^ 2 - σ * A σ * C σ))
          (C τ - 3 * A τ ^ 2 - τ * A τ * C τ) (Icc (-bryantDelta) bryantDelta) τ :=
        intervalIntegral.integral_hasDerivWithinAt_right (hint τ hτ) hmeas (hf τ hτ)
      exact hder.continuousWithinAt
    exact hcont_at
  exact continuousOn_const.add (continuousOn_const.mul hcont_int)

private lemma continuousOn_intervalIntegral_Icc {a b : ℝ} (hab : a ≤ b) {s : Set ℝ}
    (hs : IsCompact s) {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun z : ℝ × ℝ => F z.1 z.2) (s ×ˢ Icc a b)) :
    ContinuousOn (fun x => ∫ y in a..b, F x y) s := by
  have hunif : UniformContinuousOn (fun z : ℝ × ℝ => F z.1 z.2) (s ×ˢ Icc a b) :=
    (hs.prod isCompact_Icc).uniformContinuousOn_of_continuous hF
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  let δ₀ := ε / (b - a + 1)
  have hδ₀ : 0 < δ₀ := div_pos hε (by linarith)
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp hunif δ₀ hδ₀
  refine ⟨δ, hδ, fun x' hx' hxx' => ?_⟩
  have hcx : ContinuousOn (F x) (Icc a b) :=
    hF.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨hx, hy⟩)
  have hcx' : ContinuousOn (F x') (Icc a b) :=
    hF.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨hx', hy⟩)
  have hsub : (∫ y in a..b, F x' y) - (∫ y in a..b, F x y) = ∫ y in a..b, (F x' y - F x y) :=
    (intervalIntegral.integral_sub (μ := volume) (hcx'.intervalIntegrable_of_Icc hab)
      (hcx.intervalIntegrable_of_Icc hab)).symm
  rw [Real.dist_eq, hsub]
  have habs : |∫ y in a..b, (F x' y - F x y)| ≤ ∫ y in a..b, |F x' y - F x y| :=
    intervalIntegral.abs_integral_le_integral_abs hab
  have hle : ∫ y in a..b, |F x' y - F x y| ≤ ∫ _ in a..b, δ₀ := by
    refine intervalIntegral.integral_mono_on hab
      ((hcx'.sub hcx).abs.intervalIntegrable_of_Icc hab) (intervalIntegrable_const) ?_
    intro y hy
    have hzd : dist (x', y) (x, y) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact hxx'
    exact (hdist (x', y) ⟨hx', hy⟩ (x, y) ⟨hx, hy⟩ hzd).le
  have hconst : ∫ _ in a..b, δ₀ = (b - a) * δ₀ := by simp [smul_eq_mul]
  calc |∫ y in a..b, (F x' y - F x y)| ≤ (b - a) * δ₀ := by linarith
    _ = ε * ((b - a) / (b - a + 1)) := by dsimp [δ₀]; ring
    _ < ε * 1 := by
        gcongr
        rw [div_lt_one (by linarith)]
        linarith
    _ = ε := mul_one ε

private lemma continuousOn_bryantPhi2 {A C : ℝ → ℝ}
    (hA : ContinuousOn A (Icc (-bryantDelta) bryantDelta))
    (hC : ContinuousOn C (Icc (-bryantDelta) bryantDelta)) :
    ContinuousOn (bryantPhi2 A C) (Icc (-bryantDelta) bryantDelta) := by
  let F : ℝ × ℝ → ℝ := fun z =>
    z.2 ^ 4 * (2 * A (z.2 ^ 2 * z.1) ^ 2 + z.2 ^ 2 * z.1 * A (z.2 ^ 2 * z.1) * C (z.2 ^ 2 * z.1))
  have hmap : ∀ z ∈ Icc (-bryantDelta) bryantDelta ×ˢ Icc (0 : ℝ) 1,
      z.2 ^ 2 * z.1 ∈ Icc (-bryantDelta) bryantDelta := by
    rintro ⟨τ, θ⟩ ⟨hτ, hθ⟩
    have hθ2 : 0 ≤ θ ^ 2 ∧ θ ^ 2 ≤ 1 := ⟨sq_nonneg θ, by nlinarith [hθ.1, hθ.2]⟩
    have hτa : |τ| ≤ bryantDelta := abs_le.mpr hτ
    rw [mem_Icc, ← abs_le, abs_mul, abs_of_nonneg hθ2.1]
    calc θ ^ 2 * |τ| ≤ 1 * bryantDelta := mul_le_mul hθ2.2 hτa (abs_nonneg τ) (by norm_num)
      _ = bryantDelta := one_mul _
  have hF : ContinuousOn F (Icc (-bryantDelta) bryantDelta ×ˢ Icc (0 : ℝ) 1) := by
    refine (continuous_snd.pow 4).continuousOn.mul ?_
    have hcomp : Continuous (fun z : ℝ × ℝ => z.2 ^ 2 * z.1) :=
      (continuous_snd.pow 2).mul continuous_fst
    have hAc : ContinuousOn (fun z : ℝ × ℝ => A (z.2 ^ 2 * z.1))
        (Icc (-bryantDelta) bryantDelta ×ˢ Icc (0 : ℝ) 1) :=
      hA.comp hcomp.continuousOn hmap
    have hCc : ContinuousOn (fun z : ℝ × ℝ => C (z.2 ^ 2 * z.1))
        (Icc (-bryantDelta) bryantDelta ×ˢ Icc (0 : ℝ) 1) :=
      hC.comp hcomp.continuousOn hmap
    exact (continuousOn_const.mul (hAc.pow 2)).add ((hcomp.continuousOn.mul hAc).mul hCc)
  exact continuousOn_intervalIntegral_Icc (by norm_num : (0 : ℝ) ≤ 1) isCompact_Icc
    (F := fun τ θ => F (τ, θ)) hF

private lemma abs_le_abs_sub_add (a b : ℝ) : |a| ≤ |a - b| + |b| := by
  simpa using abs_add_le (a - b) b

private lemma bryantPicardSeq_continuousOn_and_bounds :
    ∀ n : ℕ,
      ContinuousOn (bryantPicardSeq n).1 (Icc (-bryantDelta) bryantDelta) ∧
      ContinuousOn (bryantPicardSeq n).2 (Icc (-bryantDelta) bryantDelta) ∧
      (∀ τ ∈ Icc (-bryantDelta) bryantDelta,
        |(bryantPicardSeq n).1 τ - bryantC0| ≤ 1 ∧ |(bryantPicardSeq n).2 τ| ≤ bryantMC) := by
  have hδ := bryantDelta_spec.1
  have hδ1 := bryantDelta_spec.2.1
  have hPhi1_bd := bryantDelta_spec.2.2.2.2.2.1
  have hPhi2_bd := bryantDelta_spec.2.2.2.2.2.2.1
  have hMA : 0 < bryantMA := by dsimp [bryantMA]; linarith [bryantC0_pos]
  have hMC : 0 < bryantMC := by dsimp [bryantMC]; positivity
  intro n
  induction n with
  | zero =>
    refine ⟨continuousOn_const, continuousOn_const, fun _ _ => ⟨?_, ?_⟩⟩
    · simp [bryantPicardSeq]
    · simp only [bryantPicardSeq, abs_zero]
      exact hMC.le
  | succ n ih =>
    rcases ih with ⟨hAn, hCn, hbn⟩
    have hA1c : ContinuousOn (bryantPicardSeq (n + 1)).1 (Icc (-bryantDelta) bryantDelta) :=
      continuousOn_bryantPhi1 hAn hCn
    have hC1c : ContinuousOn (bryantPicardSeq (n + 1)).2 (Icc (-bryantDelta) bryantDelta) :=
      continuousOn_bryantPhi2 hA1c hCn
    have hA_le : ∀ τ ∈ Icc (-bryantDelta) bryantDelta, |(bryantPicardSeq n).1 τ| ≤ bryantMA := by
      intro τ hτ
      have h1 := (hbn τ hτ).1
      have h0 : 0 ≤ bryantC0 := bryantC0_pos.le
      calc |(bryantPicardSeq n).1 τ|
          ≤ |(bryantPicardSeq n).1 τ - bryantC0| + |bryantC0| := abs_le_abs_sub_add _ _
        _ ≤ 1 + bryantC0 := by rw [abs_of_nonneg h0]; linarith
        _ = bryantMA := by dsimp [bryantMA]; ring
    have hA1_bd : ∀ τ ∈ Icc (-bryantDelta) bryantDelta,
        |(bryantPicardSeq (n + 1)).1 τ - bryantC0| ≤ 1 := by
      intro τ hτ
      dsimp only [bryantPicardSeq, bryantPhi1]
      rw [add_sub_cancel_left, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hf : ContinuousOn (fun σ => (bryantPicardSeq n).2 σ - 3 * (bryantPicardSeq n).1 σ ^ 2 -
          σ * (bryantPicardSeq n).1 σ * (bryantPicardSeq n).2 σ)
          (Icc (-bryantDelta) bryantDelta) :=
        (hCn.sub (continuousOn_const.mul (hAn.pow 2))).sub
          ((continuousOn_id.mul hAn).mul hCn)
      have hbd : ∀ σ ∈ Icc (-bryantDelta) bryantDelta,
          |(bryantPicardSeq n).2 σ - 3 * (bryantPicardSeq n).1 σ ^ 2 -
            σ * (bryantPicardSeq n).1 σ * (bryantPicardSeq n).2 σ| ≤
          bryantMC + 3 * bryantMA ^ 2 + bryantDelta * bryantMA * bryantMC := by
        intro σ hσ
        have hAs := hA_le σ hσ
        have hCs := (hbn σ hσ).2
        have hσa : |σ| ≤ bryantDelta := abs_le.mpr hσ
        calc |(bryantPicardSeq n).2 σ - 3 * (bryantPicardSeq n).1 σ ^ 2 -
              σ * (bryantPicardSeq n).1 σ * (bryantPicardSeq n).2 σ|
            ≤ |(bryantPicardSeq n).2 σ| + |3 * (bryantPicardSeq n).1 σ ^ 2| +
              |σ * (bryantPicardSeq n).1 σ * (bryantPicardSeq n).2 σ| := by
                calc _ ≤ |(bryantPicardSeq n).2 σ - 3 * (bryantPicardSeq n).1 σ ^ 2| +
                    |σ * (bryantPicardSeq n).1 σ * (bryantPicardSeq n).2 σ| := abs_sub _ _
                  _ ≤ _ := by gcongr; exact abs_sub _ _
          _ = |(bryantPicardSeq n).2 σ| + 3 * |(bryantPicardSeq n).1 σ| ^ 2 +
              |σ| * |(bryantPicardSeq n).1 σ| * |(bryantPicardSeq n).2 σ| := by
                rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow, abs_mul, abs_mul]
          _ ≤ bryantMC + 3 * bryantMA ^ 2 + bryantDelta * bryantMA * bryantMC := by
                gcongr
      have hτa : |τ| ≤ bryantDelta := abs_le.mpr hτ
      have hint_bd : |∫ σ in (0 : ℝ)..τ,
          ((bryantPicardSeq n).2 σ - 3 * (bryantPicardSeq n).1 σ ^ 2 -
            σ * (bryantPicardSeq n).1 σ * (bryantPicardSeq n).2 σ)| ≤
          bryantDelta * (bryantMC + 3 * bryantMA ^ 2 + bryantDelta * bryantMA * bryantMC) := by
        let g := fun σ => (bryantPicardSeq n).2 σ - 3 * (bryantPicardSeq n).1 σ ^ 2 -
          σ * (bryantPicardSeq n).1 σ * (bryantPicardSeq n).2 σ
        have hsub : uIcc 0 τ ⊆ Icc (-bryantDelta) bryantDelta := fun σ hσ => by
          rcases le_total 0 τ with h | h
          · rw [uIcc_of_le h] at hσ
            exact ⟨by linarith [hδ, hσ.1], by linarith [hτ.2, hσ.2]⟩
          · rw [uIcc_of_ge h] at hσ
            exact ⟨by linarith [hτ.1, hσ.1], by linarith [hδ, hσ.2]⟩
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
          (C := bryantMC + 3 * bryantMA ^ 2 + bryantDelta * bryantMA * bryantMC)
          (fun σ hσ => by
            rw [Real.norm_eq_abs]
            exact hbd σ (hsub (uIoc_subset_uIcc hσ)))
        rw [Real.norm_eq_abs, sub_zero, mul_comm _ |τ|] at hnorm
        exact hnorm.trans (mul_le_mul_of_nonneg_right hτa (by positivity))
      calc (1 / 2 : ℝ) * |∫ σ in (0 : ℝ)..τ, _|
          ≤ (1 / 2 : ℝ) * (bryantDelta *
              (bryantMC + 3 * bryantMA ^ 2 + bryantDelta * bryantMA * bryantMC)) := by
            gcongr
        _ = (1 / 2 : ℝ) * bryantDelta *
              (bryantMC + 3 * bryantMA ^ 2 + bryantDelta * bryantMA * bryantMC) := by ring
        _ ≤ 1 := hPhi1_bd
    have hA1_le : ∀ τ ∈ Icc (-bryantDelta) bryantDelta,
        |(bryantPicardSeq (n + 1)).1 τ| ≤ bryantMA := by
      intro τ hτ
      have h1 := hA1_bd τ hτ
      have h0 : 0 ≤ bryantC0 := bryantC0_pos.le
      calc |(bryantPicardSeq (n + 1)).1 τ|
          ≤ |(bryantPicardSeq (n + 1)).1 τ - bryantC0| + |bryantC0| := abs_le_abs_sub_add _ _
        _ ≤ 1 + bryantC0 := by rw [abs_of_nonneg h0]; linarith
        _ = bryantMA := by dsimp [bryantMA]; ring
    refine ⟨hA1c, hC1c, fun τ hτ => ⟨hA1_bd τ hτ, ?_⟩⟩
    dsimp only [bryantPicardSeq, bryantPhi2]
    have hmap : ∀ θ ∈ Icc (0 : ℝ) 1, θ ^ 2 * τ ∈ Icc (-bryantDelta) bryantDelta := by
      intro θ hθ
      have hθ2 : 0 ≤ θ ^ 2 ∧ θ ^ 2 ≤ 1 := ⟨sq_nonneg θ, by nlinarith [hθ.1, hθ.2]⟩
      have hτa : |τ| ≤ bryantDelta := abs_le.mpr hτ
      rw [mem_Icc, ← abs_le, abs_mul, abs_of_nonneg hθ2.1]
      calc θ ^ 2 * |τ| ≤ 1 * bryantDelta := mul_le_mul hθ2.2 hτa (abs_nonneg τ) (by norm_num)
        _ = bryantDelta := one_mul _
    let F := fun θ : ℝ =>
      θ ^ 4 * (2 * (bryantPicardSeq (n + 1)).1 (θ ^ 2 * τ) ^ 2 +
        θ ^ 2 * τ * (bryantPicardSeq (n + 1)).1 (θ ^ 2 * τ) *
          (bryantPicardSeq n).2 (θ ^ 2 * τ))
    have hFc : ContinuousOn F (Icc 0 1) := by
      refine (continuous_pow 4).continuousOn.mul ?_
      have hc : Continuous (fun θ : ℝ => θ ^ 2 * τ) := (continuous_pow 2).mul continuous_const
      have hAc := hA1c.comp hc.continuousOn hmap
      have hCc := hCn.comp hc.continuousOn hmap
      exact (continuousOn_const.mul (hAc.pow 2)).add (((hc.continuousOn).mul hAc).mul hCc)
    have hFb : ∀ θ ∈ Icc (0 : ℝ) 1,
        |F θ| ≤ θ ^ 4 * (2 * bryantMA ^ 2) + θ ^ 6 * (bryantDelta * bryantMA * bryantMC) := by
      intro θ hθ
      have hθs := hmap θ hθ
      have hA1s := hA1_le _ hθs
      have hCs := (hbn _ hθs).2
      have hτa : |τ| ≤ bryantDelta := abs_le.mpr hτ
      have hθ4 : 0 ≤ θ ^ 4 := by positivity
      have h1 : |2 * (bryantPicardSeq (n + 1)).1 (θ ^ 2 * τ) ^ 2 +
          θ ^ 2 * τ * (bryantPicardSeq (n + 1)).1 (θ ^ 2 * τ) *
            (bryantPicardSeq n).2 (θ ^ 2 * τ)| ≤
          2 * bryantMA ^ 2 + θ ^ 2 * bryantDelta * bryantMA * bryantMC := by
        calc _ ≤ |2 * (bryantPicardSeq (n + 1)).1 (θ ^ 2 * τ) ^ 2| +
            |θ ^ 2 * τ * (bryantPicardSeq (n + 1)).1 (θ ^ 2 * τ) *
              (bryantPicardSeq n).2 (θ ^ 2 * τ)| := abs_add_le _ _
          _ = 2 * |(bryantPicardSeq (n + 1)).1 (θ ^ 2 * τ)| ^ 2 +
              θ ^ 2 * |τ| * |(bryantPicardSeq (n + 1)).1 (θ ^ 2 * τ)| *
                |(bryantPicardSeq n).2 (θ ^ 2 * τ)| := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow, abs_mul, abs_mul,
                abs_mul, abs_of_nonneg (sq_nonneg θ)]
          _ ≤ 2 * bryantMA ^ 2 + θ ^ 2 * bryantDelta * bryantMA * bryantMC := by gcongr
      dsimp only [F]
      rw [abs_mul, abs_of_nonneg hθ4]
      calc θ ^ 4 * _ ≤ θ ^ 4 * (2 * bryantMA ^ 2 + θ ^ 2 * bryantDelta * bryantMA * bryantMC) :=
            mul_le_mul_of_nonneg_left h1 hθ4
        _ = θ ^ 4 * (2 * bryantMA ^ 2) + θ ^ 6 * (bryantDelta * bryantMA * bryantMC) := by ring
    have hnorm : |∫ θ in (0 : ℝ)..1, F θ| ≤ ∫ θ in (0 : ℝ)..1, |F θ| :=
      intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    have hmono : ∫ θ in (0 : ℝ)..1, |F θ| ≤ ∫ θ in (0 : ℝ)..1,
        (θ ^ 4 * (2 * bryantMA ^ 2) + θ ^ 6 * (bryantDelta * bryantMA * bryantMC)) := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        (hFc.abs.intervalIntegrable_of_Icc (by norm_num))
        (((continuous_pow 4 |>.mul continuous_const).add
          (continuous_pow 6 |>.mul continuous_const)).intervalIntegrable 0 1) hFb
    have hint_rhs : ∫ θ in (0 : ℝ)..1,
        (θ ^ 4 * (2 * bryantMA ^ 2) + θ ^ 6 * (bryantDelta * bryantMA * bryantMC)) =
        (2 / 5 : ℝ) * bryantMA ^ 2 + (1 / 7 : ℝ) * bryantDelta * bryantMA * bryantMC := by
      have hi4 : ∫ θ in (0 : ℝ)..1, (θ : ℝ) ^ 4 = 1 / 5 := by rw [integral_pow]; norm_num
      have hi6 : ∫ θ in (0 : ℝ)..1, (θ : ℝ) ^ 6 = 1 / 7 := by rw [integral_pow]; norm_num
      rw [intervalIntegral.integral_add (f := fun θ : ℝ => θ ^ 4 * (2 * bryantMA ^ 2))
          (g := fun θ : ℝ => θ ^ 6 * (bryantDelta * bryantMA * bryantMC))
          ((continuous_pow 4 |>.mul continuous_const).intervalIntegrable 0 1)
          ((continuous_pow 6 |>.mul continuous_const).intervalIntegrable 0 1),
        intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, hi4, hi6]
      ring
    change |∫ θ in (0 : ℝ)..1, F θ| ≤ bryantMC
    calc |∫ θ in (0 : ℝ)..1, F θ| ≤ ∫ θ in (0 : ℝ)..1, |F θ| := hnorm
      _ ≤ ∫ θ in (0 : ℝ)..1,
            (θ ^ 4 * (2 * bryantMA ^ 2) + θ ^ 6 * (bryantDelta * bryantMA * bryantMC)) := hmono
      _ = (2 / 5 : ℝ) * bryantMA ^ 2 + (1 / 7 : ℝ) * bryantDelta * bryantMA * bryantMC := hint_rhs
      _ ≤ (2 / 5 : ℝ) * bryantMA ^ 2 + 1 := by linarith
      _ = bryantMC := rfl

private lemma bryantPhi_lip {A₁ C₁ A₂ C₂ : ℝ → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hA₁c : ContinuousOn A₁ (Icc (-bryantDelta) bryantDelta))
    (hC₁c : ContinuousOn C₁ (Icc (-bryantDelta) bryantDelta))
    (hA₂c : ContinuousOn A₂ (Icc (-bryantDelta) bryantDelta))
    (hC₂c : ContinuousOn C₂ (Icc (-bryantDelta) bryantDelta))
    (hA₁b : ∀ τ ∈ Icc (-bryantDelta) bryantDelta, |A₁ τ| ≤ bryantMA)
    (hC₁b : ∀ τ ∈ Icc (-bryantDelta) bryantDelta, |C₁ τ| ≤ bryantMC)
    (hA₂b : ∀ τ ∈ Icc (-bryantDelta) bryantDelta, |A₂ τ| ≤ bryantMA)
    (hC₂b : ∀ τ ∈ Icc (-bryantDelta) bryantDelta, |C₂ τ| ≤ bryantMC)
    (hdiff : ∀ τ ∈ Icc (-bryantDelta) bryantDelta, |A₁ τ - A₂ τ| + |C₁ τ - C₂ τ| ≤ D) :
    ∀ τ ∈ Icc (-bryantDelta) bryantDelta,
      |bryantPhi1 A₁ C₁ τ - bryantPhi1 A₂ C₂ τ| +
      |bryantPhi2 (bryantPhi1 A₁ C₁) C₁ τ - bryantPhi2 (bryantPhi1 A₂ C₂) C₂ τ| ≤
        (1 / 2 : ℝ) * D := by
  have hδ := bryantDelta_spec.1
  have hMA : 0 < bryantMA := by dsimp [bryantMA]; linarith [bryantC0_pos]
  have hMC : 0 < bryantMC := by dsimp [bryantMC]; positivity
  have hK_contr := bryantDelta_spec.2.2.2.2.2.2.2
  let K1 := (1 / 2 : ℝ) * bryantDelta *
    (1 + 6 * bryantMA + bryantDelta * bryantMC + bryantDelta * bryantMA)
  have hPhi1_diff : ∀ τ ∈ Icc (-bryantDelta) bryantDelta,
      |bryantPhi1 A₁ C₁ τ - bryantPhi1 A₂ C₂ τ| ≤ K1 * D := by
    intro τ hτ
    have hsub : uIcc 0 τ ⊆ Icc (-bryantDelta) bryantDelta := fun σ hσ => by
      rcases le_total 0 τ with h | h
      · rw [uIcc_of_le h] at hσ; exact ⟨by linarith [hδ, hσ.1], by linarith [hτ.2, hσ.2]⟩
      · rw [uIcc_of_ge h] at hσ; exact ⟨by linarith [hτ.1, hσ.1], by linarith [hδ, hσ.2]⟩
    have hInt₁ : IntervalIntegrable (fun σ => C₁ σ - 3 * A₁ σ ^ 2 - σ * A₁ σ * C₁ σ) volume 0 τ :=
      (((hC₁c.sub (continuousOn_const.mul (hA₁c.pow 2))).sub
        ((continuousOn_id.mul hA₁c).mul hC₁c)).mono hsub).intervalIntegrable
    have hInt₂ : IntervalIntegrable (fun σ => C₂ σ - 3 * A₂ σ ^ 2 - σ * A₂ σ * C₂ σ) volume 0 τ :=
      (((hC₂c.sub (continuousOn_const.mul (hA₂c.pow 2))).sub
        ((continuousOn_id.mul hA₂c).mul hC₂c)).mono hsub).intervalIntegrable
    dsimp only [bryantPhi1]
    rw [show (bryantC0 + 1 / 2 * ∫ σ in (0 : ℝ)..τ, (C₁ σ - 3 * A₁ σ ^ 2 - σ * A₁ σ * C₁ σ)) -
        (bryantC0 + 1 / 2 * ∫ σ in (0 : ℝ)..τ, (C₂ σ - 3 * A₂ σ ^ 2 - σ * A₂ σ * C₂ σ)) =
        1 / 2 * ∫ σ in (0 : ℝ)..τ, ((C₁ σ - 3 * A₁ σ ^ 2 - σ * A₁ σ * C₁ σ) -
          (C₂ σ - 3 * A₂ σ ^ 2 - σ * A₂ σ * C₂ σ)) by
      rw [add_sub_add_left_eq_sub, ← mul_sub, ← intervalIntegral.integral_sub hInt₁ hInt₂]]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hbd : ∀ σ ∈ Icc (-bryantDelta) bryantDelta,
        |(C₁ σ - 3 * A₁ σ ^ 2 - σ * A₁ σ * C₁ σ) -
          (C₂ σ - 3 * A₂ σ ^ 2 - σ * A₂ σ * C₂ σ)| ≤
        (1 + 6 * bryantMA + bryantDelta * bryantMC + bryantDelta * bryantMA) * D := by
      intro σ hσ
      have hσa : |σ| ≤ bryantDelta := abs_le.mpr hσ
      have hA1 := hA₁b σ hσ
      have hC1 := hC₁b σ hσ
      have hA2 := hA₂b σ hσ
      have hds := hdiff σ hσ
      have hdA : |A₁ σ - A₂ σ| ≤ D := by linarith [abs_nonneg (C₁ σ - C₂ σ)]
      have hdC : |C₁ σ - C₂ σ| ≤ D := by linarith [abs_nonneg (A₁ σ - A₂ σ)]
      have heq : (C₁ σ - 3 * A₁ σ ^ 2 - σ * A₁ σ * C₁ σ) -
          (C₂ σ - 3 * A₂ σ ^ 2 - σ * A₂ σ * C₂ σ) =
          (C₁ σ - C₂ σ) - 3 * (A₁ σ + A₂ σ) * (A₁ σ - A₂ σ) -
            σ * (A₁ σ - A₂ σ) * C₁ σ - σ * A₂ σ * (C₁ σ - C₂ σ) := by ring
      rw [heq]
      calc |(C₁ σ - C₂ σ) - 3 * (A₁ σ + A₂ σ) * (A₁ σ - A₂ σ) -
              σ * (A₁ σ - A₂ σ) * C₁ σ - σ * A₂ σ * (C₁ σ - C₂ σ)|
          ≤ |C₁ σ - C₂ σ| + |3 * (A₁ σ + A₂ σ) * (A₁ σ - A₂ σ)| +
              |σ * (A₁ σ - A₂ σ) * C₁ σ| + |σ * A₂ σ * (C₁ σ - C₂ σ)| := by
            calc _ ≤ |(C₁ σ - C₂ σ) - 3 * (A₁ σ + A₂ σ) * (A₁ σ - A₂ σ) -
                  σ * (A₁ σ - A₂ σ) * C₁ σ| + |σ * A₂ σ * (C₁ σ - C₂ σ)| := abs_sub _ _
              _ ≤ |(C₁ σ - C₂ σ) - 3 * (A₁ σ + A₂ σ) * (A₁ σ - A₂ σ)| +
                  |σ * (A₁ σ - A₂ σ) * C₁ σ| + |σ * A₂ σ * (C₁ σ - C₂ σ)| := by
                    gcongr; exact abs_sub _ _
              _ ≤ _ := by gcongr; exact abs_sub _ _
        _ = |C₁ σ - C₂ σ| + 3 * |A₁ σ + A₂ σ| * |A₁ σ - A₂ σ| +
              |σ| * |A₁ σ - A₂ σ| * |C₁ σ| + |σ| * |A₂ σ| * |C₁ σ - C₂ σ| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_mul, abs_mul,
              abs_mul, abs_mul]
        _ ≤ D + 3 * (2 * bryantMA) * D + bryantDelta * D * bryantMC +
              bryantDelta * bryantMA * D := by
            have hsum : |A₁ σ + A₂ σ| ≤ 2 * bryantMA :=
              (abs_add_le _ _).trans (by linarith)
            gcongr
        _ = (1 + 6 * bryantMA + bryantDelta * bryantMC + bryantDelta * bryantMA) * D := by ring
    have hτa : |τ| ≤ bryantDelta := abs_le.mpr hτ
    have hsub : uIcc 0 τ ⊆ Icc (-bryantDelta) bryantDelta := fun σ hσ => by
      rcases le_total 0 τ with h | h
      · rw [uIcc_of_le h] at hσ; exact ⟨by linarith [hδ, hσ.1], by linarith [hτ.2, hσ.2]⟩
      · rw [uIcc_of_ge h] at hσ; exact ⟨by linarith [hτ.1, hσ.1], by linarith [hδ, hσ.2]⟩
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (1 + 6 * bryantMA + bryantDelta * bryantMC + bryantDelta * bryantMA) * D)
      (fun σ hσ => by rw [Real.norm_eq_abs]; exact hbd σ (hsub (uIoc_subset_uIcc hσ)))
    rw [Real.norm_eq_abs, sub_zero, mul_comm _ |τ|] at hnorm
    have hint_le : |∫ σ in (0 : ℝ)..τ, _| ≤
        bryantDelta *
          ((1 + 6 * bryantMA + bryantDelta * bryantMC + bryantDelta * bryantMA) * D) :=
      hnorm.trans (mul_le_mul_of_nonneg_right hτa (by positivity))
    calc (1 / 2 : ℝ) * |∫ σ in (0 : ℝ)..τ, _|
        ≤ (1 / 2 : ℝ) * (bryantDelta *
            ((1 + 6 * bryantMA + bryantDelta * bryantMC + bryantDelta * bryantMA) * D)) := by
          gcongr
      _ = K1 * D := by dsimp [K1]; ring
  have hPhi1_bd : ∀ (A C : ℝ → ℝ),
      ContinuousOn A (Icc (-bryantDelta) bryantDelta) →
      ContinuousOn C (Icc (-bryantDelta) bryantDelta) →
      (∀ τ ∈ Icc (-bryantDelta) bryantDelta, |A τ| ≤ bryantMA) →
      (∀ τ ∈ Icc (-bryantDelta) bryantDelta, |C τ| ≤ bryantMC) →
      ∀ τ ∈ Icc (-bryantDelta) bryantDelta, |bryantPhi1 A C τ| ≤ bryantMA := by
    intro A C hAc hCc hAb hCb τ hτ
    have hdiff_c0 : |bryantPhi1 A C τ - bryantC0| ≤ 1 := by
      dsimp only [bryantPhi1]
      rw [add_sub_cancel_left, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hsub : uIcc 0 τ ⊆ Icc (-bryantDelta) bryantDelta := fun σ hσ => by
        rcases le_total 0 τ with h | h
        · rw [uIcc_of_le h] at hσ; exact ⟨by linarith [hδ, hσ.1], by linarith [hτ.2, hσ.2]⟩
        · rw [uIcc_of_ge h] at hσ; exact ⟨by linarith [hτ.1, hσ.1], by linarith [hδ, hσ.2]⟩
      have hbd : ∀ σ ∈ Icc (-bryantDelta) bryantDelta,
          |C σ - 3 * A σ ^ 2 - σ * A σ * C σ| ≤
            bryantMC + 3 * bryantMA ^ 2 + bryantDelta * bryantMA * bryantMC := by
        intro σ hσ
        have hAs := hAb σ hσ; have hCs := hCb σ hσ; have hσa : |σ| ≤ bryantDelta := abs_le.mpr hσ
        calc |C σ - 3 * A σ ^ 2 - σ * A σ * C σ|
            ≤ |C σ| + |3 * A σ ^ 2| + |σ * A σ * C σ| := by
              calc _ ≤ |C σ - 3 * A σ ^ 2| + |σ * A σ * C σ| := abs_sub _ _
                _ ≤ _ := by gcongr; exact abs_sub _ _
          _ = |C σ| + 3 * |A σ| ^ 2 + |σ| * |A σ| * |C σ| := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow, abs_mul, abs_mul]
          _ ≤ _ := by gcongr
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
        (C := bryantMC + 3 * bryantMA ^ 2 + bryantDelta * bryantMA * bryantMC)
        (fun σ hσ => by rw [Real.norm_eq_abs]; exact hbd σ (hsub (uIoc_subset_uIcc hσ)))
      rw [Real.norm_eq_abs, sub_zero, mul_comm _ |τ|] at hnorm
      have hτa : |τ| ≤ bryantDelta := abs_le.mpr hτ
      have h1 : (1 / 2 : ℝ) * |∫ σ in (0 : ℝ)..τ, (C σ - 3 * A σ ^ 2 - σ * A σ * C σ)| ≤
          (1 / 2 : ℝ) * bryantDelta *
            (bryantMC + 3 * bryantMA ^ 2 + bryantDelta * bryantMA * bryantMC) := by
        have h2 := hnorm.trans (mul_le_mul_of_nonneg_right hτa (by positivity))
        linarith
      exact h1.trans bryantDelta_spec.2.2.2.2.2.1
    calc |bryantPhi1 A C τ| ≤ |bryantPhi1 A C τ - bryantC0| + |bryantC0| :=
          abs_le_abs_sub_add _ _
      _ ≤ 1 + bryantC0 := by rw [abs_of_nonneg bryantC0_pos.le]; linarith
      _ = bryantMA := by dsimp [bryantMA]; ring
  intro τ hτ
  have h1 := hPhi1_diff τ hτ
  have hA₁'b := hPhi1_bd A₁ C₁ hA₁c hC₁c hA₁b hC₁b
  have hA₂'b := hPhi1_bd A₂ C₂ hA₂c hC₂c hA₂b hC₂b
  have hA₁'c := continuousOn_bryantPhi1 hA₁c hC₁c
  have hA₂'c := continuousOn_bryantPhi1 hA₂c hC₂c
  have hPhi2_diff :
      |bryantPhi2 (bryantPhi1 A₁ C₁) C₁ τ - bryantPhi2 (bryantPhi1 A₂ C₂) C₂ τ| ≤
        (((4 / 5 : ℝ) * bryantMA + (1 / 5 : ℝ) * bryantDelta * bryantMC) * K1 +
          (1 / 5 : ℝ) * bryantDelta * bryantMA) * D := by
    let A₁' := bryantPhi1 A₁ C₁
    let A₂' := bryantPhi1 A₂ C₂
    have hmap : ∀ θ ∈ Icc (0 : ℝ) 1, θ ^ 2 * τ ∈ Icc (-bryantDelta) bryantDelta := fun θ hθ => by
      have hθ2 : 0 ≤ θ ^ 2 ∧ θ ^ 2 ≤ 1 := ⟨sq_nonneg θ, by nlinarith [hθ.1, hθ.2]⟩
      have hτa : |τ| ≤ bryantDelta := abs_le.mpr hτ
      rw [mem_Icc, ← abs_le, abs_mul, abs_of_nonneg hθ2.1]
      calc θ ^ 2 * |τ| ≤ 1 * bryantDelta := mul_le_mul hθ2.2 hτa (abs_nonneg τ) (by norm_num)
        _ = bryantDelta := one_mul _
    let F₁ := fun θ : ℝ =>
      θ ^ 4 * (2 * A₁' (θ ^ 2 * τ) ^ 2 + θ ^ 2 * τ * A₁' (θ ^ 2 * τ) * C₁ (θ ^ 2 * τ))
    let F₂ := fun θ : ℝ =>
      θ ^ 4 * (2 * A₂' (θ ^ 2 * τ) ^ 2 + θ ^ 2 * τ * A₂' (θ ^ 2 * τ) * C₂ (θ ^ 2 * τ))
    have hF₁c : ContinuousOn F₁ (Icc 0 1) := by
      refine (continuous_pow 4).continuousOn.mul ?_
      have hc : Continuous (fun θ : ℝ => θ ^ 2 * τ) := (continuous_pow 2).mul continuous_const
      exact (continuousOn_const.mul ((hA₁'c.comp hc.continuousOn hmap).pow 2)).add
        (((hc.continuousOn).mul (hA₁'c.comp hc.continuousOn hmap)).mul
          (hC₁c.comp hc.continuousOn hmap))
    have hF₂c : ContinuousOn F₂ (Icc 0 1) := by
      refine (continuous_pow 4).continuousOn.mul ?_
      have hc : Continuous (fun θ : ℝ => θ ^ 2 * τ) := (continuous_pow 2).mul continuous_const
      exact (continuousOn_const.mul ((hA₂'c.comp hc.continuousOn hmap).pow 2)).add
        (((hc.continuousOn).mul (hA₂'c.comp hc.continuousOn hmap)).mul
          (hC₂c.comp hc.continuousOn hmap))
    have hsub : bryantPhi2 A₁' C₁ τ - bryantPhi2 A₂' C₂ τ = ∫ θ in (0 : ℝ)..1, (F₁ θ - F₂ θ) :=
      (intervalIntegral.integral_sub (hF₁c.intervalIntegrable_of_Icc (by norm_num))
        (hF₂c.intervalIntegrable_of_Icc (by norm_num))).symm
    rw [hsub]
    have hbd : ∀ θ ∈ Icc (0 : ℝ) 1, |F₁ θ - F₂ θ| ≤
        θ ^ 4 * ((4 * bryantMA + bryantDelta * bryantMC) * (K1 * D) +
          bryantDelta * bryantMA * D) := by
      intro θ hθ
      have hθs := hmap θ hθ
      have hθ2 : θ ^ 2 ≤ 1 := by nlinarith [hθ.1, hθ.2]
      have hτa : |τ| ≤ bryantDelta := abs_le.mpr hτ
      have hA1s := hA₁'b _ hθs; have hA2s := hA₂'b _ hθs
      have hC1s := hC₁b _ hθs
      have hdA' : |A₁' (θ ^ 2 * τ) - A₂' (θ ^ 2 * τ)| ≤ K1 * D := hPhi1_diff _ hθs
      have hdC : |C₁ (θ ^ 2 * τ) - C₂ (θ ^ 2 * τ)| ≤ D := by
        linarith [hdiff _ hθs, abs_nonneg (A₁ (θ ^ 2 * τ) - A₂ (θ ^ 2 * τ))]
      have heq : F₁ θ - F₂ θ = θ ^ 4 *
          (2 * (A₁' (θ ^ 2 * τ) + A₂' (θ ^ 2 * τ)) * (A₁' (θ ^ 2 * τ) - A₂' (θ ^ 2 * τ)) +
            θ ^ 2 * τ * (A₁' (θ ^ 2 * τ) - A₂' (θ ^ 2 * τ)) * C₁ (θ ^ 2 * τ) +
            θ ^ 2 * τ * A₂' (θ ^ 2 * τ) * (C₁ (θ ^ 2 * τ) - C₂ (θ ^ 2 * τ))) := by
        dsimp only [F₁, F₂]; ring
      rw [heq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ θ ^ 4)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hsum : |A₁' (θ ^ 2 * τ) + A₂' (θ ^ 2 * τ)| ≤ 2 * bryantMA :=
        (abs_add_le _ _).trans (by linarith)
      have hθ2_nn : 0 ≤ θ ^ 2 := sq_nonneg θ
      calc |2 * (A₁' (θ ^ 2 * τ) + A₂' (θ ^ 2 * τ)) * (A₁' (θ ^ 2 * τ) - A₂' (θ ^ 2 * τ)) +
              θ ^ 2 * τ * (A₁' (θ ^ 2 * τ) - A₂' (θ ^ 2 * τ)) * C₁ (θ ^ 2 * τ) +
              θ ^ 2 * τ * A₂' (θ ^ 2 * τ) * (C₁ (θ ^ 2 * τ) - C₂ (θ ^ 2 * τ))|
          ≤ |2 * (A₁' (θ ^ 2 * τ) + A₂' (θ ^ 2 * τ)) * (A₁' (θ ^ 2 * τ) - A₂' (θ ^ 2 * τ))| +
              |θ ^ 2 * τ * (A₁' (θ ^ 2 * τ) - A₂' (θ ^ 2 * τ)) * C₁ (θ ^ 2 * τ)| +
              |θ ^ 2 * τ * A₂' (θ ^ 2 * τ) * (C₁ (θ ^ 2 * τ) - C₂ (θ ^ 2 * τ))| := by
            calc _ ≤ |2 * (A₁' (θ ^ 2 * τ) + A₂' (θ ^ 2 * τ)) *
                    (A₁' (θ ^ 2 * τ) - A₂' (θ ^ 2 * τ)) +
                  θ ^ 2 * τ * (A₁' (θ ^ 2 * τ) - A₂' (θ ^ 2 * τ)) * C₁ (θ ^ 2 * τ)| + _ :=
                abs_add_le _ _
              _ ≤ _ := by gcongr; exact abs_add_le _ _
        _ = 2 * |A₁' (θ ^ 2 * τ) + A₂' (θ ^ 2 * τ)| * |A₁' (θ ^ 2 * τ) - A₂' (θ ^ 2 * τ)| +
              θ ^ 2 * |τ| * |A₁' (θ ^ 2 * τ) - A₂' (θ ^ 2 * τ)| * |C₁ (θ ^ 2 * τ)| +
              θ ^ 2 * |τ| * |A₂' (θ ^ 2 * τ)| * |C₁ (θ ^ 2 * τ) - C₂ (θ ^ 2 * τ)| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_mul,
              abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hθ2_nn]
        _ ≤ 2 * (2 * bryantMA) * (K1 * D) + 1 * bryantDelta * (K1 * D) * bryantMC +
              1 * bryantDelta * bryantMA * D := by gcongr
        _ = (4 * bryantMA + bryantDelta * bryantMC) * (K1 * D) +
              bryantDelta * bryantMA * D := by ring
    have hnorm : |∫ θ in (0 : ℝ)..1, (F₁ θ - F₂ θ)| ≤ ∫ θ in (0 : ℝ)..1, |F₁ θ - F₂ θ| :=
      intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    have hmono : ∫ θ in (0 : ℝ)..1, |F₁ θ - F₂ θ| ≤ ∫ θ in (0 : ℝ)..1,
        θ ^ 4 * ((4 * bryantMA + bryantDelta * bryantMC) * (K1 * D) +
          bryantDelta * bryantMA * D) :=
      intervalIntegral.integral_mono_on (by norm_num)
        ((hF₁c.sub hF₂c).abs.intervalIntegrable_of_Icc (by norm_num))
        ((continuous_pow 4 |>.mul continuous_const).intervalIntegrable 0 1) hbd
    have hi4 : ∫ θ in (0 : ℝ)..1, (θ : ℝ) ^ 4 = 1 / 5 := by rw [integral_pow]; norm_num
    rw [intervalIntegral.integral_mul_const, hi4] at hmono
    have hlin : ((4 * bryantMA + bryantDelta * bryantMC) * (K1 * D) +
        bryantDelta * bryantMA * D) * (1 / 5 : ℝ) =
        (((4 / 5 : ℝ) * bryantMA + (1 / 5 : ℝ) * bryantDelta * bryantMC) * K1 +
          (1 / 5 : ℝ) * bryantDelta * bryantMA) * D := by ring
    linarith
  have hsum_le : K1 * D + (((4 / 5 : ℝ) * bryantMA + (1 / 5 : ℝ) * bryantDelta * bryantMC) * K1 +
      (1 / 5 : ℝ) * bryantDelta * bryantMA) * D =
      ((1 + ((4 / 5 : ℝ) * bryantMA + (1 / 5 : ℝ) * bryantDelta * bryantMC)) * K1 +
        (1 / 5 : ℝ) * bryantDelta * bryantMA) * D := by ring
  have hcontr : ((1 + ((4 / 5 : ℝ) * bryantMA + (1 / 5 : ℝ) * bryantDelta * bryantMC)) * K1 +
      (1 / 5 : ℝ) * bryantDelta * bryantMA) * D ≤ (1 / 2 : ℝ) * D :=
    mul_le_mul_of_nonneg_right hK_contr hD
  linarith

private lemma bryantPicardSeq_geom :
    ∀ n : ℕ, ∀ τ ∈ Icc (-bryantDelta) bryantDelta,
      |(bryantPicardSeq (n + 1)).1 τ - (bryantPicardSeq n).1 τ| +
      |(bryantPicardSeq (n + 1)).2 τ - (bryantPicardSeq n).2 τ| ≤
        (1 / 2 : ℝ) ^ n * (1 + bryantMC) := by
  have hMA : 0 < bryantMA := by dsimp [bryantMA]; linarith [bryantC0_pos]
  have hMC : 0 < bryantMC := by dsimp [bryantMC]; positivity
  intro n
  induction n with
  | zero =>
    intro τ hτ
    have hb1 := (bryantPicardSeq_continuousOn_and_bounds 1).2.2 τ hτ
    simp only [pow_zero, one_mul, bryantPicardSeq, sub_zero] at hb1 ⊢
    linarith [hb1.1, hb1.2]
  | succ n ih =>
    intro τ hτ
    have hn := bryantPicardSeq_continuousOn_and_bounds n
    have hn1 := bryantPicardSeq_continuousOn_and_bounds (n + 1)
    have hAnb : ∀ σ ∈ Icc (-bryantDelta) bryantDelta, |(bryantPicardSeq n).1 σ| ≤ bryantMA := by
      intro σ hσ
      calc |(bryantPicardSeq n).1 σ|
          ≤ |(bryantPicardSeq n).1 σ - bryantC0| + |bryantC0| := abs_le_abs_sub_add _ _
        _ ≤ 1 + bryantC0 := by rw [abs_of_nonneg bryantC0_pos.le]; linarith [(hn.2.2 σ hσ).1]
        _ = bryantMA := by dsimp [bryantMA]; ring
    have hAn1b : ∀ σ ∈ Icc (-bryantDelta) bryantDelta,
        |(bryantPicardSeq (n + 1)).1 σ| ≤ bryantMA := by
      intro σ hσ
      calc |(bryantPicardSeq (n + 1)).1 σ|
          ≤ |(bryantPicardSeq (n + 1)).1 σ - bryantC0| + |bryantC0| := abs_le_abs_sub_add _ _
        _ ≤ 1 + bryantC0 := by rw [abs_of_nonneg bryantC0_pos.le]; linarith [(hn1.2.2 σ hσ).1]
        _ = bryantMA := by dsimp [bryantMA]; ring
    have hstep := bryantPhi_lip (D := (1 / 2 : ℝ) ^ n * (1 + bryantMC)) (by positivity)
      hn1.1 hn1.2.1 hn.1 hn.2.1 hAn1b (fun σ hσ => (hn1.2.2 σ hσ).2)
      hAnb (fun σ hσ => (hn.2.2 σ hσ).2) ih τ hτ
    rw [pow_succ']
    calc |(bryantPicardSeq (n + 2)).1 τ - (bryantPicardSeq (n + 1)).1 τ| +
          |(bryantPicardSeq (n + 2)).2 τ - (bryantPicardSeq (n + 1)).2 τ|
        ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * (1 + bryantMC)) := hstep
      _ = 1 / 2 * (1 / 2) ^ n * (1 + bryantMC) := by ring

private noncomputable def bryantA (τ : ℝ) : ℝ :=
  limUnder atTop (fun n => (bryantPicardSeq n).1 τ)

private noncomputable def bryantC (τ : ℝ) : ℝ :=
  limUnder atTop (fun n => (bryantPicardSeq n).2 τ)

private lemma bryantPicardSeq_tendsto :
    ∀ τ ∈ Icc (-bryantDelta) bryantDelta,
      Tendsto (fun n => (bryantPicardSeq n).1 τ) atTop (𝓝 (bryantA τ)) ∧
      Tendsto (fun n => (bryantPicardSeq n).2 τ) atTop (𝓝 (bryantC τ)) := by
  have hMC : 0 < bryantMC := by dsimp [bryantMC]; positivity
  intro τ hτ
  have hc1 : CauchySeq (fun n => (bryantPicardSeq n).1 τ) := by
    refine cauchySeq_of_le_geometric (1 / 2 : ℝ) (1 + bryantMC) (by norm_num) fun n => ?_
    rw [Real.dist_eq, abs_sub_comm]
    exact ((bryantPicardSeq_geom n τ hτ).trans' (le_add_of_nonneg_right (abs_nonneg _))).trans_eq
      (mul_comm _ _)
  have hc2 : CauchySeq (fun n => (bryantPicardSeq n).2 τ) := by
    refine cauchySeq_of_le_geometric (1 / 2 : ℝ) (1 + bryantMC) (by norm_num) fun n => ?_
    rw [Real.dist_eq, abs_sub_comm]
    exact ((bryantPicardSeq_geom n τ hτ).trans' (le_add_of_nonneg_left (abs_nonneg _))).trans_eq
      (mul_comm _ _)
  obtain ⟨l₁, hl₁⟩ := cauchySeq_tendsto_of_complete hc1
  obtain ⟨l₂, hl₂⟩ := cauchySeq_tendsto_of_complete hc2
  exact ⟨by dsimp [bryantA]; rw [hl₁.limUnder_eq]; exact hl₁,
    by dsimp [bryantC]; rw [hl₂.limUnder_eq]; exact hl₂⟩

private lemma bryantPicardSeq_dist_le :
    ∀ n : ℕ, ∀ τ ∈ Icc (-bryantDelta) bryantDelta,
      |(bryantPicardSeq n).1 τ - bryantA τ| ≤ 2 * (1 + bryantMC) * (1 / 2 : ℝ) ^ n ∧
      |(bryantPicardSeq n).2 τ - bryantC τ| ≤ 2 * (1 + bryantMC) * (1 / 2 : ℝ) ^ n := by
  have hMC : 0 < bryantMC := by dsimp [bryantMC]; positivity
  intro n τ hτ
  have h1 := dist_le_of_le_geometric_two_of_tendsto (C := 2 * (1 + bryantMC))
    (fun m => by
      rw [Real.dist_eq, abs_sub_comm, show 2 * (1 + bryantMC) / 2 / 2 ^ m =
        (1 / 2 : ℝ) ^ m * (1 + bryantMC) by rw [one_div, inv_pow]; ring]
      exact le_of_add_le_of_nonneg_left (bryantPicardSeq_geom m τ hτ) (abs_nonneg _))
    (bryantPicardSeq_tendsto τ hτ).1 n
  have h2 := dist_le_of_le_geometric_two_of_tendsto (C := 2 * (1 + bryantMC))
    (fun m => by
      rw [Real.dist_eq, abs_sub_comm, show 2 * (1 + bryantMC) / 2 / 2 ^ m =
        (1 / 2 : ℝ) ^ m * (1 + bryantMC) by rw [one_div, inv_pow]; ring]
      exact le_of_add_le_of_nonneg_right (bryantPicardSeq_geom m τ hτ) (abs_nonneg _))
    (bryantPicardSeq_tendsto τ hτ).2 n
  rw [Real.dist_eq] at h1 h2
  refine ⟨?_, ?_⟩
  · simpa [one_div, inv_pow, div_eq_mul_inv] using h1
  · simpa [one_div, inv_pow, div_eq_mul_inv] using h2

private lemma bryantAC_continuousOn :
    ContinuousOn bryantA (Icc (-bryantDelta) bryantDelta) ∧
    ContinuousOn bryantC (Icc (-bryantDelta) bryantDelta) ∧
    (∀ τ ∈ Icc (-bryantDelta) bryantDelta,
      |bryantA τ - bryantC0| ≤ 1 ∧ |bryantA τ| ≤ bryantMA ∧ |bryantC τ| ≤ bryantMC) := by
  have hMC : 0 < bryantMC := by dsimp [bryantMC]; positivity
  have htuA : TendstoUniformlyOn (fun n τ => (bryantPicardSeq n).1 τ) bryantA atTop
      (Icc (-bryantDelta) bryantDelta) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hlim : Tendsto (fun n : ℕ => 2 * (1 + bryantMC) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 * (1 + bryantMC))
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hε))
    refine eventually_atTop.mpr ⟨N, fun n hn τ hτ => ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    exact lt_of_le_of_lt (bryantPicardSeq_dist_le n τ hτ).1 (hN n hn)
  have htuC : TendstoUniformlyOn (fun n τ => (bryantPicardSeq n).2 τ) bryantC atTop
      (Icc (-bryantDelta) bryantDelta) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hlim : Tendsto (fun n : ℕ => 2 * (1 + bryantMC) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 * (1 + bryantMC))
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hε))
    refine eventually_atTop.mpr ⟨N, fun n hn τ hτ => ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    exact lt_of_le_of_lt (bryantPicardSeq_dist_le n τ hτ).2 (hN n hn)
  have hAc : ContinuousOn bryantA (Icc (-bryantDelta) bryantDelta) :=
    htuA.continuousOn
      (Eventually.of_forall fun n => (bryantPicardSeq_continuousOn_and_bounds n).1).frequently
  have hCc : ContinuousOn bryantC (Icc (-bryantDelta) bryantDelta) :=
    htuC.continuousOn
      (Eventually.of_forall fun n => (bryantPicardSeq_continuousOn_and_bounds n).2.1).frequently
  refine ⟨hAc, hCc, fun τ hτ => ?_⟩
  have hlim := bryantPicardSeq_tendsto τ hτ
  have hA0 : |bryantA τ - bryantC0| ≤ 1 := by
    have ht : Tendsto (fun n => |(bryantPicardSeq n).1 τ - bryantC0|) atTop
        (𝓝 |bryantA τ - bryantC0|) :=
      (continuous_abs.comp (continuous_id.sub continuous_const)).tendsto _ |>.comp hlim.1
    exact le_of_tendsto ht (Eventually.of_forall fun n =>
      ((bryantPicardSeq_continuousOn_and_bounds n).2.2 τ hτ).1)
  have hCb : |bryantC τ| ≤ bryantMC := by
    have ht : Tendsto (fun n => |(bryantPicardSeq n).2 τ|) atTop (𝓝 |bryantC τ|) :=
      continuous_abs.tendsto _ |>.comp hlim.2
    exact le_of_tendsto ht (Eventually.of_forall fun n =>
      ((bryantPicardSeq_continuousOn_and_bounds n).2.2 τ hτ).2)
  have hAb : |bryantA τ| ≤ bryantMA := by
    calc |bryantA τ| ≤ |bryantA τ - bryantC0| + |bryantC0| := abs_le_abs_sub_add _ _
      _ ≤ 1 + bryantC0 := by rw [abs_of_nonneg bryantC0_pos.le]; linarith
      _ = bryantMA := by dsimp [bryantMA]; ring
  exact ⟨hA0, hAb, hCb⟩

private lemma bryantAC_fixedPoint :
    ∀ τ ∈ Icc (-bryantDelta) bryantDelta,
      bryantA τ = bryantPhi1 bryantA bryantC τ ∧
      bryantC τ = bryantPhi2 bryantA bryantC τ := by
  have hMC : 0 < bryantMC := by dsimp [bryantMC]; positivity
  have hACc := bryantAC_continuousOn
  have hAb := fun σ hσ => (hACc.2.2 σ hσ).2.1
  have hCb := fun σ hσ => (hACc.2.2 σ hσ).2.2
  have hAeq : ∀ τ ∈ Icc (-bryantDelta) bryantDelta, bryantA τ = bryantPhi1 bryantA bryantC τ := by
    intro τ hτ
    have hbd : ∀ n : ℕ, |bryantA τ - bryantPhi1 bryantA bryantC τ| ≤
        3 * (1 + bryantMC) * (1 / 2 : ℝ) ^ n := by
      intro n
      have hn := bryantPicardSeq_continuousOn_and_bounds n
      have hAnb : ∀ σ ∈ Icc (-bryantDelta) bryantDelta,
          |(bryantPicardSeq n).1 σ| ≤ bryantMA := fun σ hσ => by
        calc |(bryantPicardSeq n).1 σ| ≤ |(bryantPicardSeq n).1 σ - bryantC0| + |bryantC0| :=
              abs_le_abs_sub_add _ _
          _ ≤ 1 + bryantC0 := by rw [abs_of_nonneg bryantC0_pos.le]; linarith [(hn.2.2 σ hσ).1]
          _ = bryantMA := by dsimp [bryantMA]; ring
      have hdiff : ∀ σ ∈ Icc (-bryantDelta) bryantDelta,
          |(bryantPicardSeq n).1 σ - bryantA σ| + |(bryantPicardSeq n).2 σ - bryantC σ| ≤
            4 * (1 + bryantMC) * (1 / 2 : ℝ) ^ n := fun σ hσ => by
        linarith [(bryantPicardSeq_dist_le n σ hσ).1, (bryantPicardSeq_dist_le n σ hσ).2]
      have hlip := bryantPhi_lip (D := 4 * (1 + bryantMC) * (1 / 2 : ℝ) ^ n) (by positivity)
        hn.1 hn.2.1 hACc.1 hACc.2.1 hAnb (fun σ hσ => (hn.2.2 σ hσ).2) hAb hCb hdiff τ hτ
      have h1 : |(bryantPicardSeq (n + 1)).1 τ - bryantPhi1 bryantA bryantC τ| ≤
          2 * (1 + bryantMC) * (1 / 2 : ℝ) ^ n := by
        have := le_of_add_le_of_nonneg_left hlip (abs_nonneg _)
        dsimp [bryantPicardSeq] at this ⊢
        linarith
      have h2 := (bryantPicardSeq_dist_le (n + 1) τ hτ).1
      rw [pow_succ'] at h2
      calc |bryantA τ - bryantPhi1 bryantA bryantC τ|
          ≤ |bryantA τ - (bryantPicardSeq (n + 1)).1 τ| +
              |(bryantPicardSeq (n + 1)).1 τ - bryantPhi1 bryantA bryantC τ| :=
            abs_sub_le _ _ _
        _ ≤ 2 * (1 + bryantMC) * (1 / 2 * (1 / 2 : ℝ) ^ n) +
              2 * (1 + bryantMC) * (1 / 2 : ℝ) ^ n := by
            rw [abs_sub_comm (bryantA τ)]; linarith [h1, h2]
        _ = 3 * (1 + bryantMC) * (1 / 2 : ℝ) ^ n := by ring
    have hlim : Tendsto (fun n : ℕ => 3 * (1 + bryantMC) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (3 * (1 + bryantMC))
    have hle0 : |bryantA τ - bryantPhi1 bryantA bryantC τ| ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hbd
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)
  intro τ hτ
  refine ⟨hAeq τ hτ, ?_⟩
  have hPhi2_eq : bryantPhi2 (bryantPhi1 bryantA bryantC) bryantC τ =
      bryantPhi2 bryantA bryantC τ := by
    dsimp only [bryantPhi2]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hθ
    have hθs : θ ^ 2 * τ ∈ Icc (-bryantDelta) bryantDelta := by
      have hθ2 : 0 ≤ θ ^ 2 ∧ θ ^ 2 ≤ 1 := ⟨sq_nonneg θ, by nlinarith [hθ.1, hθ.2]⟩
      have hτa : |τ| ≤ bryantDelta := abs_le.mpr hτ
      rw [mem_Icc, ← abs_le, abs_mul, abs_of_nonneg hθ2.1]
      calc θ ^ 2 * |τ| ≤ 1 * bryantDelta := mul_le_mul hθ2.2 hτa (abs_nonneg τ) (by norm_num)
        _ = bryantDelta := one_mul _
    rw [← hAeq _ hθs]
  have hbd : ∀ n : ℕ, |bryantC τ - bryantPhi2 bryantA bryantC τ| ≤
      3 * (1 + bryantMC) * (1 / 2 : ℝ) ^ n := by
    intro n
    have hn := bryantPicardSeq_continuousOn_and_bounds n
    have hAnb : ∀ σ ∈ Icc (-bryantDelta) bryantDelta,
        |(bryantPicardSeq n).1 σ| ≤ bryantMA := fun σ hσ => by
      calc |(bryantPicardSeq n).1 σ| ≤ |(bryantPicardSeq n).1 σ - bryantC0| + |bryantC0| :=
            abs_le_abs_sub_add _ _
        _ ≤ 1 + bryantC0 := by rw [abs_of_nonneg bryantC0_pos.le]; linarith [(hn.2.2 σ hσ).1]
        _ = bryantMA := by dsimp [bryantMA]; ring
    have hdiff : ∀ σ ∈ Icc (-bryantDelta) bryantDelta,
        |(bryantPicardSeq n).1 σ - bryantA σ| + |(bryantPicardSeq n).2 σ - bryantC σ| ≤
          4 * (1 + bryantMC) * (1 / 2 : ℝ) ^ n := fun σ hσ => by
      linarith [(bryantPicardSeq_dist_le n σ hσ).1, (bryantPicardSeq_dist_le n σ hσ).2]
    have hlip := bryantPhi_lip (D := 4 * (1 + bryantMC) * (1 / 2 : ℝ) ^ n) (by positivity)
      hn.1 hn.2.1 hACc.1 hACc.2.1 hAnb (fun σ hσ => (hn.2.2 σ hσ).2) hAb hCb hdiff τ hτ
    have h1 : |(bryantPicardSeq (n + 1)).2 τ - bryantPhi2 bryantA bryantC τ| ≤
        2 * (1 + bryantMC) * (1 / 2 : ℝ) ^ n := by
      have := le_of_add_le_of_nonneg_right hlip (abs_nonneg _)
      dsimp [bryantPicardSeq] at this ⊢
      rw [← hPhi2_eq]
      linarith
    have h2 := (bryantPicardSeq_dist_le (n + 1) τ hτ).2
    rw [pow_succ'] at h2
    calc |bryantC τ - bryantPhi2 bryantA bryantC τ|
        ≤ |bryantC τ - (bryantPicardSeq (n + 1)).2 τ| +
            |(bryantPicardSeq (n + 1)).2 τ - bryantPhi2 bryantA bryantC τ| :=
          abs_sub_le _ _ _
      _ ≤ 2 * (1 + bryantMC) * (1 / 2 * (1 / 2 : ℝ) ^ n) +
            2 * (1 + bryantMC) * (1 / 2 : ℝ) ^ n := by
          rw [abs_sub_comm (bryantC τ)]; linarith [h1, h2]
      _ = 3 * (1 + bryantMC) * (1 / 2 : ℝ) ^ n := by ring
  have hlim : Tendsto (fun n : ℕ => 3 * (1 + bryantMC) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (3 * (1 + bryantMC))
  have hle0 : |bryantC τ - bryantPhi2 bryantA bryantC τ| ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hbd
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)

private lemma bryantAC_contDiffOn :
    ContDiffOn ℝ ∞ bryantA (Ioo (-bryantDelta) bryantDelta) ∧
    ContDiffOn ℝ ∞ bryantC (Ioo (-bryantDelta) bryantDelta) := by
  have hδ := bryantDelta_spec.1
  have hACc := bryantAC_continuousOn
  have hfix := bryantAC_fixedPoint
  have hk : ∀ k : ℕ,
      ContDiffOn ℝ k bryantA (Ioo (-bryantDelta) bryantDelta) ∧
      ContDiffOn ℝ k bryantC (Ioo (-bryantDelta) bryantDelta) := by
    intro k
    induction k with
    | zero =>
      exact ⟨contDiffOn_zero.mpr (hACc.1.mono Ioo_subset_Icc_self),
        contDiffOn_zero.mpr (hACc.2.1.mono Ioo_subset_Icc_self)⟩
    | succ k ih =>
      have hA_succ : ContDiffOn ℝ (k + 1 : ℕ) bryantA (Ioo (-bryantDelta) bryantDelta) := by
        have hRHS : ContDiffOn ℝ k
            (fun σ => (1 / 2 : ℝ) * (bryantC σ - 3 * bryantA σ ^ 2 -
              σ * bryantA σ * bryantC σ)) (Ioo (-bryantDelta) bryantDelta) :=
          contDiffOn_const.mul
            ((ih.2.sub (contDiffOn_const.mul (ih.1.pow 2))).sub
              ((contDiffOn_id.mul ih.1).mul ih.2))
        have hint_diff : ContDiffOn ℝ (k + 1 : ℕ)
            (fun τ => bryantC0 + ∫ σ in (0 : ℝ)..τ,
              (1 / 2 : ℝ) * (bryantC σ - 3 * bryantA σ ^ 2 - σ * bryantA σ * bryantC σ))
            (Ioo (-bryantDelta) bryantDelta) :=
          contDiffOn_intervalIntegral_succ_of_contDiffOn hδ hRHS
        refine hint_diff.congr fun τ hτ => ?_
        rw [intervalIntegral.integral_const_mul]
        exact (hfix τ (Ioo_subset_Icc_self hτ)).1
      have hC_succ : ContDiffOn ℝ (k + 1 : ℕ) bryantC (Ioo (-bryantDelta) bryantDelta) := by
        have h1 : ContDiffOn ℝ (k + 1 : ℕ)
            (fun τ => 2 * ∫ θ in (0 : ℝ)..1, θ ^ 4 * (bryantA (θ ^ 2 * τ) ^ 2))
            (Ioo (-bryantDelta) bryantDelta) :=
          contDiffOn_const.mul
            (contDiffOn_radialPowIntegral hδ 4 ((hA_succ.pow 2).of_le (by simp)))
        have h2 : ContDiffOn ℝ (k + 1 : ℕ)
            (fun τ => τ * ∫ θ in (0 : ℝ)..1, θ ^ 6 * (bryantA (θ ^ 2 * τ) * bryantC (θ ^ 2 * τ)))
            (Ioo (-bryantDelta) bryantDelta) :=
          contDiffOn_succ_radialTauIntegral6 hδ (ih.1.mul ih.2)
        refine (h1.add h2).congr fun τ hτ => ?_
        have hfixC := (hfix τ (Ioo_subset_Icc_self hτ)).2
        dsimp only [bryantPhi2] at hfixC
        have hmap : ∀ θ ∈ Icc (0 : ℝ) 1, θ ^ 2 * τ ∈ Icc (-bryantDelta) bryantDelta :=
          fun θ hθ => by
            have hθ2 : 0 ≤ θ ^ 2 ∧ θ ^ 2 ≤ 1 := ⟨sq_nonneg θ, by nlinarith [hθ.1, hθ.2]⟩
            have hτa : |τ| ≤ bryantDelta := (abs_lt.mpr hτ).le
            rw [mem_Icc, ← abs_le, abs_mul, abs_of_nonneg hθ2.1]
            calc θ ^ 2 * |τ| ≤ 1 * bryantDelta :=
                  mul_le_mul hθ2.2 hτa (abs_nonneg _) (by norm_num)
              _ = bryantDelta := one_mul _
        have hFc₁ :
            ContinuousOn (fun θ : ℝ => θ ^ 4 * (2 * bryantA (θ ^ 2 * τ) ^ 2)) (Icc 0 1) := by
          refine (continuous_pow 4).continuousOn.mul (continuousOn_const.mul ?_)
          exact (hACc.1.comp ((continuous_pow 2).mul continuous_const).continuousOn hmap).pow 2
        have hFc₂ : ContinuousOn (fun θ : ℝ =>
            θ ^ 4 * (θ ^ 2 * τ * bryantA (θ ^ 2 * τ) * bryantC (θ ^ 2 * τ))) (Icc 0 1) := by
          refine (continuous_pow 4).continuousOn.mul ?_
          have hc : Continuous (fun θ : ℝ => θ ^ 2 * τ) := (continuous_pow 2).mul continuous_const
          exact ((hc.continuousOn).mul (hACc.1.comp hc.continuousOn hmap)).mul
            (hACc.2.1.comp hc.continuousOn hmap)
        rw [hfixC]
        have hsp : ∫ θ in (0 : ℝ)..1, θ ^ 4 *
            (2 * bryantA (θ ^ 2 * τ) ^ 2 + θ ^ 2 * τ * bryantA (θ ^ 2 * τ) * bryantC (θ ^ 2 * τ)) =
            (∫ θ in (0 : ℝ)..1, θ ^ 4 * (2 * bryantA (θ ^ 2 * τ) ^ 2)) +
            ∫ θ in (0 : ℝ)..1, θ ^ 4 * (θ ^ 2 * τ * bryantA (θ ^ 2 * τ) * bryantC (θ ^ 2 * τ)) := by
          rw [← intervalIntegral.integral_add (hFc₁.intervalIntegrable_of_Icc (by norm_num))
            (hFc₂.intervalIntegrable_of_Icc (by norm_num))]
          refine intervalIntegral.integral_congr fun θ _ => by ring
        rw [hsp, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        congr 1 <;> refine intervalIntegral.integral_congr fun θ _ => by ring
      exact ⟨hA_succ, hC_succ⟩
  exact ⟨contDiffOn_infty.mpr fun k => (hk k).1, contDiffOn_infty.mpr fun k => (hk k).2⟩

private lemma integral_mul_sqrt_eq {τ : ℝ} (hτ : 0 ≤ τ) :
    ∫ σ in (0 : ℝ)..τ, σ * Real.sqrt σ = (2 / 5 : ℝ) * τ ^ 2 * Real.sqrt τ := by
  have hcont : ContinuousOn (fun σ : ℝ => (2 / 5 : ℝ) * σ ^ 2 * Real.sqrt σ) (Icc 0 τ) :=
    ((continuous_const.mul (continuous_pow 2)).mul Real.continuous_sqrt).continuousOn
  have hd : ∀ σ ∈ Ioo 0 τ,
      HasDerivAt (fun x : ℝ => (2 / 5 : ℝ) * x ^ 2 * Real.sqrt x) (σ * Real.sqrt σ) σ := by
    intro σ hσ
    have hσp : 0 < σ := hσ.1
    have hsq : HasDerivAt (fun x => Real.sqrt x) (1 / (2 * Real.sqrt σ)) σ :=
      Real.hasDerivAt_sqrt hσp.ne'
    have h := (((hasDerivAt_id' σ).pow 2).const_mul (2 / 5 : ℝ)).mul hsq
    refine h.congr_deriv ?_
    have hsq_sq : Real.sqrt σ ^ 2 = σ := Real.sq_sqrt hσp.le
    field_simp [hσp.ne', (Real.sqrt_pos.mpr hσp).ne']
    simp [hsq_sq]; ring
  have hint : IntervalIntegrable (fun σ => σ * Real.sqrt σ) volume 0 τ :=
    (continuous_id.mul Real.continuous_sqrt).intervalIntegrable 0 τ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ hcont hd hint
  simpa using hftc

private lemma eq_integral_of_hasDerivAt_Ioc {τ L K : ℝ} (hτ : 0 < τ) (hK : 0 ≤ K)
    {F f : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Ioc 0 τ))
    (hf_cont : ContinuousOn f (Ioc 0 τ))
    (hF_deriv : ∀ σ ∈ Ioo 0 τ, HasDerivAt F (f σ) σ)
    (hF_lim : Tendsto F (𝓝[>] 0) (𝓝 L))
    (hf_bd : ∀ σ ∈ Ioc 0 τ, |f σ| ≤ K) :
    IntervalIntegrable f volume 0 τ ∧ F τ - L = ∫ σ in (0 : ℝ)..τ, f σ := by
  have hf_int : IntervalIntegrable f volume 0 τ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.le]
    refine IntegrableOn.of_bound (by simp)
      (hf_cont.aestronglyMeasurable measurableSet_Ioc) K ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ
    rw [Real.norm_eq_abs]
    exact hf_bd σ hσ
  refine ⟨hf_int, ?_⟩
  have hftc : ∀ ε ∈ Ioo 0 τ, F τ - F ε = ∫ σ in ε..τ, f σ := by
    intro ε hε
    have hm : Icc ε τ ⊆ Ioc 0 τ := fun σ hσ => ⟨lt_of_lt_of_le hε.1 hσ.1, hσ.2⟩
    have hi : IntervalIntegrable f volume ε τ :=
      (hf_cont.mono (by rw [uIcc_of_le hε.2.le]; exact hm)).intervalIntegrable
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hε.2.le (hF_cont.mono hm)
      (fun σ hσ => hF_deriv σ ⟨lt_trans hε.1 hσ.1, hσ.2⟩) hi).symm
  have hlim_lhs : Tendsto (fun ε => F τ - F ε) (𝓝[>] 0) (𝓝 (F τ - L)) :=
    tendsto_const_nhds.sub hF_lim
  have hlim_rhs : Tendsto (fun ε => ∫ σ in ε..τ, f σ) (𝓝[>] 0) (𝓝 (∫ σ in (0 : ℝ)..τ, f σ)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro δ' hδ'
    refine ⟨min (τ / 2) (δ' / (K + 1)), by positivity, fun ε hε hεd => ?_⟩
    have hεp : 0 < ε := hε
    have hε_lt : ε < τ := by
      have h1 : |ε| < min (τ / 2) (δ' / (K + 1)) := by simpa [Real.dist_eq] using hεd
      have h2 := lt_of_lt_of_le h1 (min_le_left _ _)
      linarith [abs_of_pos hεp]
    have heq : (∫ σ in ε..τ, f σ) - ∫ σ in (0 : ℝ)..τ, f σ = -∫ σ in (0 : ℝ)..ε, f σ := by
      have hi0ε : IntervalIntegrable f volume 0 ε :=
        hf_int.mono_set (by
          rw [uIcc_of_le hεp.le, uIcc_of_le hτ.le]; exact Icc_subset_Icc_right hε_lt.le)
      have hiετ : IntervalIntegrable f volume ε τ :=
        hf_int.mono_set (by
          rw [uIcc_of_le hε_lt.le, uIcc_of_le hτ.le]; exact Icc_subset_Icc_left hεp.le)
      linarith [intervalIntegral.integral_add_adjacent_intervals hi0ε hiετ]
    rw [Real.dist_eq, heq, abs_neg]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := ε) (C := K)
      (fun σ hσ => by
        rw [uIoc_of_le hεp.le] at hσ
        rw [Real.norm_eq_abs]
        exact hf_bd σ ⟨hσ.1, hσ.2.trans hε_lt.le⟩)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hεp] at hnorm
    have h1 : |ε| < δ' / (K + 1) :=
      lt_of_lt_of_le (by simpa [Real.dist_eq] using hεd) (min_le_right _ _)
    rw [abs_of_pos hεp] at h1
    have hmul : K * ε ≤ K * (δ' / (K + 1)) := by gcongr
    have hlt : K * (δ' / (K + 1)) < δ' := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  exact tendsto_nhds_unique (hlim_lhs.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT hτ) hftc))
    hlim_rhs

private noncomputable def bryantAγ (τ : ℝ) : ℝ :=
  (1 - (bryantTraj ((1 / 2 : ℝ) * Real.log τ)).1) / τ

private noncomputable def bryantCγ (τ : ℝ) : ℝ :=
  ((bryantTraj ((1 / 2 : ℝ) * Real.log τ)).2 +
    2 * (bryantTraj ((1 / 2 : ℝ) * Real.log τ)).1 - 4) / τ ^ 2

private lemma bryantAγ_Cγ_props :
    ContinuousOn bryantAγ (Ioc 0 bryantDelta) ∧
    ContinuousOn bryantCγ (Ioc 0 bryantDelta) ∧
    (∀ τ ∈ Ioc 0 bryantDelta,
      0 < bryantAγ τ ∧ |bryantAγ τ - bryantC0| ≤ bryantC2 * Real.sqrt τ ∧
      |bryantAγ τ| ≤ bryantMA ∧ 0 < bryantCγ τ ∧ bryantCγ τ ≤ bryantC2 / Real.sqrt τ) ∧
    (∀ τ ∈ Ioc 0 bryantDelta, |bryantCγ τ| ≤ bryantMC) ∧
    (∀ τ ∈ Ioc 0 bryantDelta, bryantAγ τ = bryantC0 +
      (1 / 2 : ℝ) * ∫ σ in (0 : ℝ)..τ,
        (bryantCγ σ - 3 * bryantAγ σ ^ 2 - σ * bryantAγ σ * bryantCγ σ)) ∧
    (∀ τ ∈ Ioc 0 bryantDelta, τ ^ 2 * Real.sqrt τ * bryantCγ τ =
      ∫ σ in (0 : ℝ)..τ, (1 / 2 : ℝ) * σ * Real.sqrt σ *
        (2 * bryantAγ σ ^ 2 + σ * bryantAγ σ * bryantCγ σ)) := by
  have hδ := bryantDelta_spec.1
  have hδT2 := bryantDelta_spec.2.2.1
  have hsqrt1 := bryantDelta_spec.2.2.2.1
  have hsqrt2 := bryantDelta_spec.2.2.2.2.1
  have hMA : 0 < bryantMA := by dsimp [bryantMA]; linarith [bryantC0_pos]
  have hMC : 0 < bryantMC := by dsimp [bryantMC]; positivity
  let Aγ : ℝ → ℝ := fun τ => (1 - (bryantTraj ((1 / 2 : ℝ) * Real.log τ)).1) / τ
  let Cγ : ℝ → ℝ := fun τ => ((bryantTraj ((1 / 2 : ℝ) * Real.log τ)).2 +
    2 * (bryantTraj ((1 / 2 : ℝ) * Real.log τ)).1 - 4) / τ ^ 2
  have ht_le : ∀ τ ∈ Ioc 0 bryantDelta, (1 / 2 : ℝ) * Real.log τ ≤ bryantT2 := by
    intro τ hτ
    have hlog : Real.log τ ≤ 2 * bryantT2 :=
      (Real.log_le_log hτ.1 (hτ.2.trans hδT2)).trans_eq (Real.log_exp _)
    linarith
  have hexp_log : ∀ τ : ℝ, 0 < τ →
      Real.exp (2 * ((1 / 2 : ℝ) * Real.log τ)) = τ := fun τ hτ => by
    rw [show 2 * ((1 / 2 : ℝ) * Real.log τ) = Real.log τ by ring, Real.exp_log hτ]
  have hexp1_log : ∀ τ : ℝ, 0 < τ →
      Real.exp ((1 / 2 : ℝ) * Real.log τ) = Real.sqrt τ := fun τ hτ => by
    have hp := Real.exp_pos ((1 / 2 : ℝ) * Real.log τ)
    apply sq_eq_sq₀ hp.le (Real.sqrt_nonneg _) |>.mp
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, Real.sq_sqrt hτ.le]
    exact hexp_log τ hτ
  have hAγ_cont : ContinuousOn Aγ (Ioc 0 bryantDelta) := by
    have hγc : Continuous bryantTraj :=
      continuous_iff_continuousAt.mpr fun t => (bryantTraj_spec.1 t).continuousAt
    refine ContinuousOn.div ?_ continuousOn_id (fun τ hτ => hτ.1.ne')
    refine continuousOn_const.sub (continuous_fst.comp_continuousOn
      (hγc.comp_continuousOn (continuousOn_const.mul
        (continuousOn_id.log fun τ hτ => hτ.1.ne'))))
  have hCγ_cont : ContinuousOn Cγ (Ioc 0 bryantDelta) := by
    have hγc : Continuous bryantTraj :=
      continuous_iff_continuousAt.mpr fun t => (bryantTraj_spec.1 t).continuousAt
    have ht_cont : ContinuousOn (fun τ : ℝ => (1 / 2 : ℝ) * Real.log τ) (Ioc 0 bryantDelta) :=
      continuousOn_const.mul (continuousOn_id.log fun τ hτ => hτ.1.ne')
    refine ContinuousOn.div ?_ (continuousOn_pow 2) (fun τ hτ => pow_ne_zero 2 hτ.1.ne')
    have h1 := continuous_snd.comp_continuousOn (hγc.comp_continuousOn ht_cont)
    have h2 := (continuousOn_const : ContinuousOn (fun _ : ℝ => (2 : ℝ)) _).mul
      (continuous_fst.comp_continuousOn (hγc.comp_continuousOn ht_cont))
    exact (h1.add h2).sub continuousOn_const
  have hAγ_bd : ∀ τ ∈ Ioc 0 bryantDelta,
      0 < Aγ τ ∧ |Aγ τ - bryantC0| ≤ bryantC2 * Real.sqrt τ ∧ |Aγ τ| ≤ bryantMA ∧
      0 < Cγ τ ∧ Cγ τ ≤ bryantC2 / Real.sqrt τ := by
    intro τ hτ
    have hτp : 0 < τ := hτ.1
    let t := (1 / 2 : ℝ) * Real.log τ
    have ht := ht_le τ hτ
    have hbd := bryantC2_spec.2.2 t ht
    have hR := bryantTraj_spec.2.1 t
    have he2 : Real.exp (2 * t) = τ := hexp_log τ hτp
    have he1 : Real.exp t = Real.sqrt τ := hexp1_log τ hτp
    have he_neg2 : Real.exp (-2 * t) = τ⁻¹ := by rw [neg_mul, Real.exp_neg, he2]
    have he3 : Real.exp (3 * t) = τ * Real.sqrt τ := by
      rw [show 3 * t = 2 * t + t by ring, Real.exp_add, he2, he1]
    have hA_eq : Aγ τ = Real.exp (-2 * t) * (1 - (bryantTraj t).1) := by
      dsimp [Aγ, t]; rw [he_neg2, div_eq_inv_mul]
    have hAp : 0 < Aγ τ := div_pos (sub_pos.mpr hR.2.1) hτp
    have hAdiff : |Aγ τ - bryantC0| ≤ bryantC2 * Real.sqrt τ := by
      rw [hA_eq, ← he1]; exact hbd.2.2.2.2
    have hAb : |Aγ τ| ≤ bryantMA := by
      have hsq : Real.sqrt τ ≤ Real.sqrt bryantDelta := Real.sqrt_le_sqrt hτ.2
      have h1 : |Aγ τ - bryantC0| ≤ 1 := hAdiff.trans ((mul_le_mul_of_nonneg_left hsq
        bryantC2_spec.1.le).trans hsqrt1)
      calc |Aγ τ| ≤ |Aγ τ - bryantC0| + |bryantC0| := abs_le_abs_sub_add _ _
        _ ≤ 1 + bryantC0 := by rw [abs_of_nonneg bryantC0_pos.le]; linarith
        _ = bryantMA := by dsimp [bryantMA]; ring
    have hwlinp : 0 < (bryantTraj t).2 + 2 * (bryantTraj t).1 - 4 :=
      (strictMono_exp_wlin bryantTraj_spec.1 bryantTraj_spec.2.1).2 t
    have hCp : 0 < Cγ τ := div_pos hwlinp (sq_pos_of_pos hτp)
    have hCb : Cγ τ ≤ bryantC2 / Real.sqrt τ := by
      dsimp [Cγ, t]
      rw [div_le_div_iff₀ (sq_pos_of_pos hτp) (Real.sqrt_pos.mpr hτp)]
      have h4 := hbd.2.2.2.1
      rw [he3] at h4
      have h5 : (bryantTraj t).2 + 2 * (bryantTraj t).1 - 4 ≤ bryantC2 * τ * Real.sqrt τ := by
        linarith [mul_assoc bryantC2 τ (Real.sqrt τ)]
      calc ((bryantTraj t).2 + 2 * (bryantTraj t).1 - 4) * Real.sqrt τ
          ≤ (bryantC2 * τ * Real.sqrt τ) * Real.sqrt τ := by gcongr
        _ = bryantC2 * τ * (Real.sqrt τ * Real.sqrt τ) := by ring
        _ = bryantC2 * τ ^ 2 := by rw [Real.mul_self_sqrt hτp.le]; ring
    exact ⟨hAp, hAdiff, hAb, hCp, hCb⟩
  have hAγ_deriv : ∀ τ ∈ Ioc 0 bryantDelta,
      HasDerivAt Aγ ((1 / 2 : ℝ) * (Cγ τ - 3 * Aγ τ ^ 2 - τ * Aγ τ * Cγ τ)) τ := by
    intro τ hτ
    have hτp : 0 < τ := hτ.1
    let t := (1 / 2 : ℝ) * Real.log τ
    have ht_der : HasDerivAt (fun σ => (1 / 2 : ℝ) * Real.log σ) (1 / (2 * τ)) τ := by
      have := (Real.hasDerivAt_log hτp.ne').const_mul (1 / 2 : ℝ)
      refine this.congr_deriv ?_; ring
    have hdu := (hasDerivAt_bryant_u_v bryantTraj_spec.1 t).1.comp τ ht_der
    have hdA := hdu.div (hasDerivAt_id' τ) hτp.ne'
    refine hdA.congr_deriv ?_
    let u := 1 - (bryantTraj t).1
    let v := (bryantTraj t).2 - 2
    let wlin := (bryantTraj t).2 + 2 * (bryantTraj t).1 - 4
    have hu_eq : u = τ * Aγ τ := by dsimp [Aγ, u, t]; rw [mul_div_cancel₀ _ hτp.ne']
    have hw_eq : wlin = τ ^ 2 * Cγ τ := by
      dsimp [Cγ, wlin, t]; rw [mul_div_cancel₀ _ (pow_ne_zero 2 hτp.ne')]
    have hv_eq : v = 2 * u + wlin := by dsimp [u, v, wlin]; ring
    change ((v - u ^ 2 - u * v) * (1 / (2 * τ)) * τ - u * 1) / τ ^ 2 =
      1 / 2 * (Cγ τ - 3 * Aγ τ ^ 2 - τ * Aγ τ * Cγ τ)
    rw [hv_eq, hu_eq, hw_eq]
    field_simp [hτp.ne']
    ring
  have hCγ_deriv : ∀ τ ∈ Ioc 0 bryantDelta,
      HasDerivAt (fun σ => σ ^ 2 * Real.sqrt σ * Cγ σ)
        ((1 / 2 : ℝ) * τ * Real.sqrt τ * (2 * Aγ τ ^ 2 + τ * Aγ τ * Cγ τ)) τ := by
    intro τ hτ
    have hτp : 0 < τ := hτ.1
    let t := (1 / 2 : ℝ) * Real.log τ
    have ht_der : HasDerivAt (fun σ => (1 / 2 : ℝ) * Real.log σ) (1 / (2 * τ)) τ := by
      have := (Real.hasDerivAt_log hτp.ne').const_mul (1 / 2 : ℝ)
      refine this.congr_deriv ?_; ring
    have hew := (strictMono_exp_wlin bryantTraj_spec.1 bryantTraj_spec.2.1).1 t
    have hcomp := hew.comp τ ht_der
    have hEq : (fun σ => σ ^ 2 * Real.sqrt σ * Cγ σ) =ᶠ[𝓝 τ]
        fun σ => Real.exp ((1 / 2 : ℝ) * Real.log σ) *
          ((bryantTraj ((1 / 2 : ℝ) * Real.log σ)).2 +
            2 * (bryantTraj ((1 / 2 : ℝ) * Real.log σ)).1 - 4) := by
      filter_upwards [Ioi_mem_nhds hτp] with σ hσ
      dsimp only [Cγ]
      rw [hexp1_log σ hσ]
      field_simp [hσ.ne']
    refine (hcomp.congr_of_eventuallyEq hEq).congr_deriv ?_
    have he1 : Real.exp t = Real.sqrt τ := hexp1_log τ hτp
    let u := 1 - (bryantTraj t).1
    let v := (bryantTraj t).2 - 2
    let wlin := (bryantTraj t).2 + 2 * (bryantTraj t).1 - 4
    have hu_eq : u = τ * Aγ τ := by dsimp [Aγ, u, t]; rw [mul_div_cancel₀ _ hτp.ne']
    have hv_eq : v = 2 * u + wlin := by dsimp [u, v, wlin]; ring
    have hw_eq : wlin = τ ^ 2 * Cγ τ := by
      dsimp [Cγ, wlin, t]; rw [mul_div_cancel₀ _ (pow_ne_zero 2 hτp.ne')]
    change Real.exp t * u * v * (1 / (2 * τ)) =
      1 / 2 * τ * Real.sqrt τ * (2 * Aγ τ ^ 2 + τ * Aγ τ * Cγ τ)
    rw [he1, hv_eq, hu_eq, hw_eq]
    field_simp [hτp.ne']
  have hCγ_int_eq : ∀ τ ∈ Ioc 0 bryantDelta,
      τ ^ 2 * Real.sqrt τ * Cγ τ =
        ∫ σ in (0 : ℝ)..τ,
          (1 / 2 : ℝ) * σ * Real.sqrt σ * (2 * Aγ σ ^ 2 + σ * Aγ σ * Cγ σ) := by
    intro τ hτ
    have hτp : 0 < τ := hτ.1
    let F := fun σ => (1 / 2 : ℝ) * σ * Real.sqrt σ * (2 * Aγ σ ^ 2 + σ * Aγ σ * Cγ σ)
    have hF_bd : ∀ σ ∈ Ioc 0 τ,
        |F σ| ≤ (1 / 2 : ℝ) * σ * Real.sqrt σ *
          (2 * bryantMA ^ 2 + Real.sqrt bryantDelta * bryantMA * bryantC2) := by
      intro σ hσ
      have hσ_mem : σ ∈ Ioc 0 bryantDelta := ⟨hσ.1, hσ.2.trans hτ.2⟩
      have hb := hAγ_bd σ hσ_mem
      have hσp : 0 < σ := hσ.1
      have hC_mul : |σ * Cγ σ| ≤ Real.sqrt bryantDelta * bryantC2 := by
        rw [abs_of_pos (mul_pos hσp hb.2.2.2.1)]
        have hcb : σ * Cγ σ ≤ σ * (bryantC2 / Real.sqrt σ) :=
          mul_le_mul_of_nonneg_left hb.2.2.2.2 hσp.le
        have hsqrt_eq : σ * (bryantC2 / Real.sqrt σ) = Real.sqrt σ * bryantC2 := by
          calc σ * (bryantC2 / Real.sqrt σ)
              = Real.sqrt σ * Real.sqrt σ * (bryantC2 / Real.sqrt σ) := by
                  rw [Real.mul_self_sqrt hσp.le]
            _ = Real.sqrt σ * bryantC2 := by
                  rw [mul_assoc, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hσp).ne']
        rw [hsqrt_eq] at hcb
        exact hcb.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hσ_mem.2)
          bryantC2_spec.1.le)
      have hA_le : |Aγ σ| ≤ bryantMA := hb.2.2.1
      have hC2p : 0 < bryantC2 := bryantC2_spec.1
      dsimp only [F]
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * σ * Real.sqrt σ)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc |2 * Aγ σ ^ 2 + σ * Aγ σ * Cγ σ|
          ≤ |2 * Aγ σ ^ 2| + |σ * Aγ σ * Cγ σ| := abs_add_le _ _
        _ = 2 * |Aγ σ| ^ 2 + |Aγ σ| * |σ * Cγ σ| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow,
              show σ * Aγ σ * Cγ σ = Aγ σ * (σ * Cγ σ) by ring, abs_mul]
        _ ≤ 2 * bryantMA ^ 2 + bryantMA * (Real.sqrt bryantDelta * bryantC2) := by
            gcongr
        _ = 2 * bryantMA ^ 2 + Real.sqrt bryantDelta * bryantMA * bryantC2 := by ring
    have hC2p : 0 < bryantC2 := bryantC2_spec.1
    let K_F := (1 / 2 : ℝ) * τ * Real.sqrt τ *
      (2 * bryantMA ^ 2 + Real.sqrt bryantDelta * bryantMA * bryantC2)
    have hK_nn : 0 ≤ K_F := by dsimp [K_F]; positivity
    have hF_bd_const : ∀ σ ∈ Ioc 0 τ, |F σ| ≤ K_F := fun σ hσ =>
      (hF_bd σ hσ).trans (by
        have h1 : σ ≤ τ := hσ.2
        have h2 : Real.sqrt σ ≤ Real.sqrt τ := Real.sqrt_le_sqrt h1
        have h3 : 0 ≤ 2 * bryantMA ^ 2 + Real.sqrt bryantDelta * bryantMA * bryantC2 := by
          positivity
        dsimp only [K_F]; have hσ0 : 0 ≤ σ := hσ.1.le; gcongr)
    have hm : Ioc 0 τ ⊆ Ioc 0 bryantDelta := fun σ hσ => ⟨hσ.1, hσ.2.trans hτ.2⟩
    have hG_cont : ContinuousOn (fun σ => σ ^ 2 * Real.sqrt σ * Cγ σ) (Ioc 0 τ) :=
      (((continuousOn_pow 2).mul Real.continuous_sqrt.continuousOn).mul (hCγ_cont.mono hm))
    have hF_cont : ContinuousOn F (Ioc 0 τ) :=
      ((continuousOn_const.mul continuousOn_id).mul Real.continuous_sqrt.continuousOn).mul
        ((continuousOn_const.mul ((hAγ_cont.mono hm).pow 2)).add
          ((continuousOn_id.mul (hAγ_cont.mono hm)).mul (hCγ_cont.mono hm)))
    have hlim0 : Tendsto (fun ε => ε ^ 2 * Real.sqrt ε * Cγ ε) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have hlim_rhs : Tendsto (fun ε : ℝ => bryantC2 * ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
        simpa using
          (tendsto_const_nhds.mul ((continuous_pow 2).tendsto (0 : ℝ))).mono_left
            nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
        (Eventually.of_forall fun _ => norm_nonneg _) ?_
      filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
      have hb := hAγ_bd ε ⟨hε.1, hε.2.le⟩
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos (mul_pos (sq_pos_of_pos hε.1)
        (Real.sqrt_pos.mpr hε.1)) hb.2.2.2.1)]
      calc ε ^ 2 * Real.sqrt ε * Cγ ε
          ≤ ε ^ 2 * Real.sqrt ε * (bryantC2 / Real.sqrt ε) := by gcongr; exact hb.2.2.2.2
        _ = bryantC2 * ε ^ 2 := by field_simp [(Real.sqrt_pos.mpr hε.1).ne']
    have heq := (eq_integral_of_hasDerivAt_Ioc hτp hK_nn hG_cont hF_cont
      (fun σ hσ => hCγ_deriv σ ⟨hσ.1, hσ.2.le.trans hτ.2⟩) hlim0 hF_bd_const).2
    simpa only [sub_zero] using heq
  have hCγ_mc : ∀ τ ∈ Ioc 0 bryantDelta, |Cγ τ| ≤ bryantMC := by
    intro τ hτ
    have hτp : 0 < τ := hτ.1
    have hb_int := hCγ_int_eq τ hτ
    have hbd_integrand : ∀ σ ∈ Ioc 0 τ,
        (1 / 2 : ℝ) * σ * Real.sqrt σ * (2 * Aγ σ ^ 2 + σ * Aγ σ * Cγ σ) ≤
          ((1 / 2 : ℝ) * (2 * bryantMA ^ 2 + Real.sqrt bryantDelta * bryantMA * bryantC2)) *
            (σ * Real.sqrt σ) := by
      intro σ hσ
      have hσ_mem : σ ∈ Ioc 0 bryantDelta := ⟨hσ.1, hσ.2.trans hτ.2⟩
      have hb := hAγ_bd σ hσ_mem
      have hσp : 0 < σ := hσ.1
      have hC_mul : σ * Cγ σ ≤ Real.sqrt bryantDelta * bryantC2 := by
        have hcb : σ * Cγ σ ≤ σ * (bryantC2 / Real.sqrt σ) :=
          mul_le_mul_of_nonneg_left hb.2.2.2.2 hσp.le
        have hsqrt_eq : σ * (bryantC2 / Real.sqrt σ) = Real.sqrt σ * bryantC2 := by
          calc σ * (bryantC2 / Real.sqrt σ)
              = Real.sqrt σ * Real.sqrt σ * (bryantC2 / Real.sqrt σ) := by
                  rw [Real.mul_self_sqrt hσp.le]
            _ = Real.sqrt σ * bryantC2 := by
                  rw [mul_assoc, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hσp).ne']
        rw [hsqrt_eq] at hcb
        exact hcb.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hσ_mem.2)
          bryantC2_spec.1.le)
      have h1 : 2 * Aγ σ ^ 2 + σ * Aγ σ * Cγ σ ≤
          2 * bryantMA ^ 2 + Real.sqrt bryantDelta * bryantMA * bryantC2 := by
        have hAsq : Aγ σ ^ 2 ≤ bryantMA ^ 2 := by
          rw [← sq_abs (Aγ σ)]; gcongr; exact hb.2.2.1
        have hAC : Aγ σ * (σ * Cγ σ) ≤ bryantMA * (Real.sqrt bryantDelta * bryantC2) := by
          have hA_le : Aγ σ ≤ bryantMA := (le_abs_self _).trans hb.2.2.1
          exact mul_le_mul hA_le hC_mul (mul_nonneg hσp.le hb.2.2.2.1.le) hMA.le
        linarith
      have hfac_nn : 0 ≤ (1 / 2 : ℝ) * σ * Real.sqrt σ := by positivity
      calc (1 / 2 : ℝ) * σ * Real.sqrt σ * (2 * Aγ σ ^ 2 + σ * Aγ σ * Cγ σ)
          ≤ (1 / 2 : ℝ) * σ * Real.sqrt σ *
              (2 * bryantMA ^ 2 + Real.sqrt bryantDelta * bryantMA * bryantC2) :=
            mul_le_mul_of_nonneg_left h1 hfac_nn
        _ = ((1 / 2 : ℝ) * (2 * bryantMA ^ 2 + Real.sqrt bryantDelta * bryantMA * bryantC2)) *
              (σ * Real.sqrt σ) := by ring
    have hC2p : 0 < bryantC2 := bryantC2_spec.1
    let K_F := (1 / 2 : ℝ) * τ * Real.sqrt τ *
      (2 * bryantMA ^ 2 + Real.sqrt bryantDelta * bryantMA * bryantC2)
    have hK_nn : 0 ≤ K_F := by dsimp [K_F]; positivity
    have hF_int : IntervalIntegrable (fun σ =>
        (1 / 2 : ℝ) * σ * Real.sqrt σ * (2 * Aγ σ ^ 2 + σ * Aγ σ * Cγ σ)) volume 0 τ := by
      have hm : Ioc 0 τ ⊆ Ioc 0 bryantDelta := fun σ hσ => ⟨hσ.1, hσ.2.trans hτ.2⟩
      have hG_cont : ContinuousOn (fun σ => σ ^ 2 * Real.sqrt σ * Cγ σ) (Ioc 0 τ) :=
        ((continuousOn_pow 2).mul Real.continuous_sqrt.continuousOn).mul (hCγ_cont.mono hm)
      have hF_cont : ContinuousOn (fun σ =>
          (1 / 2 : ℝ) * σ * Real.sqrt σ * (2 * Aγ σ ^ 2 + σ * Aγ σ * Cγ σ)) (Ioc 0 τ) :=
        ((continuousOn_const.mul continuousOn_id).mul Real.continuous_sqrt.continuousOn).mul
          ((continuousOn_const.mul ((hAγ_cont.mono hm).pow 2)).add
            ((continuousOn_id.mul (hAγ_cont.mono hm)).mul (hCγ_cont.mono hm)))
      refine (eq_integral_of_hasDerivAt_Ioc (L := 0) hτp hK_nn hG_cont hF_cont
        (fun σ hσ => hCγ_deriv σ ⟨hσ.1, hσ.2.le.trans hτ.2⟩) ?_ ?_).1
      · refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        have hlim_rhs : Tendsto (fun ε : ℝ => bryantC2 * ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
          simpa using
            (tendsto_const_nhds.mul ((continuous_pow 2).tendsto (0 : ℝ))).mono_left
              nhdsWithin_le_nhds
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
          (Eventually.of_forall fun _ => norm_nonneg _) ?_
        filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
        have hb := hAγ_bd ε ⟨hε.1, hε.2.le⟩
        rw [Real.norm_eq_abs, abs_of_pos (mul_pos (mul_pos (sq_pos_of_pos hε.1)
          (Real.sqrt_pos.mpr hε.1)) hb.2.2.2.1)]
        calc ε ^ 2 * Real.sqrt ε * Cγ ε
            ≤ ε ^ 2 * Real.sqrt ε * (bryantC2 / Real.sqrt ε) := by gcongr; exact hb.2.2.2.2
          _ = bryantC2 * ε ^ 2 := by field_simp [(Real.sqrt_pos.mpr hε.1).ne']
      · intro σ hσ
        have hσp : 0 < σ := hσ.1
        have hb := hAγ_bd σ (hm hσ)
        have hC_mul : |σ * Cγ σ| ≤ Real.sqrt bryantDelta * bryantC2 := by
          rw [abs_of_pos (mul_pos hσp hb.2.2.2.1)]
          have hcb : σ * Cγ σ ≤ σ * (bryantC2 / Real.sqrt σ) :=
            mul_le_mul_of_nonneg_left hb.2.2.2.2 hσp.le
          have hsqrt_eq : σ * (bryantC2 / Real.sqrt σ) = Real.sqrt σ * bryantC2 := by
            calc σ * (bryantC2 / Real.sqrt σ)
                = Real.sqrt σ * Real.sqrt σ * (bryantC2 / Real.sqrt σ) := by
                    rw [Real.mul_self_sqrt hσp.le]
              _ = Real.sqrt σ * bryantC2 := by
                    rw [mul_assoc, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hσp).ne']
          rw [hsqrt_eq] at hcb
          exact hcb.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hm hσ).2)
            bryantC2_spec.1.le)
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * σ * Real.sqrt σ)]
        have hA_le : |Aγ σ| ≤ bryantMA := hb.2.2.1
        have h1 : |2 * Aγ σ ^ 2 + σ * Aγ σ * Cγ σ| ≤
            2 * bryantMA ^ 2 + Real.sqrt bryantDelta * bryantMA * bryantC2 := by
          calc _ ≤ |2 * Aγ σ ^ 2| + |σ * Aγ σ * Cγ σ| := abs_add_le _ _
            _ = 2 * |Aγ σ| ^ 2 + |Aγ σ| * |σ * Cγ σ| := by
                rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow,
                  show σ * Aγ σ * Cγ σ = Aγ σ * (σ * Cγ σ) by ring, abs_mul]
            _ ≤ 2 * bryantMA ^ 2 + bryantMA * (Real.sqrt bryantDelta * bryantC2) := by
                have hC2p : 0 < bryantC2 := bryantC2_spec.1
                gcongr
            _ = 2 * bryantMA ^ 2 + Real.sqrt bryantDelta * bryantMA * bryantC2 := by ring
        have hsq : Real.sqrt σ ≤ Real.sqrt τ := Real.sqrt_le_sqrt hσ.2
        have hσt : σ ≤ τ := hσ.2
        have hσ0 : 0 ≤ σ := hσ.1.le
        calc (1 / 2 : ℝ) * σ * Real.sqrt σ * |2 * Aγ σ ^ 2 + σ * Aγ σ * Cγ σ|
            ≤ (1 / 2 : ℝ) * τ * Real.sqrt τ *
                (2 * bryantMA ^ 2 + Real.sqrt bryantDelta * bryantMA * bryantC2) := by gcongr
          _ = K_F := rfl
    have hmono : ∫ σ in (0 : ℝ)..τ,
        (1 / 2 : ℝ) * σ * Real.sqrt σ * (2 * Aγ σ ^ 2 + σ * Aγ σ * Cγ σ) ≤
        ((1 / 2 : ℝ) * (2 * bryantMA ^ 2 + Real.sqrt bryantDelta * bryantMA * bryantC2)) *
          ∫ σ in (0 : ℝ)..τ, σ * Real.sqrt σ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_ae_restrict hτp.le hF_int
        ((continuous_const.mul (continuous_id.mul Real.continuous_sqrt)).intervalIntegrable 0 τ) ?_
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      refine Eventually.of_forall fun σ hσ => ?_
      rcases eq_or_lt_of_le hσ.1 with rfl | hσp
      · simp
      · exact hbd_integrand σ ⟨hσp, hσ.2⟩
    rw [integral_mul_sqrt_eq hτp.le] at hmono
    have hprod_eq : τ ^ 2 * Real.sqrt τ * Cγ τ ≤
        (τ ^ 2 * Real.sqrt τ) *
          ((2 / 5 : ℝ) * bryantMA ^ 2 + (1 / 5 : ℝ) * Real.sqrt bryantDelta * bryantMA *
            bryantC2) := by
      rw [hb_int]
      calc _ ≤ ((1 / 2 : ℝ) * (2 * bryantMA ^ 2 + Real.sqrt bryantDelta * bryantMA * bryantC2)) *
            ((2 / 5 : ℝ) * τ ^ 2 * Real.sqrt τ) := hmono
        _ = _ := by ring
    have hden_pos : 0 < τ ^ 2 * Real.sqrt τ := mul_pos (sq_pos_of_pos hτp) (Real.sqrt_pos.mpr hτp)
    have hC_pos : 0 < Cγ τ := (hAγ_bd τ hτ).2.2.2.1
    rw [abs_of_pos hC_pos]
    have hC_le : Cγ τ ≤ (2 / 5 : ℝ) * bryantMA ^ 2 +
        (1 / 5 : ℝ) * Real.sqrt bryantDelta * bryantMA * bryantC2 :=
      le_of_mul_le_mul_left hprod_eq hden_pos
    dsimp [bryantMC]
    linarith
  have hAγ_int_eq : ∀ τ ∈ Ioc 0 bryantDelta,
      Aγ τ = bryantC0 +
        (1 / 2 : ℝ) * ∫ σ in (0 : ℝ)..τ, (Cγ σ - 3 * Aγ σ ^ 2 - σ * Aγ σ * Cγ σ) := by
    intro τ hτ
    have hτp : 0 < τ := hτ.1
    have hm : Ioc 0 τ ⊆ Ioc 0 bryantDelta := fun σ hσ => ⟨hσ.1, hσ.2.trans hτ.2⟩
    let K_A := (1 / 2 : ℝ) * (bryantMC + 3 * bryantMA ^ 2 + bryantDelta * bryantMA * bryantMC)
    have hKA_nn : 0 ≤ K_A := by dsimp [K_A]; positivity
    have hf_cont : ContinuousOn
        (fun σ => (1 / 2 : ℝ) * (Cγ σ - 3 * Aγ σ ^ 2 - σ * Aγ σ * Cγ σ)) (Ioc 0 τ) :=
      continuousOn_const.mul (((hCγ_cont.mono hm).sub (continuousOn_const.mul
        ((hAγ_cont.mono hm).pow 2))).sub ((continuousOn_id.mul (hAγ_cont.mono hm)).mul
          (hCγ_cont.mono hm)))
    have hlim0 : Tendsto Aγ (𝓝[>] 0) (𝓝 bryantC0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hlim_rhs : Tendsto (fun ε : ℝ => bryantC2 * Real.sqrt ε) (𝓝[>] 0) (𝓝 0) := by
        simpa using
          (tendsto_const_nhds.mul (Real.continuous_sqrt.tendsto (0 : ℝ))).mono_left
            nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
        (Eventually.of_forall fun _ => norm_nonneg _) ?_
      filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
      rw [Real.norm_eq_abs]
      exact (hAγ_bd ε ⟨hε.1, hε.2.le⟩).2.1
    have hf_bd : ∀ σ ∈ Ioc 0 τ,
        |(1 / 2 : ℝ) * (Cγ σ - 3 * Aγ σ ^ 2 - σ * Aγ σ * Cγ σ)| ≤ K_A := by
      intro σ hσ
      have hσp : 0 < σ := hσ.1
      have hσm := hm hσ
      have hAs := (hAγ_bd σ hσm).2.2.1
      have hCs := hCγ_mc σ hσm
      have hσδ : |σ| ≤ bryantDelta := by rw [abs_of_pos hσp]; exact hσm.2
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      dsimp only [K_A]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      calc |Cγ σ - 3 * Aγ σ ^ 2 - σ * Aγ σ * Cγ σ|
          ≤ |Cγ σ| + |3 * Aγ σ ^ 2| + |σ * Aγ σ * Cγ σ| := by
            calc _ ≤ |Cγ σ - 3 * Aγ σ ^ 2| + |σ * Aγ σ * Cγ σ| := abs_sub _ _
              _ ≤ _ := by gcongr; exact abs_sub _ _
        _ = |Cγ σ| + 3 * |Aγ σ| ^ 2 + |σ| * |Aγ σ| * |Cγ σ| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow, abs_mul, abs_mul]
        _ ≤ _ := by gcongr
    have heq := (eq_integral_of_hasDerivAt_Ioc hτp hKA_nn (hAγ_cont.mono hm) hf_cont
      (fun σ hσ => hAγ_deriv σ ⟨hσ.1, hσ.2.le.trans hτ.2⟩) hlim0 hf_bd).2
    rw [intervalIntegral.integral_const_mul] at heq
    linarith
  exact ⟨hAγ_cont, hCγ_cont, hAγ_bd, hCγ_mc, hAγ_int_eq, hCγ_int_eq⟩

private lemma bryantCstar_int_eq :
    ∀ τ ∈ Ioc 0 bryantDelta,
      τ ^ 2 * Real.sqrt τ * bryantC τ =
        ∫ σ in (0 : ℝ)..τ,
          (1 / 2 : ℝ) * σ * Real.sqrt σ * (2 * bryantA σ ^ 2 + σ * bryantA σ * bryantC σ) := by
  have hδ := bryantDelta_spec.1
  intro τ hτ
  have hτp : 0 < τ := hτ.1
  have hτIcc : τ ∈ Icc (-bryantDelta) bryantDelta := ⟨by linarith [hδ, hτ.1], hτ.2⟩
  have hACc := bryantAC_continuousOn
  have hfix := (bryantAC_fixedPoint τ hτIcc).2
  let φ : ℝ → ℝ := fun θ => θ ^ 2 * τ
  let φ' : ℝ → ℝ := fun θ => 2 * θ * τ
  have hφ_deriv : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt φ (φ' θ) θ := fun θ _ =>
    (((hasDerivAt_id' θ).pow 2).mul_const τ).congr_deriv (by dsimp [φ']; ring)
  have hφ_cont : ContinuousOn φ' (uIcc 0 1) :=
    ((continuous_const.mul continuous_id).mul continuous_const).continuousOn
  have hφ_img : φ '' uIcc (0 : ℝ) 1 ⊆ Icc (-bryantDelta) bryantDelta := by
    rintro σ ⟨θ, hθ, rfl⟩
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hθ
    have hθ2 : 0 ≤ θ ^ 2 ∧ θ ^ 2 ≤ 1 := ⟨sq_nonneg θ, by nlinarith [hθ.1, hθ.2]⟩
    rw [mem_Icc, ← abs_le, abs_mul, abs_of_nonneg hθ2.1, abs_of_pos hτp]
    exact (mul_le_mul hθ2.2 hτ.2 hτp.le (by norm_num)).trans_eq (one_mul _)
  have hf_cont : ContinuousOn
      (fun σ => (1 / 2 : ℝ) * σ * Real.sqrt σ * (2 * bryantA σ ^ 2 + σ * bryantA σ * bryantC σ))
      (φ '' uIcc (0 : ℝ) 1) := by
    have hm := hφ_img
    refine (((continuousOn_const.mul continuousOn_id).mul
      Real.continuous_sqrt.continuousOn).mul ?_)
    exact (continuousOn_const.mul ((hACc.1.mono hm).pow 2)).add
      (((continuousOn_id.mul (hACc.1.mono hm)).mul (hACc.2.1.mono hm)))
  have hsub := intervalIntegral.integral_comp_mul_deriv' hφ_deriv hφ_cont hf_cont
  dsimp only [φ, φ', Function.comp_def] at hsub
  simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, one_pow, one_mul] at hsub
  have hint_eq : ∫ θ in (0 : ℝ)..1,
      1 / 2 * (θ ^ 2 * τ) * Real.sqrt (θ ^ 2 * τ) *
        (2 * bryantA (θ ^ 2 * τ) ^ 2 + θ ^ 2 * τ * bryantA (θ ^ 2 * τ) * bryantC (θ ^ 2 * τ)) *
        (2 * θ * τ) =
      τ ^ 2 * Real.sqrt τ * bryantPhi2 bryantA bryantC τ := by
    dsimp only [bryantPhi2]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hθ
    rw [Real.sqrt_mul (sq_nonneg θ), Real.sqrt_sq hθ.1]
    ring
  rw [hint_eq, ← hfix] at hsub
  exact hsub

private lemma bryantAC_eq_traj :
    ∀ τ ∈ Ioc 0 bryantDelta,
      bryantA τ = (1 - (bryantTraj ((1 / 2 : ℝ) * Real.log τ)).1) / τ ∧
      bryantC τ = ((bryantTraj ((1 / 2 : ℝ) * Real.log τ)).2 +
        2 * (bryantTraj ((1 / 2 : ℝ) * Real.log τ)).1 - 4) / τ ^ 2 := by
  have hδ := bryantDelta_spec.1
  have hK_contr := bryantDelta_spec.2.2.2.2.2.2.2
  have hMA : 0 < bryantMA := by dsimp [bryantMA]; linarith [bryantC0_pos]
  have hMC : 0 < bryantMC := by dsimp [bryantMC]; positivity
  let Aγ := bryantAγ
  let Cγ := bryantCγ
  have ⟨hAγ_cont, hCγ_cont, hAγ_bd, hCγ_mc, hAγ_int_eq, hCγ_int_eq⟩ := bryantAγ_Cγ_props
  have hCstar_int_eq := bryantCstar_int_eq
  have hAC_bd := bryantAC_continuousOn
  let SA : Set ℝ := { x | ∃ σ ∈ Ioc 0 bryantDelta, x = |bryantA σ - Aγ σ| }
  let SC : Set ℝ := { x | ∃ σ ∈ Ioc 0 bryantDelta, x = |bryantC σ - Cγ σ| }
  have hSA_ne : SA.Nonempty :=
    ⟨|bryantA bryantDelta - Aγ bryantDelta|, bryantDelta, ⟨hδ, le_rfl⟩, rfl⟩
  have hSC_ne : SC.Nonempty :=
    ⟨|bryantC bryantDelta - Cγ bryantDelta|, bryantDelta, ⟨hδ, le_rfl⟩, rfl⟩
  have hSA_bdd : BddAbove SA := by
    refine ⟨2 * bryantMA, ?_⟩
    rintro _ ⟨σ, hσ, rfl⟩
    have hσIcc : σ ∈ Icc (-bryantDelta) bryantDelta := ⟨by linarith [hδ, hσ.1], hσ.2⟩
    have h1 := (hAC_bd.2.2 σ hσIcc).2.1
    have h2 := (hAγ_bd σ hσ).2.2.1
    calc |bryantA σ - Aγ σ| ≤ |bryantA σ| + |Aγ σ| := abs_sub _ _
      _ ≤ 2 * bryantMA := by linarith
  have hSC_bdd : BddAbove SC := by
    refine ⟨2 * bryantMC, ?_⟩
    rintro _ ⟨σ, hσ, rfl⟩
    have hσIcc : σ ∈ Icc (-bryantDelta) bryantDelta := ⟨by linarith [hδ, hσ.1], hσ.2⟩
    have h1 := (hAC_bd.2.2 σ hσIcc).2.2
    have h2 := hCγ_mc σ hσ
    calc |bryantC σ - Cγ σ| ≤ |bryantC σ| + |Cγ σ| := abs_sub _ _
      _ ≤ 2 * bryantMC := by linarith
  let DA := sSup SA
  let DC := sSup SC
  have hDA_nn : 0 ≤ DA := Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)
  have hDC_nn : 0 ≤ DC := Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)
  have hDA_le : ∀ σ ∈ Ioc 0 bryantDelta, |bryantA σ - Aγ σ| ≤ DA := fun σ hσ =>
    le_csSup hSA_bdd ⟨σ, hσ, rfl⟩
  have hDC_le : ∀ σ ∈ Ioc 0 bryantDelta, |bryantC σ - Cγ σ| ≤ DC := fun σ hσ =>
    le_csSup hSC_bdd ⟨σ, hσ, rfl⟩
  let K1 := (1 / 2 : ℝ) * bryantDelta *
    (1 + 6 * bryantMA + bryantDelta * bryantMC + bryantDelta * bryantMA)
  have hDA_contr : DA ≤ K1 * (DA + DC) := by
    refine csSup_le hSA_ne ?_
    rintro _ ⟨τ, hτ, rfl⟩
    have hτp : 0 < τ := hτ.1
    have hτIcc : τ ∈ Icc (-bryantDelta) bryantDelta := ⟨by linarith [hδ, hτ.1], hτ.2⟩
    have hAstar_eq := (bryantAC_fixedPoint τ hτIcc).1
    have hAγ_eq : Aγ τ = bryantC0 +
        (1 / 2 : ℝ) * ∫ σ in (0 : ℝ)..τ, (Cγ σ - 3 * Aγ σ ^ 2 - σ * Aγ σ * Cγ σ) :=
      hAγ_int_eq τ hτ
    dsimp only [bryantPhi1] at hAstar_eq
    have hm : Ioc 0 τ ⊆ Ioc 0 bryantDelta := fun σ hσ => ⟨hσ.1, hσ.2.trans hτ.2⟩
    have hIcc_sub : Icc 0 τ ⊆ Icc (-bryantDelta) bryantDelta := fun σ hσ =>
      ⟨by linarith [hδ, hσ.1], hσ.2.trans hτ.2⟩
    have hInt1 : IntervalIntegrable
        (fun σ => bryantC σ - 3 * bryantA σ ^ 2 - σ * bryantA σ * bryantC σ) volume 0 τ :=
      (((hAC_bd.2.1.sub (continuousOn_const.mul (hAC_bd.1.pow 2))).sub
        ((continuousOn_id.mul hAC_bd.1).mul hAC_bd.2.1)).mono
          (by rw [uIcc_of_le hτp.le]; exact hIcc_sub)).intervalIntegrable
    have hInt2 : IntervalIntegrable
        (fun σ => Cγ σ - 3 * Aγ σ ^ 2 - σ * Aγ σ * Cγ σ) volume 0 τ := by
      have hm' : Ioc 0 τ ⊆ Ioc 0 bryantDelta := hm
      have hK_A : 0 ≤ (1 / 2 : ℝ) *
          (bryantMC + 3 * bryantMA ^ 2 + bryantDelta * bryantMA * bryantMC) := by positivity
      have hf_cont : ContinuousOn (fun σ => Cγ σ - 3 * Aγ σ ^ 2 - σ * Aγ σ * Cγ σ) (Ioc 0 τ) :=
        ((hCγ_cont.mono hm').sub (continuousOn_const.mul ((hAγ_cont.mono hm').pow 2))).sub
          ((continuousOn_id.mul (hAγ_cont.mono hm')).mul (hCγ_cont.mono hm'))
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτp.le]
      refine IntegrableOn.of_bound (by simp)
        (hf_cont.aestronglyMeasurable measurableSet_Ioc)
        (bryantMC + 3 * bryantMA ^ 2 + bryantDelta * bryantMA * bryantMC) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ
      have hσm := hm' hσ
      have hAs := (hAγ_bd σ hσm).2.2.1
      have hCs := hCγ_mc σ hσm
      have hσδ : |σ| ≤ bryantDelta := by rw [abs_of_pos hσ.1]; exact hσm.2
      rw [Real.norm_eq_abs]
      calc |Cγ σ - 3 * Aγ σ ^ 2 - σ * Aγ σ * Cγ σ|
          ≤ |Cγ σ| + |3 * Aγ σ ^ 2| + |σ * Aγ σ * Cγ σ| := by
            calc _ ≤ |Cγ σ - 3 * Aγ σ ^ 2| + |σ * Aγ σ * Cγ σ| := abs_sub _ _
              _ ≤ _ := by gcongr; exact abs_sub _ _
        _ = |Cγ σ| + 3 * |Aγ σ| ^ 2 + |σ| * |Aγ σ| * |Cγ σ| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow, abs_mul, abs_mul]
        _ ≤ _ := by gcongr
    have hdiff_eq : bryantA τ - Aγ τ = 1 / 2 * ∫ σ in (0 : ℝ)..τ,
        ((bryantC σ - 3 * bryantA σ ^ 2 - σ * bryantA σ * bryantC σ) -
          (Cγ σ - 3 * Aγ σ ^ 2 - σ * Aγ σ * Cγ σ)) := by
      rw [hAstar_eq, hAγ_eq, add_sub_add_left_eq_sub, ← mul_sub,
        ← intervalIntegral.integral_sub hInt1 hInt2]
    rw [hdiff_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hbd : ∀ σ ∈ Ioc 0 τ,
        |(bryantC σ - 3 * bryantA σ ^ 2 - σ * bryantA σ * bryantC σ) -
          (Cγ σ - 3 * Aγ σ ^ 2 - σ * Aγ σ * Cγ σ)| ≤
        (1 + 6 * bryantMA + bryantDelta * bryantMC + bryantDelta * bryantMA) * (DA + DC) := by
      intro σ hσ
      have hσp : 0 < σ := hσ.1
      have hσm := hm hσ
      have hσIcc : σ ∈ Icc (-bryantDelta) bryantDelta := ⟨by linarith [hδ, hσm.1], hσm.2⟩
      have hA1 := (hAC_bd.2.2 σ hσIcc).2.1
      have hC1 := (hAC_bd.2.2 σ hσIcc).2.2
      have hA2 := (hAγ_bd σ hσm).2.2.1
      have hdA : |bryantA σ - Aγ σ| ≤ DA := hDA_le σ hσm
      have hdC : |bryantC σ - Cγ σ| ≤ DC := hDC_le σ hσm
      have hσδ : |σ| ≤ bryantDelta := by rw [abs_of_pos hσ.1]; exact hσm.2
      have heq : (bryantC σ - 3 * bryantA σ ^ 2 - σ * bryantA σ * bryantC σ) -
          (Cγ σ - 3 * Aγ σ ^ 2 - σ * Aγ σ * Cγ σ) =
          (bryantC σ - Cγ σ) - 3 * (bryantA σ + Aγ σ) * (bryantA σ - Aγ σ) -
            σ * (bryantA σ - Aγ σ) * bryantC σ - σ * Aγ σ * (bryantC σ - Cγ σ) := by ring
      rw [heq]
      have hsum : |bryantA σ + Aγ σ| ≤ 2 * bryantMA := (abs_add_le _ _).trans (by linarith)
      calc |(bryantC σ - Cγ σ) - 3 * (bryantA σ + Aγ σ) * (bryantA σ - Aγ σ) -
              σ * (bryantA σ - Aγ σ) * bryantC σ - σ * Aγ σ * (bryantC σ - Cγ σ)|
          ≤ |bryantC σ - Cγ σ| + |3 * (bryantA σ + Aγ σ) * (bryantA σ - Aγ σ)| +
              |σ * (bryantA σ - Aγ σ) * bryantC σ| + |σ * Aγ σ * (bryantC σ - Cγ σ)| := by
            calc _ ≤ |(bryantC σ - Cγ σ) - 3 * (bryantA σ + Aγ σ) * (bryantA σ - Aγ σ) -
                  σ * (bryantA σ - Aγ σ) * bryantC σ| + |σ * Aγ σ * (bryantC σ - Cγ σ)| :=
                abs_sub _ _
              _ ≤ |(bryantC σ - Cγ σ) - 3 * (bryantA σ + Aγ σ) * (bryantA σ - Aγ σ)| +
                  |σ * (bryantA σ - Aγ σ) * bryantC σ| + _ := by gcongr; exact abs_sub _ _
              _ ≤ _ := by gcongr; exact abs_sub _ _
        _ = |bryantC σ - Cγ σ| + 3 * |bryantA σ + Aγ σ| * |bryantA σ - Aγ σ| +
              |σ| * |bryantA σ - Aγ σ| * |bryantC σ| + |σ| * |Aγ σ| * |bryantC σ - Cγ σ| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_mul, abs_mul,
              abs_mul, abs_mul]
        _ ≤ DC + 3 * (2 * bryantMA) * DA + bryantDelta * DA * bryantMC +
              bryantDelta * bryantMA * DC := by gcongr
        _ ≤ (1 + 6 * bryantMA + bryantDelta * bryantMC + bryantDelta * bryantMA) * (DA + DC) := by
            have hnn1 : 0 ≤ 6 * bryantMA + bryantDelta * bryantMC := by positivity
            have hnn2 : 0 ≤ 1 + bryantDelta * bryantMA := by positivity
            nlinarith
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (1 + 6 * bryantMA + bryantDelta * bryantMC + bryantDelta * bryantMA) * (DA + DC))
      (fun σ hσ => by
        rw [uIoc_of_le hτp.le] at hσ
        rw [Real.norm_eq_abs]
        exact hbd σ hσ)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hτp, mul_comm _ τ] at hnorm
    have hint_le : |∫ σ in (0 : ℝ)..τ, _| ≤
        bryantDelta *
          ((1 + 6 * bryantMA + bryantDelta * bryantMC + bryantDelta * bryantMA) * (DA + DC)) :=
      hnorm.trans (mul_le_mul_of_nonneg_right hτ.2 (by positivity))
    calc 1 / 2 * |∫ σ in (0 : ℝ)..τ, _|
        ≤ 1 / 2 * (bryantDelta *
            ((1 + 6 * bryantMA + bryantDelta * bryantMC + bryantDelta * bryantMA) * (DA + DC))) :=
          mul_le_mul_of_nonneg_left hint_le (by norm_num)
      _ = K1 * (DA + DC) := by dsimp [K1]; ring
  have hDC_contr :
      DC ≤ ((4 / 5 : ℝ) * bryantMA + (1 / 5 : ℝ) * bryantDelta * bryantMC) * DA +
        (1 / 5 : ℝ) * bryantDelta * bryantMA * DC := by
    refine csSup_le hSC_ne ?_
    rintro _ ⟨τ, hτ, rfl⟩
    have hτp : 0 < τ := hτ.1
    have hm : Ioc 0 τ ⊆ Ioc 0 bryantDelta := fun σ hσ => ⟨hσ.1, hσ.2.trans hτ.2⟩
    have hIcc_sub : Icc 0 τ ⊆ Icc (-bryantDelta) bryantDelta := fun σ hσ =>
      ⟨by linarith [hδ, hσ.1], hσ.2.trans hτ.2⟩
    have h1 := hCstar_int_eq τ hτ
    have h2 : τ ^ 2 * Real.sqrt τ * Cγ τ = ∫ σ in (0 : ℝ)..τ,
        (1 / 2 : ℝ) * σ * Real.sqrt σ * (2 * Aγ σ ^ 2 + σ * Aγ σ * Cγ σ) :=
      hCγ_int_eq τ hτ
    have hInt1 : IntervalIntegrable (fun σ => (1 / 2 : ℝ) * σ * Real.sqrt σ *
        (2 * bryantA σ ^ 2 + σ * bryantA σ * bryantC σ)) volume 0 τ :=
      (((continuousOn_const.mul continuousOn_id).mul Real.continuous_sqrt.continuousOn).mul
        ((continuousOn_const.mul ((hAC_bd.1.mono hIcc_sub).pow 2)).add
          (((continuousOn_id.mul (hAC_bd.1.mono hIcc_sub)).mul
            (hAC_bd.2.1.mono hIcc_sub))))).intervalIntegrable_of_Icc hτp.le
    have hInt2 : IntervalIntegrable (fun σ => (1 / 2 : ℝ) * σ * Real.sqrt σ *
        (2 * Aγ σ ^ 2 + σ * Aγ σ * Cγ σ)) volume 0 τ := by
      let K_F := (1 / 2 : ℝ) * τ * Real.sqrt τ *
        (2 * bryantMA ^ 2 + bryantMA * (bryantDelta * bryantMC))
      have hF_cont : ContinuousOn (fun σ =>
          (1 / 2 : ℝ) * σ * Real.sqrt σ * (2 * Aγ σ ^ 2 + σ * Aγ σ * Cγ σ)) (Ioc 0 τ) :=
        ((continuousOn_const.mul continuousOn_id).mul Real.continuous_sqrt.continuousOn).mul
          ((continuousOn_const.mul ((hAγ_cont.mono hm).pow 2)).add
            ((continuousOn_id.mul (hAγ_cont.mono hm)).mul (hCγ_cont.mono hm)))
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτp.le]
      refine IntegrableOn.of_bound (by simp)
        (hF_cont.aestronglyMeasurable measurableSet_Ioc) K_F ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ
      have hσp : 0 < σ := hσ.1
      have hσm := hm hσ
      have hAs := (hAγ_bd σ hσm).2.2.1
      have hCs := hCγ_mc σ hσm
      have hσδ : |σ| ≤ bryantDelta := by rw [abs_of_pos hσp]; exact hσm.2
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * σ * Real.sqrt σ)]
      have hinner : |2 * Aγ σ ^ 2 + σ * Aγ σ * Cγ σ| ≤
          2 * bryantMA ^ 2 + bryantMA * (bryantDelta * bryantMC) := by
        calc _ ≤ |2 * Aγ σ ^ 2| + |σ * Aγ σ * Cγ σ| := abs_add_le _ _
          _ = 2 * |Aγ σ| ^ 2 + |Aγ σ| * (|σ| * |Cγ σ|) := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow,
                show σ * Aγ σ * Cγ σ = Aγ σ * (σ * Cγ σ) by ring, abs_mul, abs_mul]
          _ ≤ 2 * bryantMA ^ 2 + bryantMA * (bryantDelta * bryantMC) := by gcongr
      have hsq : Real.sqrt σ ≤ Real.sqrt τ := Real.sqrt_le_sqrt hσ.2
      have hσt : σ ≤ τ := hσ.2
      calc (1 / 2 : ℝ) * σ * Real.sqrt σ * |2 * Aγ σ ^ 2 + σ * Aγ σ * Cγ σ|
          ≤ (1 / 2 : ℝ) * τ * Real.sqrt τ *
              (2 * bryantMA ^ 2 + bryantMA * (bryantDelta * bryantMC)) := by gcongr
        _ = K_F := rfl
    have hdiff_eq : τ ^ 2 * Real.sqrt τ * (bryantC τ - Cγ τ) = ∫ σ in (0 : ℝ)..τ,
        (1 / 2 : ℝ) * σ * Real.sqrt σ *
          ((2 * bryantA σ ^ 2 + σ * bryantA σ * bryantC σ) -
            (2 * Aγ σ ^ 2 + σ * Aγ σ * Cγ σ)) := by
      rw [mul_sub, h1, h2, ← intervalIntegral.integral_sub hInt1 hInt2]
      refine intervalIntegral.integral_congr fun σ _ => by ring
    have hden_pos : 0 < τ ^ 2 * Real.sqrt τ := mul_pos (sq_pos_of_pos hτp) (Real.sqrt_pos.mpr hτp)
    have habs_mul : τ ^ 2 * Real.sqrt τ * |bryantC τ - Cγ τ| =
        |τ ^ 2 * Real.sqrt τ * (bryantC τ - Cγ τ)| := by
      rw [abs_mul, abs_of_pos hden_pos]
    have hbd_int : ∀ σ ∈ Ioc 0 τ,
        |(1 / 2 : ℝ) * σ * Real.sqrt σ *
            ((2 * bryantA σ ^ 2 + σ * bryantA σ * bryantC σ) -
              (2 * Aγ σ ^ 2 + σ * Aγ σ * Cγ σ))| ≤
          ((1 / 2 : ℝ) * ((4 * bryantMA + bryantDelta * bryantMC) * DA +
            bryantDelta * bryantMA * DC)) * (σ * Real.sqrt σ) := by
      intro σ hσ
      have hσp : 0 < σ := hσ.1
      have hσm := hm hσ
      have hσIcc : σ ∈ Icc (-bryantDelta) bryantDelta := ⟨by linarith [hδ, hσm.1], hσm.2⟩
      have hA1 := (hAC_bd.2.2 σ hσIcc).2.1
      have hC1 := (hAC_bd.2.2 σ hσIcc).2.2
      have hA2 := (hAγ_bd σ hσm).2.2.1
      have hdA : |bryantA σ - Aγ σ| ≤ DA := hDA_le σ hσm
      have hdC : |bryantC σ - Cγ σ| ≤ DC := hDC_le σ hσm
      have hσδ : |σ| ≤ bryantDelta := by rw [abs_of_pos hσ.1]; exact hσm.2
      have hsum : |bryantA σ + Aγ σ| ≤ 2 * bryantMA := (abs_add_le _ _).trans (by linarith)
      have heq : (2 * bryantA σ ^ 2 + σ * bryantA σ * bryantC σ) -
          (2 * Aγ σ ^ 2 + σ * Aγ σ * Cγ σ) =
          2 * (bryantA σ + Aγ σ) * (bryantA σ - Aγ σ) +
            σ * (bryantA σ - Aγ σ) * bryantC σ + σ * Aγ σ * (bryantC σ - Cγ σ) := by ring
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * σ * Real.sqrt σ), heq]
      have h1 : |2 * (bryantA σ + Aγ σ) * (bryantA σ - Aγ σ) +
            σ * (bryantA σ - Aγ σ) * bryantC σ + σ * Aγ σ * (bryantC σ - Cγ σ)| ≤
          (4 * bryantMA + bryantDelta * bryantMC) * DA + bryantDelta * bryantMA * DC := by
        calc _ ≤ |2 * (bryantA σ + Aγ σ) * (bryantA σ - Aγ σ) +
                σ * (bryantA σ - Aγ σ) * bryantC σ| + |σ * Aγ σ * (bryantC σ - Cγ σ)| :=
              abs_add_le _ _
          _ ≤ |2 * (bryantA σ + Aγ σ) * (bryantA σ - Aγ σ)| +
                |σ * (bryantA σ - Aγ σ) * bryantC σ| + |σ * Aγ σ * (bryantC σ - Cγ σ)| := by
              gcongr; exact abs_add_le _ _
          _ = 2 * |bryantA σ + Aγ σ| * |bryantA σ - Aγ σ| +
                |σ| * |bryantA σ - Aγ σ| * |bryantC σ| + |σ| * |Aγ σ| * |bryantC σ - Cγ σ| := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_mul,
                abs_mul, abs_mul]
          _ ≤ 2 * (2 * bryantMA) * DA + bryantDelta * DA * bryantMC +
                bryantDelta * bryantMA * DC := by gcongr
          _ = (4 * bryantMA + bryantDelta * bryantMC) * DA + bryantDelta * bryantMA * DC := by ring
      have hfac_nn : 0 ≤ (1 / 2 : ℝ) * σ * Real.sqrt σ := by positivity
      calc (1 / 2 : ℝ) * σ * Real.sqrt σ *
              |2 * (bryantA σ + Aγ σ) * (bryantA σ - Aγ σ) +
                σ * (bryantA σ - Aγ σ) * bryantC σ + σ * Aγ σ * (bryantC σ - Cγ σ)|
          ≤ (1 / 2 : ℝ) * σ * Real.sqrt σ *
              ((4 * bryantMA + bryantDelta * bryantMC) * DA + bryantDelta * bryantMA * DC) :=
            mul_le_mul_of_nonneg_left h1 hfac_nn
        _ = ((1 / 2 : ℝ) * ((4 * bryantMA + bryantDelta * bryantMC) * DA +
              bryantDelta * bryantMA * DC)) * (σ * Real.sqrt σ) := by ring
    have hnorm : |∫ σ in (0 : ℝ)..τ, (1 / 2 : ℝ) * σ * Real.sqrt σ *
        ((2 * bryantA σ ^ 2 + σ * bryantA σ * bryantC σ) -
          (2 * Aγ σ ^ 2 + σ * Aγ σ * Cγ σ))| ≤
        ∫ σ in (0 : ℝ)..τ, |(1 / 2 : ℝ) * σ * Real.sqrt σ *
          ((2 * bryantA σ ^ 2 + σ * bryantA σ * bryantC σ) -
            (2 * Aγ σ ^ 2 + σ * Aγ σ * Cγ σ))| :=
      intervalIntegral.abs_integral_le_integral_abs hτp.le
    have hmono : ∫ σ in (0 : ℝ)..τ, |(1 / 2 : ℝ) * σ * Real.sqrt σ *
          ((2 * bryantA σ ^ 2 + σ * bryantA σ * bryantC σ) -
            (2 * Aγ σ ^ 2 + σ * Aγ σ * Cγ σ))| ≤
        ((1 / 2 : ℝ) * ((4 * bryantMA + bryantDelta * bryantMC) * DA +
          bryantDelta * bryantMA * DC)) * ∫ σ in (0 : ℝ)..τ, σ * Real.sqrt σ := by
      have hInt_diff : IntervalIntegrable (fun σ => |(1 / 2 : ℝ) * σ * Real.sqrt σ *
          ((2 * bryantA σ ^ 2 + σ * bryantA σ * bryantC σ) -
            (2 * Aγ σ ^ 2 + σ * Aγ σ * Cγ σ))|) volume 0 τ := by
        simpa only [← mul_sub] using (hInt1.sub hInt2).abs
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_ae_restrict hτp.le hInt_diff
        ((continuous_const.mul (continuous_id.mul Real.continuous_sqrt)).intervalIntegrable 0 τ) ?_
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      refine Eventually.of_forall fun σ hσ => ?_
      rcases eq_or_lt_of_le hσ.1 with rfl | hσp
      · simp
      · exact hbd_int σ ⟨hσp, hσ.2⟩
    rw [integral_mul_sqrt_eq hτp.le] at hmono
    have hmul_le : τ ^ 2 * Real.sqrt τ * |bryantC τ - Cγ τ| ≤
        (τ ^ 2 * Real.sqrt τ) *
          (((4 / 5 : ℝ) * bryantMA + (1 / 5 : ℝ) * bryantDelta * bryantMC) * DA +
            (1 / 5 : ℝ) * bryantDelta * bryantMA * DC) := by
      rw [habs_mul, hdiff_eq]
      calc _ ≤ ((1 / 2 : ℝ) * ((4 * bryantMA + bryantDelta * bryantMC) * DA +
              bryantDelta * bryantMA * DC)) * ((2 / 5 : ℝ) * τ ^ 2 * Real.sqrt τ) :=
            hnorm.trans hmono
        _ = _ := by ring
    exact le_of_mul_le_mul_left hmul_le hden_pos
  have hsum_le : DA + DC ≤ (1 / 2 : ℝ) * (DA + DC) := by
    have h1 : (4 / 5 : ℝ) * bryantMA + (1 / 5 : ℝ) * bryantDelta * bryantMC ≥ 0 := by positivity
    have h2 : DA ≤ DA + DC := le_add_of_nonneg_right hDC_nn
    have h3 : DC ≤ DA + DC := le_add_of_nonneg_left hDA_nn
    calc DA + DC
        ≤ K1 * (DA + DC) + (((4 / 5 : ℝ) * bryantMA + (1 / 5 : ℝ) * bryantDelta * bryantMC) *
            DA + (1 / 5 : ℝ) * bryantDelta * bryantMA * DC) := add_le_add hDA_contr hDC_contr
      _ ≤ K1 * (DA + DC) + (((4 / 5 : ℝ) * bryantMA + (1 / 5 : ℝ) * bryantDelta * bryantMC) *
            (K1 * (DA + DC)) + (1 / 5 : ℝ) * bryantDelta * bryantMA * (DA + DC)) := by
          gcongr
      _ = ((1 + ((4 / 5 : ℝ) * bryantMA + (1 / 5 : ℝ) * bryantDelta * bryantMC)) * K1 +
            (1 / 5 : ℝ) * bryantDelta * bryantMA) * (DA + DC) := by ring
      _ ≤ (1 / 2 : ℝ) * (DA + DC) := mul_le_mul_of_nonneg_right hK_contr (add_nonneg hDA_nn hDC_nn)
  have hDA0 : DA = 0 := by linarith
  have hDC0 : DC = 0 := by linarith
  intro τ hτ
  have hA0 : |bryantA τ - Aγ τ| ≤ 0 := (hDA_le τ hτ).trans_eq hDA0
  have hC0 : |bryantC τ - Cγ τ| ≤ 0 := (hDC_le τ hτ).trans_eq hDC0
  exact ⟨sub_eq_zero.mp (abs_nonpos_iff.mp hA0), sub_eq_zero.mp (abs_nonpos_iff.mp hC0)⟩

/-! ### Part C: Smooth warping function `bryantW` and potential `bryantFRad` -/

private lemma contDiff_intervalIntegral_right {a : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun t => ∫ s in a..t, f s) := by
  refine contDiffOn_univ.mp (contDiffOn_infty.mpr fun k => ?_)
  have h1 : ContDiffOn ℝ (k + 1 : ℕ) (fun t => ∫ s in a..t, f s) univ :=
    contDiffOn_succ_of_hasDerivAt isOpen_univ (fun t _ =>
      intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable a t)
        (hf.continuous.stronglyMeasurableAtFilter _ _) hf.continuous.continuousAt)
      (hf.of_le (by simp)).contDiffOn
  exact h1.of_le (by simp)

private lemma eq_on_Iio_of_hasDerivAt_eq {B : ℝ} {f g f' : ℝ → ℝ}
    (hf : ∀ t ∈ Iio B, HasDerivAt f (f' t) t)
    (hg : ∀ t ∈ Iio B, HasDerivAt g (f' t) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Iio B) (heq : f t₀ = g t₀) :
    ∀ t ∈ Iio B, f t = g t := by
  intro t ht
  have hd : ∀ s ∈ Iio B, HasDerivAt (fun u => f u - g u) 0 s := fun s hs => by
    have hsub := ((hf s hs).sub (hg s hs)).congr_deriv (sub_self (f' s))
    exact hsub.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have h0 : f t₀ - g t₀ = 0 := sub_eq_zero.mpr heq
  rcases lt_trichotomy t t₀ with hlt | rfl | hgt
  · have hcont : ContinuousOn (fun u => f u - g u) (Icc t t₀) := fun s hs =>
      (hd s (lt_of_le_of_lt hs.2 ht₀)).continuousAt.continuousWithinAt
    have hder : ∀ s ∈ Ioo t t₀, HasDerivAt (fun u => f u - g u) ((fun _ => (0 : ℝ)) s) s :=
      fun s hs => hd s (lt_trans hs.2 ht₀)
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun u => f u - g u) (fun _ => (0 : ℝ))
      hlt hcont hder
    have hd0 : (f t₀ - g t₀ - (f t - g t)) / (t₀ - t) = 0 := by simpa using hc.symm
    have hnum := (div_eq_zero_iff.mp hd0).resolve_right (sub_ne_zero.mpr hlt.ne')
    linarith
  · exact heq
  · have hcont : ContinuousOn (fun u => f u - g u) (Icc t₀ t) := fun s hs =>
      (hd s (lt_of_le_of_lt hs.2 ht)).continuousAt.continuousWithinAt
    have hder : ∀ s ∈ Ioo t₀ t, HasDerivAt (fun u => f u - g u) ((fun _ => (0 : ℝ)) s) s :=
      fun s hs => hd s (lt_trans hs.2 ht)
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun u => f u - g u) (fun _ => (0 : ℝ))
      hgt hcont hder
    have hd0 : (f t - g t - (f t₀ - g t₀)) / (t - t₀) = 0 := by simpa using hc.symm
    have hnum := (div_eq_zero_iff.mp hd0).resolve_right (sub_ne_zero.mpr hgt.ne')
    linarith

private lemma bryantTraj_contDiff : ContDiff ℝ ∞ bryantTraj := by
  have hk : ∀ k : ℕ,
      ContDiff ℝ k (Prod.fst ∘ bryantTraj) ∧ ContDiff ℝ k (Prod.snd ∘ bryantTraj) := by
    intro k
    induction k with
    | zero =>
      have hcont : Continuous bryantTraj :=
        continuous_iff_continuousAt.mpr fun t => (bryantTraj_spec.1 t).continuousAt
      exact ⟨contDiff_zero.mpr (continuous_fst.comp hcont),
        contDiff_zero.mpr (continuous_snd.comp hcont)⟩
    | succ k ih =>
      have h1 : ContDiffOn ℝ (k + 1 : ℕ) (Prod.fst ∘ bryantTraj) univ :=
        contDiffOn_succ_of_hasDerivAt isOpen_univ
          (fun t _ => BryantODE.hasDerivAt_fst_at (bryantTraj_spec.1 t))
          ((((ih.1.mul (ih.1.sub ih.2)).add contDiff_const)).contDiffOn)
      have h2 : ContDiffOn ℝ (k + 1 : ℕ) (Prod.snd ∘ bryantTraj) univ :=
        contDiffOn_succ_of_hasDerivAt isOpen_univ
          (fun t _ => BryantODE.hasDerivAt_snd_at (bryantTraj_spec.1 t))
          ((ih.1.mul (ih.2.sub (contDiff_const.mul ih.1))).contDiffOn)
      exact ⟨contDiffOn_univ.mp h1, contDiffOn_univ.mp h2⟩
  have hfst : ContDiff ℝ ∞ (Prod.fst ∘ bryantTraj) :=
    contDiffOn_univ.mp (contDiffOn_infty.mpr fun k => (hk k).1.contDiffOn)
  have hsnd : ContDiff ℝ ∞ (Prod.snd ∘ bryantTraj) :=
    contDiffOn_univ.mp (contDiffOn_infty.mpr fun k => (hk k).2.contDiffOn)
  exact hfst.prodMk hsnd

private lemma bryantA_hasDerivAt {τ : ℝ} (hτ : τ ∈ Ioo (-bryantDelta) bryantDelta) :
    HasDerivAt bryantA
      ((1 / 2 : ℝ) * (bryantC τ - 3 * bryantA τ ^ 2 - τ * bryantA τ * bryantC τ)) τ := by
  have hδ := bryantDelta_spec.1
  have h0 : (0 : ℝ) ∈ Ioo (-bryantDelta) bryantDelta := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hcont : ContinuousOn
      (fun σ => (1 / 2 : ℝ) * (bryantC σ - 3 * bryantA σ ^ 2 - σ * bryantA σ * bryantC σ))
      (Ioo (-bryantDelta) bryantDelta) := by
    have hAC := bryantAC_continuousOn
    refine continuousOn_const.mul (((hAC.2.1.sub (continuousOn_const.mul
      (hAC.1.pow 2))).sub ((continuousOn_id.mul hAC.1).mul hAC.2.1)).mono Ioo_subset_Icc_self)
  have hder := hasDerivAt_intervalIntegral_right_Ioo (c := bryantC0) h0 hcont hτ
  refine hder.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hτ) ?_)
  intro σ hσ
  have hfix := (bryantAC_fixedPoint σ (Ioo_subset_Icc_self hσ)).1
  dsimp only [bryantPhi1] at hfix
  rw [← intervalIntegral.integral_const_mul] at hfix
  exact hfix

private noncomputable def bryantEw (τ : ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * ∫ σ in (0 : ℝ)..τ, bryantA σ)

private lemma bryantEw_zero : bryantEw 0 = 1 := by
  simp [bryantEw]

private lemma bryantEw_pos (τ : ℝ) : 0 < bryantEw τ :=
  Real.exp_pos _

private lemma bryantEw_contDiffOn :
    ContDiffOn ℝ ∞ bryantEw (Ioo (-bryantDelta) bryantDelta) := by
  have hδ := bryantDelta_spec.1
  have hint : ContDiffOn ℝ ∞ (fun τ => -(1 / 2 : ℝ) * ∫ σ in (0 : ℝ)..τ, bryantA σ)
      (Ioo (-bryantDelta) bryantDelta) := by
    refine contDiffOn_infty.mpr fun k => ?_
    have hk : ContDiffOn ℝ (k + 1 : ℕ)
        (fun τ => (0 : ℝ) + ∫ σ in (0 : ℝ)..τ, bryantA σ) (Ioo (-bryantDelta) bryantDelta) :=
      contDiffOn_intervalIntegral_succ_of_contDiffOn hδ
        (bryantAC_contDiffOn.1.of_le (by simp))
    exact (contDiffOn_const.mul (hk.congr fun _ _ => (zero_add _).symm)).of_le
      (Nat.cast_le.mpr (Nat.le_succ k))
  exact hint.exp

private lemma bryantEw_hasDerivAt {τ : ℝ} (hτ : τ ∈ Ioo (-bryantDelta) bryantDelta) :
    HasDerivAt bryantEw (-(1 / 2 : ℝ) * bryantA τ * bryantEw τ) τ := by
  have hδ := bryantDelta_spec.1
  have h0 : (0 : ℝ) ∈ Ioo (-bryantDelta) bryantDelta := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hAcont : ContinuousOn bryantA (Ioo (-bryantDelta) bryantDelta) :=
    bryantAC_continuousOn.1.mono Ioo_subset_Icc_self
  have hint := hasDerivAt_intervalIntegral_right_Ioo (c := 0) h0 hAcont hτ
  have hint' : HasDerivAt (fun x => ∫ σ in (0 : ℝ)..x, bryantA σ) (bryantA τ) τ := by
    simpa only [zero_add] using hint
  have hmul := hint'.const_mul (-(1 / 2 : ℝ))
  have hexp := hmul.exp
  refine hexp.congr_deriv ?_
  change bryantEw τ * (-(1 / 2 : ℝ) * bryantA τ) = _
  ring

private noncomputable def bryantEr (τ : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..1, bryantEw (θ ^ 2 * τ)

private lemma bryantEr_zero : bryantEr 0 = 1 := by
  simp [bryantEr, bryantEw_zero]

private lemma bryantEr_pos {τ : ℝ} (hτ : τ ∈ Ioo (-bryantDelta) bryantDelta) :
    0 < bryantEr τ := by
  have hmap : ∀ θ ∈ Icc (0 : ℝ) 1, θ ^ 2 * τ ∈ Ioo (-bryantDelta) bryantDelta := by
    intro θ hθ
    have hθ2 : 0 ≤ θ ^ 2 ∧ θ ^ 2 ≤ 1 := ⟨sq_nonneg θ, by nlinarith [hθ.1, hθ.2]⟩
    rw [mem_Ioo, ← abs_lt, abs_mul, abs_of_nonneg hθ2.1]
    exact (mul_le_mul_of_nonneg_right hθ2.2 (abs_nonneg τ)).trans_lt
      (by simpa [one_mul] using abs_lt.mpr hτ)
  have hcont : ContinuousOn (fun θ : ℝ => bryantEw (θ ^ 2 * τ)) (Icc 0 1) :=
    bryantEw_contDiffOn.continuousOn.comp
      ((continuous_pow 2).mul continuous_const).continuousOn hmap
  exact intervalIntegral.integral_pos (by norm_num) hcont
    (fun θ _ => (bryantEw_pos _).le) ⟨0, ⟨by norm_num, by norm_num⟩, bryantEw_pos _⟩

private lemma bryantEr_contDiffOn :
    ContDiffOn ℝ ∞ bryantEr (Ioo (-bryantDelta) bryantDelta) := by
  have h := contDiffOn_radialPowIntegral bryantDelta_spec.1 0 bryantEw_contDiffOn
  refine h.congr fun τ _ => ?_
  dsimp only [bryantEr]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  ring

private noncomputable def bryantSmap (τ : ℝ) : ℝ := τ * bryantEr τ ^ 2

private lemma bryantSmap_zero : bryantSmap 0 = 0 := by
  simp [bryantSmap]

private lemma bryantSmap_pos {τ : ℝ} (hτ : τ ∈ Ioo 0 bryantDelta) : 0 < bryantSmap τ :=
  mul_pos hτ.1 (sq_pos_of_pos (bryantEr_pos ⟨by linarith [bryantDelta_spec.1, hτ.1], hτ.2⟩))

private lemma bryantSmap_contDiffOn :
    ContDiffOn ℝ ∞ bryantSmap (Ioo (-bryantDelta) bryantDelta) :=
  contDiffOn_id.mul (bryantEr_contDiffOn.pow 2)

private lemma bryantSmap_hasDerivAt_zero : HasDerivAt bryantSmap 1 0 := by
  have hδ := bryantDelta_spec.1
  have h0 : (0 : ℝ) ∈ Ioo (-bryantDelta) bryantDelta := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hdiff : DifferentiableAt ℝ bryantEr 0 :=
    (bryantEr_contDiffOn.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds h0)
  have hmul := (hasDerivAt_id' (0 : ℝ)).mul (hdiff.hasDerivAt.pow 2)
  refine hmul.congr_deriv ?_
  simp [bryantEr_zero]

private lemma bryantDelta0_exists :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ bryantDelta ∧ ∀ τ ∈ Ioo (-δ₀) δ₀, 0 < deriv bryantSmap τ := by
  have hδ := bryantDelta_spec.1
  have hcont : ContinuousOn (deriv bryantSmap) (Ioo (-bryantDelta) bryantDelta) := by
    have hdiff : DifferentiableOn ℝ bryantSmap (Ioo (-bryantDelta) bryantDelta) :=
      bryantSmap_contDiffOn.differentiableOn (by simp)
    have hd : ContDiffOn ℝ 1 bryantSmap (Ioo (-bryantDelta) bryantDelta) :=
      bryantSmap_contDiffOn.of_le (by simp)
    have hcontWithin := hd.continuousOn_derivWithin isOpen_Ioo.uniqueDiffOn (by simp)
    refine hcontWithin.congr fun τ hτ => ?_
    exact ((hdiff.differentiableAt (isOpen_Ioo.mem_nhds hτ)).derivWithin
      (isOpen_Ioo.uniqueDiffOn τ hτ)).symm
  have h0 : (0 : ℝ) ∈ Ioo (-bryantDelta) bryantDelta := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hcontAt : ContinuousAt (deriv bryantSmap) 0 := hcont.continuousAt (isOpen_Ioo.mem_nhds h0)
  have hpos0 : 0 < deriv bryantSmap 0 := by rw [bryantSmap_hasDerivAt_zero.deriv]; norm_num
  have hev : ∀ᶠ τ in 𝓝 (0 : ℝ), 0 < deriv bryantSmap τ :=
    hcontAt.tendsto.eventually (Ioi_mem_nhds hpos0)
  obtain ⟨r, hrp, hr⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨min r bryantDelta, lt_min hrp hδ, min_le_right _ _, fun τ hτ => ?_⟩
  apply hr
  rw [Real.dist_eq, sub_zero, abs_lt]
  exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hτ.1, lt_of_lt_of_le hτ.2 (min_le_left _ _)⟩

private noncomputable def bryantDelta0 : ℝ := Classical.choose bryantDelta0_exists

private lemma bryantDelta0_spec :
    0 < bryantDelta0 ∧ bryantDelta0 ≤ bryantDelta ∧
      ∀ τ ∈ Ioo (-bryantDelta0) bryantDelta0, 0 < deriv bryantSmap τ :=
  Classical.choose_spec bryantDelta0_exists

private lemma bryantTauOfS_exists :
    ∃ g : ℝ → ℝ, ∃ η : ℝ, 0 < η ∧
      Ioo (-η) η ⊆ bryantSmap '' Ioo (-bryantDelta0) bryantDelta0 ∧
      IsOpen (bryantSmap '' Ioo (-bryantDelta0) bryantDelta0) ∧
      ContDiffOn ℝ ∞ g (bryantSmap '' Ioo (-bryantDelta0) bryantDelta0) ∧
      (∀ τ ∈ Ioo (-bryantDelta0) bryantDelta0, g (bryantSmap τ) = τ) ∧
      (∀ s ∈ bryantSmap '' Ioo (-bryantDelta0) bryantDelta0,
        g s ∈ Ioo (-bryantDelta0) bryantDelta0 ∧ bryantSmap (g s) = s) ∧
      (∀ s ∈ bryantSmap '' Ioo (-bryantDelta0) bryantDelta0,
        HasDerivAt g (deriv bryantSmap (g s))⁻¹ s) := by
  have hδ0 := bryantDelta0_spec.1
  have hsub : Ioo (-bryantDelta0) bryantDelta0 ⊆ Ioo (-bryantDelta) bryantDelta := fun τ hτ =>
    ⟨lt_of_le_of_lt (neg_le_neg bryantDelta0_spec.2.1) hτ.1,
      lt_of_lt_of_le hτ.2 bryantDelta0_spec.2.1⟩
  obtain ⟨g, hV_open, hg_cd, hgf, hg_mem, hg_der⟩ :=
    contDiffOn_strictMono_inv isOpen_Ioo (convex_Ioo _ _)
      (bryantSmap_contDiffOn.mono hsub) bryantDelta0_spec.2.2
  have h0V : (0 : ℝ) ∈ bryantSmap '' Ioo (-bryantDelta0) bryantDelta0 :=
    ⟨0, ⟨neg_lt_zero.mpr hδ0, hδ0⟩, bryantSmap_zero⟩
  obtain ⟨η, hηp, hball⟩ := Metric.isOpen_iff.mp hV_open 0 h0V
  refine ⟨g, η, hηp, fun s hs => hball ?_, hV_open, hg_cd, hgf, hg_mem, hg_der⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
  exact hs

private noncomputable def bryantTauOfS : ℝ → ℝ := Classical.choose bryantTauOfS_exists

private noncomputable def bryantEta : ℝ :=
  Classical.choose (Classical.choose_spec bryantTauOfS_exists)

private lemma bryantTauOfS_spec :
    0 < bryantEta ∧
      Ioo (-bryantEta) bryantEta ⊆ bryantSmap '' Ioo (-bryantDelta0) bryantDelta0 ∧
      IsOpen (bryantSmap '' Ioo (-bryantDelta0) bryantDelta0) ∧
      ContDiffOn ℝ ∞ bryantTauOfS (bryantSmap '' Ioo (-bryantDelta0) bryantDelta0) ∧
      (∀ τ ∈ Ioo (-bryantDelta0) bryantDelta0, bryantTauOfS (bryantSmap τ) = τ) ∧
      (∀ s ∈ bryantSmap '' Ioo (-bryantDelta0) bryantDelta0,
        bryantTauOfS s ∈ Ioo (-bryantDelta0) bryantDelta0 ∧ bryantSmap (bryantTauOfS s) = s) ∧
      (∀ s ∈ bryantSmap '' Ioo (-bryantDelta0) bryantDelta0,
        HasDerivAt bryantTauOfS (deriv bryantSmap (bryantTauOfS s))⁻¹ s) :=
  Classical.choose_spec (Classical.choose_spec bryantTauOfS_exists)

private lemma bryantTauOfS_zero : bryantTauOfS 0 = 0 := by
  have hδ0 := bryantDelta0_spec.1
  simpa [bryantSmap_zero] using bryantTauOfS_spec.2.2.2.2.1 0 ⟨neg_lt_zero.mpr hδ0, hδ0⟩

private lemma bryantTauOfS_contDiffOn :
    ContDiffOn ℝ ∞ bryantTauOfS (Ioo (-bryantEta) bryantEta) :=
  bryantTauOfS_spec.2.2.2.1.mono bryantTauOfS_spec.2.1

private lemma bryantTauOfS_mem {s : ℝ} (hs : s ∈ Ioo (-bryantEta) bryantEta) :
    bryantTauOfS s ∈ Ioo (-bryantDelta0) bryantDelta0 ∧
    bryantTauOfS s ∈ Ioo (-bryantDelta) bryantDelta ∧
    bryantSmap (bryantTauOfS s) = s := by
  have h := bryantTauOfS_spec.2.2.2.2.2.1 s (bryantTauOfS_spec.2.1 hs)
  refine ⟨h.1, ⟨lt_of_le_of_lt (neg_le_neg bryantDelta0_spec.2.1) h.1.1,
    lt_of_lt_of_le h.1.2 bryantDelta0_spec.2.1⟩, h.2⟩

private lemma bryantTauOfS_pos {s : ℝ} (hs : s ∈ Ioo 0 bryantEta) : 0 < bryantTauOfS s := by
  have hm := bryantTauOfS_mem ⟨by linarith [bryantTauOfS_spec.1, hs.1], hs.2⟩
  by_contra hle
  have hle0 : bryantTauOfS s ≤ 0 := le_of_not_gt hle
  rcases eq_or_lt_of_le hle0 with heq | hlt
  · have := hm.2.2
    rw [heq, bryantSmap_zero] at this
    linarith [hs.1]
  · have hτ : bryantTauOfS s ∈ Ioo (-bryantDelta) bryantDelta := hm.2.1
    have hEr : 0 < bryantEr (bryantTauOfS s) := bryantEr_pos hτ
    have hs_neg : bryantSmap (bryantTauOfS s) < 0 :=
      mul_neg_of_neg_of_pos hlt (sq_pos_of_pos hEr)
    rw [hm.2.2] at hs_neg
    linarith [hs.1]

private lemma bryantT0_exists :
    ∃ t₀ : ℝ, Real.exp (2 * t₀) < bryantDelta0 ∧
      bryantSmap (Real.exp (2 * t₀)) < bryantEta := by
  have hδ0 := bryantDelta0_spec.1
  have hη := bryantTauOfS_spec.1
  have hlim_exp : Tendsto (fun t : ℝ => Real.exp (2 * t)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by norm_num))
  have h0 : (0 : ℝ) ∈ Ioo (-bryantDelta) bryantDelta :=
    ⟨neg_lt_zero.mpr bryantDelta_spec.1, bryantDelta_spec.1⟩
  have hS_cont : ContinuousAt bryantSmap 0 :=
    bryantSmap_contDiffOn.continuousOn.continuousAt (isOpen_Ioo.mem_nhds h0)
  have hlim_S : Tendsto (fun t : ℝ => bryantSmap (Real.exp (2 * t))) atBot (𝓝 0) := by
    simpa [bryantSmap_zero, Function.comp_def] using hS_cont.tendsto.comp hlim_exp
  have hev1 : ∀ᶠ t in atBot, Real.exp (2 * t) < bryantDelta0 :=
    hlim_exp.eventually (Iio_mem_nhds hδ0)
  have hev2 : ∀ᶠ t in atBot, bryantSmap (Real.exp (2 * t)) < bryantEta :=
    hlim_S.eventually (Iio_mem_nhds hη)
  obtain ⟨t₀, ht₀⟩ := (hev1.and hev2).exists
  exact ⟨t₀, ht₀⟩

private noncomputable def bryantT0 : ℝ := Classical.choose bryantT0_exists

private lemma bryantT0_spec :
    Real.exp (2 * bryantT0) < bryantDelta0 ∧
      bryantSmap (Real.exp (2 * bryantT0)) < bryantEta :=
  Classical.choose_spec bryantT0_exists

private noncomputable def bryantW0 : ℝ :=
  Real.exp bryantT0 * bryantEw (Real.exp (2 * bryantT0))

private lemma bryantW0_pos : 0 < bryantW0 :=
  mul_pos (Real.exp_pos _) (bryantEw_pos _)

private noncomputable def bryantR0 : ℝ :=
  Real.exp bryantT0 * bryantEr (Real.exp (2 * bryantT0))

private noncomputable def bryantWT (t : ℝ) : ℝ :=
  bryantW0 * Real.exp (∫ s in bryantT0..t, (bryantTraj s).1)

private lemma bryantWT_pos (t : ℝ) : 0 < bryantWT t :=
  mul_pos bryantW0_pos (Real.exp_pos _)

private lemma bryantWT_contDiff : ContDiff ℝ ∞ bryantWT :=
  contDiff_const.mul ((contDiff_intervalIntegral_right
    (contDiff_fst.comp bryantTraj_contDiff)).exp)

private lemma bryantWT_hasDerivAt (t : ℝ) :
    HasDerivAt bryantWT ((bryantTraj t).1 * bryantWT t) t := by
  have hx_cont : Continuous (fun s => (bryantTraj s).1) :=
    continuous_fst.comp bryantTraj_contDiff.continuous
  have hint : HasDerivAt (fun x => ∫ s in bryantT0..x, (bryantTraj s).1) (bryantTraj t).1 t :=
    intervalIntegral.integral_hasDerivAt_right (hx_cont.intervalIntegrable _ _)
      (hx_cont.stronglyMeasurableAtFilter _ _) hx_cont.continuousAt
  have hexp := hint.exp.const_mul bryantW0
  refine hexp.congr_deriv ?_
  change bryantW0 * (Real.exp (∫ s in bryantT0..t, (bryantTraj s).1) * (bryantTraj t).1) = _
  dsimp only [bryantWT]
  ring

private lemma bryantWT_ge {t : ℝ} (ht : bryantT0 ≤ t) : bryantW0 ≤ bryantWT t := by
  have hint_nn : 0 ≤ ∫ s in bryantT0..t, (bryantTraj s).1 :=
    intervalIntegral.integral_nonneg ht fun s _ => (bryantTraj_spec.2.1 s).1.le
  dsimp only [bryantWT]
  calc bryantW0 = bryantW0 * Real.exp 0 := by simp
    _ ≤ bryantW0 * Real.exp (∫ s in bryantT0..t, (bryantTraj s).1) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hint_nn) bryantW0_pos.le

private lemma bryantWT_eq_near {t : ℝ} (ht : t < (1 / 2 : ℝ) * Real.log bryantDelta) :
    bryantWT t = Real.exp t * bryantEw (Real.exp (2 * t)) := by
  have hδ := bryantDelta_spec.1
  have ht0_mem : bryantT0 ∈ Iio ((1 / 2 : ℝ) * Real.log bryantDelta) := by
    have hlt : Real.exp (2 * bryantT0) < bryantDelta :=
      bryantT0_spec.1.trans_le bryantDelta0_spec.2.1
    have hlog : 2 * bryantT0 < Real.log bryantDelta := (Real.lt_log_iff_exp_lt hδ).mpr hlt
    rw [mem_Iio]
    linarith
  let g : ℝ → ℝ := fun s => Real.exp s * bryantEw (Real.exp (2 * s))
  let q : ℝ → ℝ := fun s => g s / bryantWT s
  have hg_der : ∀ s ∈ Iio ((1 / 2 : ℝ) * Real.log bryantDelta),
      HasDerivAt g ((bryantTraj s).1 * g s) s := by
    intro s hs
    have hexp2 : Real.exp (2 * s) < bryantDelta := by
      rw [mem_Iio] at hs
      have h2s : 2 * s < Real.log bryantDelta := by linarith
      exact (Real.lt_log_iff_exp_lt hδ).mp h2s
    have hτ : Real.exp (2 * s) ∈ Ioo (-bryantDelta) bryantDelta :=
      ⟨lt_trans (neg_lt_zero.mpr hδ) (Real.exp_pos _), hexp2⟩
    have h1 : HasDerivAt (fun u => Real.exp (2 * u)) (2 * Real.exp (2 * s)) s := by
      have := ((hasDerivAt_id' s).const_mul (2 : ℝ)).exp
      refine this.congr_deriv ?_; ring
    have hEw := (bryantEw_hasDerivAt hτ).comp s h1
    have hA : bryantA (Real.exp (2 * s)) = (1 - (bryantTraj s).1) / Real.exp (2 * s) := by
      have hτpos : Real.exp (2 * s) ∈ Ioc 0 bryantDelta := ⟨Real.exp_pos _, hexp2.le⟩
      have heq := (bryantAC_eq_traj (Real.exp (2 * s)) hτpos).1
      simpa [Real.log_exp] using heq
    have hmul := (Real.hasDerivAt_exp s).mul hEw
    refine hmul.congr_deriv ?_
    rw [hA]
    have hne : Real.exp (2 * s) ≠ 0 := (Real.exp_pos _).ne'
    dsimp only [Function.comp_def, g]
    field_simp [hne]
    ring
  have hq_der : ∀ s ∈ Iio ((1 / 2 : ℝ) * Real.log bryantDelta), HasDerivAt q 0 s := by
    intro s hs
    have hd := (hg_der s hs).div (bryantWT_hasDerivAt s) (bryantWT_pos s).ne'
    refine hd.congr_deriv ?_
    have hne : bryantWT s ≠ 0 := (bryantWT_pos s).ne'
    field_simp [hne]
    ring
  have hq0 : q bryantT0 = 1 := by
    dsimp only [q, g, bryantWT]
    simp [bryantW0, (bryantEw_pos _).ne']
  have hconst : ∀ s ∈ Iio ((1 / 2 : ℝ) * Real.log bryantDelta), q s = (fun _ => (1 : ℝ)) s :=
    eq_on_Iio_of_hasDerivAt_eq hq_der (fun s _ => hasDerivAt_const s (1 : ℝ)) ht0_mem hq0
  have hqt : q t = 1 := hconst t ht
  dsimp only [q] at hqt
  exact ((div_eq_one_iff_eq (bryantWT_pos t).ne').mp hqt).symm

private noncomputable def bryantRT (t : ℝ) : ℝ :=
  bryantR0 + ∫ s in bryantT0..t, bryantWT s

private lemma bryantRT_contDiff : ContDiff ℝ ∞ bryantRT :=
  contDiff_const.add (contDiff_intervalIntegral_right bryantWT_contDiff)

private lemma bryantRT_hasDerivAt (t : ℝ) : HasDerivAt bryantRT (bryantWT t) t := by
  have hwc := bryantWT_contDiff.continuous
  have hint := intervalIntegral.integral_hasDerivAt_right (hwc.intervalIntegrable bryantT0 t)
    (hwc.stronglyMeasurableAtFilter volume (𝓝 t)) hwc.continuousAt
  exact hint.const_add bryantR0

private lemma bryantRT_eq_near {t : ℝ} (ht : t < (1 / 2 : ℝ) * Real.log bryantDelta) :
    bryantRT t = Real.exp t * bryantEr (Real.exp (2 * t)) := by
  have hδ := bryantDelta_spec.1
  have ht0_mem : bryantT0 ∈ Iio ((1 / 2 : ℝ) * Real.log bryantDelta) := by
    have hlt : Real.exp (2 * bryantT0) < bryantDelta :=
      bryantT0_spec.1.trans_le bryantDelta0_spec.2.1
    have hlog : 2 * bryantT0 < Real.log bryantDelta := (Real.lt_log_iff_exp_lt hδ).mpr hlt
    rw [mem_Iio]
    linarith
  let g : ℝ → ℝ := fun s => Real.exp s * bryantEr (Real.exp (2 * s))
  have hg_eq_int : ∀ s ∈ Iio ((1 / 2 : ℝ) * Real.log bryantDelta),
      g s = ∫ u in (0 : ℝ)..Real.exp s, bryantEw (u ^ 2) := by
    intro s hs
    have hexp2 : Real.exp (2 * s) < bryantDelta := by
      rw [mem_Iio] at hs
      have h2s : 2 * s < Real.log bryantDelta := by linarith
      exact (Real.lt_log_iff_exp_lt hδ).mp h2s
    let φ : ℝ → ℝ := fun θ => θ * Real.exp s
    have hφ_der : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt φ (Real.exp s) θ := fun θ _ => by
      simpa [φ] using (hasDerivAt_id' θ).mul_const (Real.exp s)
    have hφ_img : φ '' uIcc (0 : ℝ) 1 ⊆ { u : ℝ | u ^ 2 ∈ Ioo (-bryantDelta) bryantDelta } := by
      rintro u ⟨θ, hθ, rfl⟩
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hθ
      have hθ2 : 0 ≤ θ ^ 2 ∧ θ ^ 2 ≤ 1 := ⟨sq_nonneg θ, by nlinarith [hθ.1, hθ.2]⟩
      have hu2 : (θ * Real.exp s) ^ 2 = θ ^ 2 * Real.exp (2 * s) := by
        rw [mul_pow, ← Real.exp_nat_mul]; ring
      change (θ * Real.exp s) ^ 2 ∈ Ioo (-bryantDelta) bryantDelta
      rw [hu2]
      exact ⟨lt_of_lt_of_le (neg_lt_zero.mpr hδ) (mul_nonneg hθ2.1 (Real.exp_pos _).le),
        (mul_le_of_le_one_left (Real.exp_pos _).le hθ2.2).trans_lt hexp2⟩
    have hf_cont : ContinuousOn (fun u => bryantEw (u ^ 2)) (φ '' uIcc (0 : ℝ) 1) :=
      bryantEw_contDiffOn.continuousOn.comp (continuous_pow 2).continuousOn hφ_img
    have hsub := intervalIntegral.integral_comp_mul_deriv' hφ_der continuousOn_const hf_cont
    dsimp only [φ] at hsub
    rw [zero_mul, one_mul] at hsub
    have hpow : ∀ θ : ℝ, (θ * Real.exp s) ^ 2 = θ ^ 2 * Real.exp (2 * s) := fun θ => by
      rw [mul_pow, ← Real.exp_nat_mul]; ring
    rw [← hsub, intervalIntegral.integral_mul_const]
    dsimp only [g, bryantEr, Function.comp_def]
    rw [mul_comm (Real.exp s)]
    congr 1
    exact intervalIntegral.integral_congr fun θ _ => by rw [hpow]
  have hg_der : ∀ s ∈ Iio ((1 / 2 : ℝ) * Real.log bryantDelta), HasDerivAt g (bryantWT s) s := by
    intro s hs
    have hexp2 : Real.exp (2 * s) < bryantDelta := by
      rw [mem_Iio] at hs
      have h2s : 2 * s < Real.log bryantDelta := by linarith
      exact (Real.lt_log_iff_exp_lt hδ).mp h2s
    have hU : Iio ((1 / 2 : ℝ) * Real.log bryantDelta) ∈ 𝓝 s := isOpen_Iio.mem_nhds hs
    have hInt_der : HasDerivAt (fun u => ∫ x in (0 : ℝ)..Real.exp u, bryantEw (x ^ 2))
        (bryantEw (Real.exp s ^ 2) * Real.exp s) s := by
      have hsub : uIcc 0 (Real.exp s) ⊆ { u : ℝ | u ^ 2 ∈ Ioo (-bryantDelta) bryantDelta } := by
        intro u hu
        rw [uIcc_of_le (Real.exp_pos _).le] at hu
        have hu2 : u ^ 2 ≤ Real.exp (2 * s) := by
          have : Real.exp s ^ 2 = Real.exp (2 * s) := by rw [← Real.exp_nat_mul]; ring
          rw [← this]
          nlinarith [hu.1, hu.2]
        exact ⟨lt_of_lt_of_le (neg_lt_zero.mpr hδ) (sq_nonneg u), hu2.trans_lt hexp2⟩
      have hcont : ContinuousOn (fun u => bryantEw (u ^ 2))
          { u : ℝ | u ^ 2 ∈ Ioo (-bryantDelta) bryantDelta } :=
        bryantEw_contDiffOn.continuousOn.comp (continuous_pow 2).continuousOn (fun _ hu => hu)
      have hOpen : IsOpen { u : ℝ | u ^ 2 ∈ Ioo (-bryantDelta) bryantDelta } :=
        isOpen_Ioo.preimage (continuous_pow 2)
      have hpow : Real.exp s ^ 2 = Real.exp (2 * s) := by
        rw [← Real.exp_nat_mul]; simp [mul_comm]
      have hes_mem : Real.exp s ∈ { u : ℝ | u ^ 2 ∈ Ioo (-bryantDelta) bryantDelta } := by
        change Real.exp s ^ 2 ∈ Ioo (-bryantDelta) bryantDelta
        rw [hpow]
        exact ⟨lt_trans (neg_lt_zero.mpr hδ) (Real.exp_pos _), hexp2⟩
      have hprim := intervalIntegral.integral_hasDerivAt_right (hcont.mono hsub).intervalIntegrable
        (hcont.stronglyMeasurableAtFilter hOpen (Real.exp s) hes_mem)
        (hcont.continuousAt (hOpen.mem_nhds hes_mem))
      exact hprim.comp s (Real.hasDerivAt_exp s)
    have hder' : HasDerivAt g (bryantEw (Real.exp s ^ 2) * Real.exp s) s :=
      hInt_der.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hU hg_eq_int)
    refine hder'.congr_deriv ?_
    have hpow : Real.exp s ^ 2 = Real.exp (2 * s) := by rw [← Real.exp_nat_mul]; simp [mul_comm]
    rw [hpow, bryantWT_eq_near hs]
    ring
  have heq0 : bryantRT bryantT0 = g bryantT0 := by
    dsimp only [bryantRT, bryantR0, g]
    rw [intervalIntegral.integral_same, add_zero]
  exact eq_on_Iio_of_hasDerivAt_eq (fun s _ => bryantRT_hasDerivAt s) hg_der ht0_mem heq0 t ht

private lemma bryantRT_strictMono : StrictMono bryantRT :=
  strictMono_of_deriv_pos fun t => (bryantRT_hasDerivAt t).deriv ▸ bryantWT_pos t

private lemma bryantRT_pos (t : ℝ) : 0 < bryantRT t := by
  have hδ := bryantDelta_spec.1
  have h0 : (0 : ℝ) ∈ Ioo (-bryantDelta) bryantDelta := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hEr_cont : ContinuousAt bryantEr 0 :=
    bryantEr_contDiffOn.continuousOn.continuousAt (isOpen_Ioo.mem_nhds h0)
  have hlim_exp : Tendsto (fun s : ℝ => Real.exp s) atBot (𝓝 0) := Real.tendsto_exp_atBot
  have hlim_exp2 : Tendsto (fun s : ℝ => Real.exp (2 * s)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by norm_num))
  have hlim_Er : Tendsto (fun s : ℝ => bryantEr (Real.exp (2 * s))) atBot (𝓝 1) := by
    simpa [bryantEr_zero, Function.comp_def] using hEr_cont.tendsto.comp hlim_exp2
  have hlim_R : Tendsto bryantRT atBot (𝓝 0) := by
    have hprod : Tendsto (fun s => Real.exp s * bryantEr (Real.exp (2 * s))) atBot (𝓝 (0 * 1)) :=
      hlim_exp.mul hlim_Er
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_lt_atBot ((1 / 2 : ℝ) * Real.log bryantDelta)] with s hs
    exact (bryantRT_eq_near hs).symm
  have hlt : bryantRT (t - 1) < bryantRT t := bryantRT_strictMono (by linarith)
  have hle0 : 0 ≤ bryantRT (t - 1) := le_of_tendsto hlim_R
    (by filter_upwards [eventually_lt_atBot (t - 1)] with s hs; exact (bryantRT_strictMono hs).le)
  linarith

private lemma bryantRT_tendsto_atBot : Tendsto bryantRT atBot (𝓝 0) := by
  have hδ := bryantDelta_spec.1
  have h0 : (0 : ℝ) ∈ Ioo (-bryantDelta) bryantDelta := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hEr_cont : ContinuousAt bryantEr 0 :=
    bryantEr_contDiffOn.continuousOn.continuousAt (isOpen_Ioo.mem_nhds h0)
  have hlim_Er : Tendsto (fun s : ℝ => bryantEr (Real.exp (2 * s))) atBot (𝓝 1) := by
    simpa [bryantEr_zero, Function.comp_def] using hEr_cont.tendsto.comp
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by norm_num)))
  have hlim : Tendsto (fun s => Real.exp s * bryantEr (Real.exp (2 * s))) atBot (𝓝 (0 * 1)) :=
    Real.tendsto_exp_atBot.mul hlim_Er
  rw [zero_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_lt_atBot ((1 / 2 : ℝ) * Real.log bryantDelta)] with s hs
  exact (bryantRT_eq_near hs).symm

private lemma bryantRT_tendsto_atTop : Tendsto bryantRT atTop atTop := by
  have hlin : Tendsto (fun t : ℝ => bryantR0 + bryantW0 * (t - bryantT0)) atTop atTop :=
    tendsto_const_nhds.add_atTop (Tendsto.const_mul_atTop bryantW0_pos
      (tendsto_atTop_add_const_right _ (-bryantT0) tendsto_id))
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop bryantT0] with t ht
  have hint : bryantW0 * (t - bryantT0) ≤ ∫ s in bryantT0..t, bryantWT s := by
    have h1 : bryantW0 * (t - bryantT0) = ∫ _ in bryantT0..t, bryantW0 := by
      simp [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [h1]
    exact intervalIntegral.integral_mono_on ht (intervalIntegrable_const)
      (bryantWT_contDiff.continuous.intervalIntegrable _ _) (fun s hs => bryantWT_ge hs.1)
  dsimp only [bryantRT]
  linarith

private lemma bryantRT_range : bryantRT '' univ = Ioi 0 := by
  apply Subset.antisymm
  · rintro r ⟨t, _, rfl⟩
    exact bryantRT_pos t
  · intro r hr
    obtain ⟨t₁, ht₁⟩ := eventually_atBot.mp
      (bryantRT_tendsto_atBot.eventually (Iio_mem_nhds hr))
    obtain ⟨t₂, ht₂⟩ := eventually_atTop.mp (tendsto_atTop.mp bryantRT_tendsto_atTop (r + 1))
    let a := min t₁ t₂
    let b := max t₁ t₂
    have ha : bryantRT a < r :=
      (bryantRT_strictMono.monotone (min_le_left _ _)).trans_lt (ht₁ t₁ le_rfl)
    have hb : r < bryantRT b :=
      lt_of_lt_of_le (by linarith)
        ((ht₂ t₂ le_rfl).trans (bryantRT_strictMono.monotone (le_max_right _ _)))
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc (min_le_max : a ≤ b)
      bryantRT_contDiff.continuous.continuousOn ⟨ha.le, hb.le⟩
    exact ⟨t, mem_univ t, ht⟩

private lemma bryantTOfR_exists :
    ∃ g : ℝ → ℝ,
      ContDiffOn ℝ ∞ g (Ioi 0) ∧
      (∀ t : ℝ, g (bryantRT t) = t) ∧
      (∀ r : ℝ, 0 < r → bryantRT (g r) = r) ∧
      (∀ r : ℝ, 0 < r → HasDerivAt g (bryantWT (g r))⁻¹ r) := by
  obtain ⟨g, _, hg_cd, hgf, hg_mem, hg_der⟩ :=
    contDiffOn_strictMono_inv isOpen_univ convex_univ bryantRT_contDiff.contDiffOn
      (fun t _ => (bryantRT_hasDerivAt t).deriv ▸ bryantWT_pos t)
  rw [bryantRT_range] at hg_cd hg_mem hg_der
  refine ⟨g, hg_cd, fun t => hgf t (mem_univ t), fun r hr => (hg_mem r hr).2, fun r hr => ?_⟩
  have h := hg_der r hr
  rwa [(bryantRT_hasDerivAt (g r)).deriv] at h

private noncomputable def bryantTOfR : ℝ → ℝ := Classical.choose bryantTOfR_exists

private lemma bryantTOfR_spec :
    ContDiffOn ℝ ∞ bryantTOfR (Ioi 0) ∧
      (∀ t : ℝ, bryantTOfR (bryantRT t) = t) ∧
      (∀ r : ℝ, 0 < r → bryantRT (bryantTOfR r) = r) ∧
      (∀ r : ℝ, 0 < r → HasDerivAt bryantTOfR (bryantWT (bryantTOfR r))⁻¹ r) :=
  Classical.choose_spec bryantTOfR_exists

private lemma bryant_overlap {r : ℝ} (hr0 : 0 < r) (hrη : r ^ 2 < bryantEta) :
    bryantTOfR r = (1 / 2 : ℝ) * Real.log (bryantTauOfS (r ^ 2)) ∧
    bryantWT (bryantTOfR r) / r =
      bryantEw (bryantTauOfS (r ^ 2)) / bryantEr (bryantTauOfS (r ^ 2)) := by
  have hs_mem : r ^ 2 ∈ Ioo 0 bryantEta := ⟨sq_pos_of_pos hr0, hrη⟩
  have hτ_pos : 0 < bryantTauOfS (r ^ 2) := bryantTauOfS_pos hs_mem
  have hτ_mem := bryantTauOfS_mem ⟨by linarith [bryantTauOfS_spec.1, hs_mem.1], hrη⟩
  let τ := bryantTauOfS (r ^ 2)
  let t := (1 / 2 : ℝ) * Real.log τ
  have he2 : Real.exp (2 * t) = τ := by
    dsimp only [t]
    rw [show 2 * ((1 / 2 : ℝ) * Real.log τ) = Real.log τ by ring, Real.exp_log hτ_pos]
  have ht_lt : t < (1 / 2 : ℝ) * Real.log bryantDelta := by
    have hlog : Real.log τ < Real.log bryantDelta :=
      Real.log_lt_log hτ_pos hτ_mem.2.1.2
    dsimp only [t]
    linarith
  have hR_eq : bryantRT t = Real.exp t * bryantEr τ := by
    simpa [he2] using bryantRT_eq_near ht_lt
  have hR_sq : bryantRT t ^ 2 = r ^ 2 := by
    have hpow : Real.exp t ^ 2 = Real.exp (2 * t) := by rw [← Real.exp_nat_mul]; norm_num
    rw [hR_eq, mul_pow, hpow, he2]
    exact hτ_mem.2.2
  have hR_val : bryantRT t = r := by
    have hp := bryantRT_pos t
    nlinarith [sq_nonneg (bryantRT t - r)]
  have ht_eq : bryantTOfR r = t := by
    rw [← hR_val, bryantTOfR_spec.2.1 t]
  refine ⟨ht_eq, ?_⟩
  rw [ht_eq]
  have hW_eq : bryantWT t = Real.exp t * bryantEw τ := by
    simpa [he2] using bryantWT_eq_near ht_lt
  rw [hW_eq]
  conv_lhs => rw [← hR_val, hR_eq]
  have hene : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  field_simp [hene]
  rfl

private noncomputable def bryantQ (r : ℝ) : ℝ :=
  if r ^ 2 < bryantEta then
    bryantEw (bryantTauOfS (r ^ 2)) / bryantEr (bryantTauOfS (r ^ 2))
  else
    bryantWT (bryantTOfR |r|) / |r|

private lemma bryantQ_even (r : ℝ) : bryantQ (-r) = bryantQ r := by
  simp only [bryantQ, neg_sq, abs_neg]

private lemma bryantQ_zero : bryantQ 0 = 1 := by
  simp [bryantQ, bryantTauOfS_spec.1, bryantTauOfS_zero, bryantEw_zero, bryantEr_zero]

private lemma bryantQ_contDiff : ContDiff ℝ ∞ bryantQ := by
  rw [contDiff_iff_contDiffAt]
  let f1 : ℝ → ℝ := fun r =>
    bryantEw (bryantTauOfS (r ^ 2)) / bryantEr (bryantTauOfS (r ^ 2))
  have hf1 : ContDiffOn ℝ ∞ f1 { r : ℝ | r ^ 2 < bryantEta } := by
    have hmap1 : MapsTo (fun r : ℝ => r ^ 2) { r : ℝ | r ^ 2 < bryantEta }
        (Ioo (-bryantEta) bryantEta) := fun r hr =>
      ⟨lt_of_lt_of_le (neg_lt_zero.mpr bryantTauOfS_spec.1) (sq_nonneg r), hr⟩
    have hτ_cd : ContDiffOn ℝ ∞ (fun r : ℝ => bryantTauOfS (r ^ 2))
        { r : ℝ | r ^ 2 < bryantEta } :=
      bryantTauOfS_contDiffOn.comp (contDiff_id.pow 2).contDiffOn hmap1
    have hmap2 : MapsTo (fun r : ℝ => bryantTauOfS (r ^ 2)) { r : ℝ | r ^ 2 < bryantEta }
        (Ioo (-bryantDelta) bryantDelta) := fun r hr => (bryantTauOfS_mem (hmap1 hr)).2.1
    exact (bryantEw_contDiffOn.comp hτ_cd hmap2).div
      (bryantEr_contDiffOn.comp hτ_cd hmap2) fun r hr => (bryantEr_pos (hmap2 hr)).ne'
  have hU1_open : IsOpen { r : ℝ | r ^ 2 < bryantEta } := isOpen_Iio.preimage (continuous_pow 2)
  have hf_pos : ContDiffOn ℝ ∞ (fun r : ℝ => bryantWT (bryantTOfR r) / r) (Ioi 0) :=
    (bryantWT_contDiff.comp_contDiffOn bryantTOfR_spec.1).div contDiffOn_id
      (fun r hr => hr.ne')
  have hQ_pos : ∀ r ∈ Ioi (0 : ℝ), bryantQ r = bryantWT (bryantTOfR r) / r := by
    intro r hr
    dsimp only [bryantQ]
    split_ifs with hlt
    · exact (bryant_overlap hr hlt).2.symm
    · rw [abs_of_pos hr]
  have hQ_at_pos : ∀ r : ℝ, 0 < r → ContDiffAt ℝ ∞ bryantQ r := fun r hr =>
    (hf_pos.contDiffAt (isOpen_Ioi.mem_nhds hr)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hr) hQ_pos)
  intro r
  by_cases hlt : r ^ 2 < bryantEta
  · refine (hf1.contDiffAt (hU1_open.mem_nhds hlt)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hU1_open.mem_nhds hlt) fun s hs => ?_)
    dsimp only [bryantQ]
    split_ifs with h
    · rfl
    · exact (h hs).elim
  · rcases lt_trichotomy r 0 with hrn | rfl | hrp
    · have hneg : ContDiffAt ℝ ∞ bryantQ (-r) := hQ_at_pos (-r) (neg_pos.mpr hrn)
      have hev : bryantQ =ᶠ[𝓝 r] fun s => bryantQ (-s) :=
        Eventually.of_forall fun s => (bryantQ_even s).symm
      exact (hneg.comp r (contDiff_neg (𝕜 := ℝ)).contDiffAt).congr_of_eventuallyEq hev
    · exfalso; apply hlt; simpa using bryantTauOfS_spec.1
    · exact hQ_at_pos r hrp

private noncomputable def bryantW (r : ℝ) : ℝ := r * bryantQ r

private lemma bryantW_contDiff : ContDiff ℝ ∞ bryantW :=
  contDiff_id.mul bryantQ_contDiff

private lemma bryantW_odd (r : ℝ) : bryantW (-r) = -bryantW r := by
  dsimp only [bryantW]
  rw [bryantQ_even, neg_mul]

private lemma bryantW_zero : bryantW 0 = 0 := by
  simp [bryantW]

private lemma bryantW_deriv_zero : deriv bryantW 0 = 1 := by
  have h := (hasDerivAt_id' (0 : ℝ)).mul
    ((bryantQ_contDiff.differentiable (by simp)).differentiableAt.hasDerivAt)
  have hW : bryantW = (fun x : ℝ => x) * bryantQ := rfl
  rw [hW, h.deriv]
  simp [bryantQ_zero]

private lemma bryantW_eq_wt {r : ℝ} (hr : 0 < r) : bryantW r = bryantWT (bryantTOfR r) := by
  dsimp only [bryantW, bryantQ]
  split_ifs with hlt
  · rw [← (bryant_overlap hr hlt).2, mul_div_cancel₀ _ hr.ne']
  · rw [abs_of_pos hr, mul_div_cancel₀ _ hr.ne']

private lemma bryantW_pos {r : ℝ} (hr : 0 < r) : 0 < bryantW r := by
  rw [bryantW_eq_wt hr]
  exact bryantWT_pos _

private lemma bryantW_hasDerivAt_pos {r : ℝ} (hr : 0 < r) :
    HasDerivAt bryantW (bryantTraj (bryantTOfR r)).1 r := by
  have hcomp : HasDerivAt (fun ρ => bryantWT (bryantTOfR ρ))
      ((bryantTraj (bryantTOfR r)).1 * bryantWT (bryantTOfR r) * (bryantWT (bryantTOfR r))⁻¹) r :=
    (bryantWT_hasDerivAt (bryantTOfR r)).comp r (bryantTOfR_spec.2.2.2 r hr)
  have heq : (bryantTraj (bryantTOfR r)).1 * bryantWT (bryantTOfR r) *
      (bryantWT (bryantTOfR r))⁻¹ = (bryantTraj (bryantTOfR r)).1 := by
    field_simp [(bryantWT_pos _).ne']
  rw [heq] at hcomp
  exact hcomp.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hr) fun _ hρ => bryantW_eq_wt hρ)

private lemma bryantW_deriv_pos {r : ℝ} (hr : 0 < r) :
    0 < deriv bryantW r ∧ deriv bryantW r < 1 := by
  rw [(bryantW_hasDerivAt_pos hr).deriv]
  have hR := bryantTraj_spec.2.1 (bryantTOfR r)
  exact ⟨hR.1, hR.2.1⟩

private lemma bryantW_hasDerivAt2_pos {r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv bryantW)
      (((bryantTraj (bryantTOfR r)).1 *
        ((bryantTraj (bryantTOfR r)).1 - (bryantTraj (bryantTOfR r)).2) + 1) / bryantW r) r := by
  have heq : deriv bryantW =ᶠ[𝓝 r] fun ρ => (bryantTraj (bryantTOfR ρ)).1 :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hr) fun ρ hρ =>
      (bryantW_hasDerivAt_pos hρ).deriv
  have hder : HasDerivAt (fun ρ => (bryantTraj (bryantTOfR ρ)).1)
      (((bryantTraj (bryantTOfR r)).1 *
        ((bryantTraj (bryantTOfR r)).1 - (bryantTraj (bryantTOfR r)).2) + 1) *
        (bryantWT (bryantTOfR r))⁻¹) r :=
    (BryantODE.hasDerivAt_fst_at (bryantTraj_spec.1 (bryantTOfR r))).comp r
      (bryantTOfR_spec.2.2.2 r hr)
  refine (hder.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [bryantW_eq_wt hr, div_eq_mul_inv]

private lemma bryantK01_pos {r : ℝ} (hr : 0 < r) :
    0 < -deriv (deriv bryantW) r / bryantW r := by
  rw [(bryantW_hasDerivAt2_pos hr).deriv]
  have hR := bryantTraj_spec.2.1 (bryantTOfR r)
  have hneg : (bryantTraj (bryantTOfR r)).1 *
      ((bryantTraj (bryantTOfR r)).1 - (bryantTraj (bryantTOfR r)).2) + 1 < 0 := hR.2.2.2
  have hw := bryantW_pos hr
  have hnum : 0 < -(((bryantTraj (bryantTOfR r)).1 *
      ((bryantTraj (bryantTOfR r)).1 - (bryantTraj (bryantTOfR r)).2) + 1) / bryantW r) :=
    neg_pos.mpr (div_neg_of_neg_of_pos hneg hw)
  exact div_pos hnum hw

private lemma bryantK12_pos {r : ℝ} (hr : 0 < r) :
    0 < (1 - deriv bryantW r ^ 2) / bryantW r ^ 2 := by
  have hd := bryantW_deriv_pos hr
  have hnum : 0 < 1 - deriv bryantW r ^ 2 := by nlinarith [hd.1, hd.2]
  exact div_pos hnum (sq_pos_of_pos (bryantW_pos hr))

private lemma bryantK12_tendsto_zero :
    Tendsto (fun r => (1 - deriv bryantW r ^ 2) / bryantW r ^ 2) (𝓝[>] 0) (𝓝 (2 * bryantC0)) := by
  let g1 : ℝ → ℝ := fun r =>
    bryantA (bryantTauOfS (r ^ 2)) / bryantEr (bryantTauOfS (r ^ 2)) ^ 2
  let g2 : ℝ → ℝ := fun r => 1 + deriv bryantW r
  let g3 : ℝ → ℝ := fun r => 1 / bryantQ r ^ 2
  have h0 : (0 : ℝ) ∈ { r : ℝ | r ^ 2 < bryantEta } := by simpa using bryantTauOfS_spec.1
  have hU_open : IsOpen { r : ℝ | r ^ 2 < bryantEta } := isOpen_Iio.preimage (continuous_pow 2)
  have hg1_cont : ContinuousAt g1 0 := by
    have hm1 : MapsTo (fun r : ℝ => r ^ 2) { r : ℝ | r ^ 2 < bryantEta }
        (Ioo (-bryantEta) bryantEta) := fun r hr =>
      ⟨lt_of_lt_of_le (neg_lt_zero.mpr bryantTauOfS_spec.1) (sq_nonneg r), hr⟩
    have hm2 : MapsTo (fun r : ℝ => bryantTauOfS (r ^ 2)) { r : ℝ | r ^ 2 < bryantEta }
        (Ioo (-bryantDelta) bryantDelta) := fun r hr => (bryantTauOfS_mem (hm1 hr)).2.1
    have hcτ : ContinuousOn (fun r : ℝ => bryantTauOfS (r ^ 2)) { r : ℝ | r ^ 2 < bryantEta } :=
      bryantTauOfS_contDiffOn.continuousOn.comp (continuous_pow 2).continuousOn hm1
    have hcA := bryantAC_continuousOn.1.comp hcτ fun r hr => Ioo_subset_Icc_self (hm2 hr)
    have hcEr := bryantEr_contDiffOn.continuousOn.comp hcτ hm2
    exact (hcA.div (hcEr.pow 2) fun r hr => pow_ne_zero 2 (bryantEr_pos (hm2 hr)).ne').continuousAt
      (hU_open.mem_nhds h0)
  have hg1_lim : Tendsto g1 (𝓝[>] 0) (𝓝 bryantC0) := by
    have h0val : g1 0 = bryantC0 := by
      have hA0 : bryantA 0 = bryantC0 := by
        simpa [bryantPhi1] using (bryantAC_fixedPoint 0
          ⟨(neg_lt_zero.mpr bryantDelta_spec.1).le, bryantDelta_spec.1.le⟩).1
      simp [g1, bryantTauOfS_zero, bryantEr_zero, hA0]
    simpa [h0val] using hg1_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hg2_lim : Tendsto g2 (𝓝[>] 0) (𝓝 2) := by
    have hcont : Continuous (deriv bryantW) :=
      (bryantW_contDiff.of_le (by simp : (1 : ℕ∞) ≤ ∞)).continuous_deriv (by simp)
    simpa [g2, bryantW_deriv_zero, one_add_one_eq_two] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add (hcont.continuousAt (x := 0)).tendsto).mono_left
        nhdsWithin_le_nhds
  have hg3_lim : Tendsto g3 (𝓝[>] 0) (𝓝 1) := by
    have hcont : ContinuousAt g3 0 :=
      continuousAt_const.div (bryantQ_contDiff.continuous.continuousAt.pow 2)
        (by simp [bryantQ_zero])
    simpa [g3, bryantQ_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hprod : Tendsto (fun r => g1 r * g2 r * g3 r) (𝓝[>] 0) (𝓝 (bryantC0 * 2 * 1)) :=
    (hg1_lim.mul hg2_lim).mul hg3_lim
  rw [show bryantC0 * 2 * 1 = 2 * bryantC0 by ring] at hprod
  refine hprod.congr' ?_
  have hU_nhds : { r : ℝ | r ^ 2 < bryantEta } ∈ 𝓝[>] (0 : ℝ) :=
    nhdsWithin_le_nhds (hU_open.mem_nhds h0)
  filter_upwards [self_mem_nhdsWithin, hU_nhds] with r hr hrη
  have hrp : 0 < r := hr
  have hW_eq : bryantW r = r * bryantQ r := rfl
  have hQ_ne : bryantQ r ≠ 0 := by
    have := bryantW_pos hrp
    rw [hW_eq] at this
    exact (mul_pos_iff_of_pos_left hrp |>.mp this).ne'
  have hov := bryant_overlap hrp hrη
  let τ := bryantTauOfS (r ^ 2)
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hrp
  have hτ_pos : 0 < τ := bryantTauOfS_pos ⟨hr2_pos, hrη⟩
  have hτ_mem := bryantTauOfS_mem ⟨by linarith [bryantTauOfS_spec.1, hr2_pos], hrη⟩
  have hAτ : bryantA τ = (1 - (bryantTraj (bryantTOfR r)).1) / τ := by
    have h := (bryantAC_eq_traj τ ⟨hτ_pos, hτ_mem.2.1.2.le⟩).1
    rwa [← hov.1] at h
  have hder_eq : 1 - deriv bryantW r = τ * bryantA τ := by
    rw [(bryantW_hasDerivAt_pos hrp).deriv, hAτ, mul_div_cancel₀ _ hτ_pos.ne']
  have hr2_eq : r ^ 2 = τ * bryantEr τ ^ 2 := hτ_mem.2.2.symm
  have hg1_eq : g1 r = (1 - deriv bryantW r) / r ^ 2 := by
    dsimp only [g1]
    rw [hder_eq]
    conv_rhs => rw [hr2_eq]
    dsimp only [τ] at hτ_pos ⊢
    field_simp [hτ_pos.ne', (bryantEr_pos hτ_mem.2.1).ne']
  dsimp only [g2, g3]
  rw [hg1_eq, hW_eq]
  field_simp [hrp.ne', hQ_ne]
  ring

private lemma bryantK01_tendsto_zero :
    Tendsto (fun r => -deriv (deriv bryantW) r / bryantW r) (𝓝[>] 0) (𝓝 (2 * bryantC0)) := by
  let g : ℝ → ℝ := fun r =>
    let τ := bryantTauOfS (r ^ 2)
    (τ * bryantC τ + 2 * bryantA τ - τ * bryantA τ ^ 2 -
      bryantA τ * (τ ^ 2 * bryantC τ + 2 * τ * bryantA τ)) / bryantEw τ ^ 2
  have h0 : (0 : ℝ) ∈ { r : ℝ | r ^ 2 < bryantEta } := by simpa using bryantTauOfS_spec.1
  have hU_open : IsOpen { r : ℝ | r ^ 2 < bryantEta } := isOpen_Iio.preimage (continuous_pow 2)
  have hg_cont : ContinuousAt g 0 := by
    have hm1 : MapsTo (fun r : ℝ => r ^ 2) { r : ℝ | r ^ 2 < bryantEta }
        (Ioo (-bryantEta) bryantEta) := fun r hr =>
      ⟨lt_of_lt_of_le (neg_lt_zero.mpr bryantTauOfS_spec.1) (sq_nonneg r), hr⟩
    have hm2 : MapsTo (fun r : ℝ => bryantTauOfS (r ^ 2)) { r : ℝ | r ^ 2 < bryantEta }
        (Ioo (-bryantDelta) bryantDelta) := fun r hr => (bryantTauOfS_mem (hm1 hr)).2.1
    have hcτ : ContinuousOn (fun r : ℝ => bryantTauOfS (r ^ 2)) { r : ℝ | r ^ 2 < bryantEta } :=
      bryantTauOfS_contDiffOn.continuousOn.comp (continuous_pow 2).continuousOn hm1
    have hcA := bryantAC_continuousOn.1.comp hcτ fun r hr => Ioo_subset_Icc_self (hm2 hr)
    have hcC := bryantAC_continuousOn.2.1.comp hcτ fun r hr => Ioo_subset_Icc_self (hm2 hr)
    have hcEw := bryantEw_contDiffOn.continuousOn.comp hcτ hm2
    have hnum : ContinuousOn (fun r : ℝ =>
        bryantTauOfS (r ^ 2) * bryantC (bryantTauOfS (r ^ 2)) +
          2 * bryantA (bryantTauOfS (r ^ 2)) -
          bryantTauOfS (r ^ 2) * bryantA (bryantTauOfS (r ^ 2)) ^ 2 -
          bryantA (bryantTauOfS (r ^ 2)) * (bryantTauOfS (r ^ 2) ^ 2 *
            bryantC (bryantTauOfS (r ^ 2)) +
            2 * bryantTauOfS (r ^ 2) * bryantA (bryantTauOfS (r ^ 2))))
        { r : ℝ | r ^ 2 < bryantEta } :=
      (((hcτ.mul hcC).add (continuousOn_const.mul hcA)).sub (hcτ.mul (hcA.pow 2))).sub
        (hcA.mul (((hcτ.pow 2).mul hcC).add ((continuousOn_const.mul hcτ).mul hcA)))
    exact (hnum.div (hcEw.pow 2) fun r hr => pow_ne_zero 2 (bryantEw_pos _).ne').continuousAt
      (hU_open.mem_nhds h0)
  have hg_lim : Tendsto g (𝓝[>] 0) (𝓝 (2 * bryantC0)) := by
    have hA0 : bryantA 0 = bryantC0 := by
      simpa [bryantPhi1] using (bryantAC_fixedPoint 0
        ⟨(neg_lt_zero.mpr bryantDelta_spec.1).le, bryantDelta_spec.1.le⟩).1
    have h0val : g 0 = 2 * bryantC0 := by
      dsimp only [g]
      simp [bryantTauOfS_zero, bryantEw_zero, hA0]
    simpa [h0val] using hg_cont.tendsto.mono_left nhdsWithin_le_nhds
  refine hg_lim.congr' ?_
  have hU_nhds : { r : ℝ | r ^ 2 < bryantEta } ∈ 𝓝[>] (0 : ℝ) :=
    nhdsWithin_le_nhds (hU_open.mem_nhds h0)
  filter_upwards [self_mem_nhdsWithin, hU_nhds] with r hr hrη
  have hrp : 0 < r := hr
  have hov := bryant_overlap hrp hrη
  let τ := bryantTauOfS (r ^ 2)
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hrp
  have hτ_pos : 0 < τ := bryantTauOfS_pos ⟨hr2_pos, hrη⟩
  have hτ_mem := bryantTauOfS_mem ⟨by linarith [bryantTauOfS_spec.1, hr2_pos], hrη⟩
  have hAC := bryantAC_eq_traj τ ⟨hτ_pos, hτ_mem.2.1.2.le⟩
  rw [← hov.1] at hAC
  let x := (bryantTraj (bryantTOfR r)).1
  let y := (bryantTraj (bryantTOfR r)).2
  have hx_eq : 1 - x = τ * bryantA τ := by
    change 1 - (bryantTraj (bryantTOfR r)).1 = _
    rw [hAC.1, mul_div_cancel₀ _ hτ_pos.ne']
  have hwlin_eq : y + 2 * x - 4 = τ ^ 2 * bryantC τ := by
    change (bryantTraj (bryantTOfR r)).2 + 2 * (bryantTraj (bryantTOfR r)).1 - 4 = _
    rw [hAC.2, mul_div_cancel₀ _ (pow_ne_zero 2 hτ_pos.ne')]
  have hpoly : -(x * (x - y) + 1) =
      (y + 2 * x - 4) + 2 * (1 - x) - (1 - x) ^ 2 -
        (1 - x) * ((y + 2 * x - 4) + 2 * (1 - x)) := by ring
  have hw_sq : bryantW r ^ 2 = τ * bryantEw τ ^ 2 := by
    have hW_eq : bryantW r = r * bryantQ r := rfl
    have hQ_eq : bryantQ r = bryantEw τ / bryantEr τ := by
      dsimp only [bryantQ]
      split_ifs
      rfl
    rw [hW_eq, hQ_eq, mul_pow, div_pow, show r ^ 2 = τ * bryantEr τ ^ 2 from hτ_mem.2.2.symm]
    have hEr_ne : bryantEr τ ≠ 0 := (bryantEr_pos hτ_mem.2.1).ne'
    field_simp [hEr_ne]
  rw [(bryantW_hasDerivAt2_pos hrp).deriv]
  change g r = -((x * (x - y) + 1) / bryantW r) / bryantW r
  dsimp only [g]
  have hτ_eq : τ = bryantTauOfS (r ^ 2) := rfl
  rw [neg_div, div_div, ← sq, ← neg_div, hpoly, hx_eq, hwlin_eq, hw_sq, ← hτ_eq]
  field_simp [hτ_pos.ne', (bryantEw_pos τ).ne']

private noncomputable def bryantFhalfOfS (s : ℝ) : ℝ :=
  (4 * bryantA (bryantTauOfS s) + bryantTauOfS s * bryantC (bryantTauOfS s)) /
    (2 * bryantEw (bryantTauOfS s) * bryantEr (bryantTauOfS s))

private lemma bryantFhalfOfS_contDiffOn :
    ContDiffOn ℝ ∞ bryantFhalfOfS (Ioo (-bryantEta) bryantEta) := by
  have hm : MapsTo bryantTauOfS (Ioo (-bryantEta) bryantEta) (Ioo (-bryantDelta) bryantDelta) :=
    fun s hs => (bryantTauOfS_mem hs).2.1
  have hA := bryantAC_contDiffOn.1.comp bryantTauOfS_contDiffOn hm
  have hC := bryantAC_contDiffOn.2.comp bryantTauOfS_contDiffOn hm
  have hEw := bryantEw_contDiffOn.comp bryantTauOfS_contDiffOn hm
  have hEr := bryantEr_contDiffOn.comp bryantTauOfS_contDiffOn hm
  have hnum : ContDiffOn ℝ ∞
      (fun s => 4 * bryantA (bryantTauOfS s) + bryantTauOfS s * bryantC (bryantTauOfS s))
      (Ioo (-bryantEta) bryantEta) :=
    (contDiffOn_const.mul hA).add (bryantTauOfS_contDiffOn.mul hC)
  have hden : ContDiffOn ℝ ∞ (fun s => 2 * bryantEw (bryantTauOfS s) * bryantEr (bryantTauOfS s))
      (Ioo (-bryantEta) bryantEta) :=
    (contDiffOn_const.mul hEw).mul hEr
  refine hnum.div hden fun s hs => ?_
  exact mul_ne_zero (mul_ne_zero (by norm_num) (bryantEw_pos _).ne')
    (bryantEr_pos (hm hs)).ne'

private lemma bryantFhalfOfS_zero : bryantFhalfOfS 0 = 2 * bryantC0 := by
  have hA0 : bryantA 0 = bryantC0 := by
    simpa [bryantPhi1] using (bryantAC_fixedPoint 0
      ⟨(neg_lt_zero.mpr bryantDelta_spec.1).le, bryantDelta_spec.1.le⟩).1
  dsimp only [bryantFhalfOfS]
  rw [bryantTauOfS_zero, hA0, bryantEw_zero, bryantEr_zero]
  ring

private noncomputable def bryantFRad (r : ℝ) : ℝ :=
  if r ^ 2 < bryantEta then
    ∫ u in (0 : ℝ)..(r ^ 2), bryantFhalfOfS u
  else
    (∫ u in (0 : ℝ)..((Real.sqrt bryantEta / 2) ^ 2), bryantFhalfOfS u) +
      ∫ ρ in (Real.sqrt bryantEta / 2)..|r|,
        ((bryantTraj (bryantTOfR ρ)).2 - 2 * (bryantTraj (bryantTOfR ρ)).1) / bryantW ρ

private lemma bryantFRad_even (r : ℝ) : bryantFRad (-r) = bryantFRad r := by
  dsimp only [bryantFRad]
  simp only [neg_sq, abs_neg]

private lemma bryantFRad_zero : bryantFRad 0 = 0 := by
  dsimp only [bryantFRad]
  split_ifs with h
  · simp
  · exfalso; apply h; simpa using bryantTauOfS_spec.1

private lemma bryantFRad_near_hasDerivAt {r : ℝ} (hrη : r ^ 2 < bryantEta) :
    HasDerivAt (fun ρ => ∫ u in (0 : ℝ)..(ρ ^ 2), bryantFhalfOfS u)
      (2 * r * bryantFhalfOfS (r ^ 2)) r := by
  have hη := bryantTauOfS_spec.1
  have hr2 : r ^ 2 ∈ Ioo (-bryantEta) bryantEta :=
    ⟨lt_of_lt_of_le (neg_lt_zero.mpr hη) (sq_nonneg r), hrη⟩
  have h0 : (0 : ℝ) ∈ Ioo (-bryantEta) bryantEta := ⟨neg_lt_zero.mpr hη, hη⟩
  have hint := hasDerivAt_intervalIntegral_right_Ioo (c := 0) h0
    bryantFhalfOfS_contDiffOn.continuousOn hr2
  let g : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, bryantFhalfOfS u
  have hint' : HasDerivAt g (bryantFhalfOfS (r ^ 2)) (r ^ 2) := by
    simpa only [g, zero_add] using hint
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have hcomp := hint'.comp_of_eq r hsq rfl
  refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv ?_
  ring

private lemma bryantFhalf_mul_eq {r : ℝ} (hr0 : 0 < r) (hrη : r ^ 2 < bryantEta) :
    2 * r * bryantFhalfOfS (r ^ 2) =
      ((bryantTraj (bryantTOfR r)).2 - 2 * (bryantTraj (bryantTOfR r)).1) / bryantW r := by
  have hov := bryant_overlap hr0 hrη
  let τ := bryantTauOfS (r ^ 2)
  have hτ_pos : 0 < τ := bryantTauOfS_pos ⟨sq_pos_of_pos hr0, hrη⟩
  have hτ_mem := bryantTauOfS_mem ⟨by linarith [bryantTauOfS_spec.1, sq_pos_of_pos hr0], hrη⟩
  have hAC := bryantAC_eq_traj τ ⟨hτ_pos, hτ_mem.2.1.2.le⟩
  rw [← hov.1] at hAC
  let x := (bryantTraj (bryantTOfR r)).1
  let y := (bryantTraj (bryantTOfR r)).2
  have hy2x : y - 2 * x = τ * (4 * bryantA τ + τ * bryantC τ) := by
    have hx : 1 - x = τ * bryantA τ := by
      change 1 - (bryantTraj (bryantTOfR r)).1 = _
      rw [hAC.1, mul_div_cancel₀ _ hτ_pos.ne']
    have hw : y + 2 * x - 4 = τ ^ 2 * bryantC τ := by
      change (bryantTraj (bryantTOfR r)).2 + 2 * (bryantTraj (bryantTOfR r)).1 - 4 = _
      rw [hAC.2, mul_div_cancel₀ _ (pow_ne_zero 2 hτ_pos.ne')]
    have heq : y - 2 * x = (y + 2 * x - 4) + 4 * (1 - x) := by ring
    rw [heq, hx, hw]; ring
  have hw_eq : bryantW r = r * (bryantEw τ / bryantEr τ) := by
    dsimp only [bryantW, bryantQ]
    split_ifs
    rfl
  have hr2 : r ^ 2 = τ * bryantEr τ ^ 2 := hτ_mem.2.2.symm
  dsimp only [bryantFhalfOfS, τ]
  change _ = (y - 2 * x) / bryantW r
  rw [hy2x, hw_eq]
  have hEw_ne : bryantEw τ ≠ 0 := (bryantEw_pos τ).ne'
  have hEr_ne : bryantEr τ ≠ 0 := (bryantEr_pos hτ_mem.2.1).ne'
  calc 2 * r * ((4 * bryantA τ + τ * bryantC τ) / (2 * bryantEw τ * bryantEr τ))
      = r ^ 2 * (4 * bryantA τ + τ * bryantC τ) / (r * bryantEw τ * bryantEr τ) := by
          field_simp [hr0.ne', hEw_ne, hEr_ne]
    _ = (τ * bryantEr τ ^ 2) * (4 * bryantA τ + τ * bryantC τ) / (r * bryantEw τ * bryantEr τ) := by
          rw [hr2]
    _ = τ * (4 * bryantA τ + τ * bryantC τ) / (r * (bryantEw τ / bryantEr τ)) := by
          field_simp [hr0.ne', hEw_ne, hEr_ne]

private lemma bryantFRad_eq_pos {r : ℝ} (hr : 0 < r) :
    bryantFRad r = (∫ u in (0 : ℝ)..((Real.sqrt bryantEta / 2) ^ 2), bryantFhalfOfS u) +
      ∫ ρ in (Real.sqrt bryantEta / 2)..r,
        ((bryantTraj (bryantTOfR ρ)).2 - 2 * (bryantTraj (bryantTOfR ρ)).1) / bryantW ρ := by
  dsimp only [bryantFRad]
  split_ifs with hlt
  · let a := Real.sqrt bryantEta / 2
    have ha_pos : 0 < a := div_pos (Real.sqrt_pos.mpr bryantTauOfS_spec.1) (by norm_num)
    have ha2 : a ^ 2 < bryantEta := by
      rw [div_pow, Real.sq_sqrt bryantTauOfS_spec.1.le]
      linarith [bryantTauOfS_spec.1]
    have hmin_pos : 0 < min a r := lt_min ha_pos hr
    have hmax_lt : max a r ^ 2 < bryantEta := by
      rcases le_total a r with h | h
      · simpa [max_eq_right h] using hlt
      · simpa [max_eq_left h] using ha2
    have hu_sub : uIcc a r ⊆ Ioo 0 (Real.sqrt bryantEta) := by
      intro ρ hρ
      have h1 : min a r ≤ ρ := by
        rcases le_total a r with h | h
        · rw [uIcc_of_le h] at hρ; simpa [min_eq_left h] using hρ.1
        · rw [uIcc_of_ge h] at hρ; simpa [min_eq_right h] using hρ.1
      have h2 : ρ ≤ max a r := by
        rcases le_total a r with h | h
        · rw [uIcc_of_le h] at hρ; simpa [max_eq_right h] using hρ.2
        · rw [uIcc_of_ge h] at hρ; simpa [max_eq_left h] using hρ.2
      have hρp : 0 < ρ := hmin_pos.trans_le h1
      have hρsq : ρ ^ 2 < bryantEta := by
        calc ρ ^ 2 ≤ max a r ^ 2 := sq_le_sq' (by linarith) h2
          _ < bryantEta := hmax_lt
      exact ⟨hρp, Real.lt_sqrt_of_sq_lt hρsq⟩
    have hder : ∀ ρ ∈ uIcc a r, HasDerivAt (fun x => ∫ u in (0 : ℝ)..(x ^ 2), bryantFhalfOfS u)
        (((bryantTraj (bryantTOfR ρ)).2 - 2 * (bryantTraj (bryantTOfR ρ)).1) / bryantW ρ) ρ := by
      intro ρ hρ
      have hρm := hu_sub hρ
      have hρ2 : ρ ^ 2 < bryantEta := (Real.lt_sqrt (by linarith [hρm.1])).mp hρm.2
      rw [← bryantFhalf_mul_eq hρm.1 hρ2]
      exact bryantFRad_near_hasDerivAt hρ2
    have hcont : ContinuousOn (fun ρ =>
        ((bryantTraj (bryantTOfR ρ)).2 - 2 * (bryantTraj (bryantTOfR ρ)).1) / bryantW ρ)
        (uIcc a r) := by
      have hm : uIcc a r ⊆ Ioi 0 := fun ρ hρ => (hu_sub hρ).1
      have hT : ContinuousOn (fun ρ => bryantTraj (bryantTOfR ρ)) (uIcc a r) :=
        (bryantTraj_contDiff.continuous.continuousOn.comp
          bryantTOfR_spec.1.continuousOn (mapsTo_univ _ _)).mono hm
      refine (((continuous_snd.continuousOn.comp hT (mapsTo_univ _ _)).sub
        (continuousOn_const.mul (continuous_fst.continuousOn.comp hT (mapsTo_univ _ _)))).div
        (bryantW_contDiff.continuous.continuousOn.mono hm) fun ρ hρ => (bryantW_pos (hm hρ)).ne')
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable)
    rw [hint]
    ring
  · rw [abs_of_pos hr]

private lemma bryantFRad_contDiff : ContDiff ℝ ∞ bryantFRad := by
  rw [contDiff_iff_contDiffAt]
  have hη := bryantTauOfS_spec.1
  have hU1_open : IsOpen { r : ℝ | r ^ 2 < bryantEta } := isOpen_Iio.preimage (continuous_pow 2)
  have hf_near : ContDiffOn ℝ ∞ (fun r : ℝ => ∫ u in (0 : ℝ)..(r ^ 2), bryantFhalfOfS u)
      { r : ℝ | r ^ 2 < bryantEta } := by
    refine contDiffOn_infty.mpr fun k => ?_
    have hk : ContDiffOn ℝ (k + 1 : ℕ) (fun s => (0 : ℝ) + ∫ u in (0 : ℝ)..s, bryantFhalfOfS u)
        (Ioo (-bryantEta) bryantEta) :=
      contDiffOn_intervalIntegral_succ_of_contDiffOn hη
        (bryantFhalfOfS_contDiffOn.of_le (by simp))
    have hk' : ContDiffOn ℝ (k + 1 : ℕ) (fun s => ∫ u in (0 : ℝ)..s, bryantFhalfOfS u)
        (Ioo (-bryantEta) bryantEta) := hk.congr fun _ _ => (zero_add _).symm
    have hmap : MapsTo (fun r : ℝ => r ^ 2) { r : ℝ | r ^ 2 < bryantEta }
        (Ioo (-bryantEta) bryantEta) := fun r hr =>
      ⟨lt_of_lt_of_le (neg_lt_zero.mpr hη) (sq_nonneg r), hr⟩
    exact (hk'.comp ((contDiff_id.pow 2).contDiffOn.of_le le_top) hmap).of_le
      (Nat.cast_le.mpr (Nat.le_succ k))
  have hf_pos : ContDiffOn ℝ ∞ (fun r : ℝ =>
      (∫ u in (0 : ℝ)..((Real.sqrt bryantEta / 2) ^ 2), bryantFhalfOfS u) +
        ∫ ρ in (Real.sqrt bryantEta / 2)..r,
          ((bryantTraj (bryantTOfR ρ)).2 - 2 * (bryantTraj (bryantTOfR ρ)).1) / bryantW ρ)
      (Ioi 0) := by
    let g : ℝ → ℝ := fun ρ =>
      ((bryantTraj (bryantTOfR ρ)).2 - 2 * (bryantTraj (bryantTOfR ρ)).1) / bryantW ρ
    have hg_cd : ContDiffOn ℝ ∞ g (Ioi 0) := by
      have hT := bryantTraj_contDiff.comp_contDiffOn bryantTOfR_spec.1
      exact ((contDiffOn_snd.comp hT (mapsTo_univ _ _)).sub
        (contDiffOn_const.mul (contDiffOn_fst.comp hT (mapsTo_univ _ _)))).div
        bryantW_contDiff.contDiffOn fun ρ hρ => (bryantW_pos hρ).ne'
    have hg_cont : ContinuousOn g (Ioi 0) := hg_cd.continuousOn
    let a := Real.sqrt bryantEta / 2
    have ha : a ∈ Ioi (0 : ℝ) := div_pos (Real.sqrt_pos.mpr hη) (by norm_num)
    refine contDiffOn_infty.mpr fun k => ?_
    have hk : ContDiffOn ℝ (k + 1 : ℕ) (fun r => (∫ u in (0 : ℝ)..(a ^ 2), bryantFhalfOfS u) +
        ∫ ρ in a..r, g ρ) (Ioi 0) := by
      refine contDiffOn_succ_of_hasDerivAt isOpen_Ioi (fun r hr => ?_) (hg_cd.of_le (by simp))
      have hsub : uIcc a r ⊆ Ioi 0 := fun ρ hρ => by
        rcases le_total a r with h | h
        · rw [uIcc_of_le h] at hρ; exact ha.trans_le hρ.1
        · rw [uIcc_of_ge h] at hρ; exact hr.trans_le hρ.1
      have hder := intervalIntegral.integral_hasDerivAt_right
        ((hg_cont.mono hsub).intervalIntegrable)
        (hg_cont.stronglyMeasurableAtFilter isOpen_Ioi r hr)
        (hg_cont.continuousAt (isOpen_Ioi.mem_nhds hr))
      exact hder.const_add _
    exact hk.of_le (Nat.cast_le.mpr (Nat.le_succ k))
  have hF_pos : ∀ r : ℝ, 0 < r → ContDiffAt ℝ ∞ bryantFRad r := fun r hr =>
    (hf_pos.contDiffAt (isOpen_Ioi.mem_nhds hr)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hr) fun _ hρ => bryantFRad_eq_pos hρ)
  intro r
  by_cases hlt : r ^ 2 < bryantEta
  · refine (hf_near.contDiffAt (hU1_open.mem_nhds hlt)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hU1_open.mem_nhds hlt) fun s hs => ?_)
    dsimp only [bryantFRad]
    split_ifs with h
    · rfl
    · exact (h hs).elim
  · rcases lt_trichotomy r 0 with hrn | rfl | hrp
    · have hneg : ContDiffAt ℝ ∞ bryantFRad (-r) := hF_pos (-r) (neg_pos.mpr hrn)
      have hev : bryantFRad =ᶠ[𝓝 r] fun s => bryantFRad (-s) :=
        Eventually.of_forall fun s => (bryantFRad_even s).symm
      exact (hneg.comp r (contDiff_neg (𝕜 := ℝ)).contDiffAt).congr_of_eventuallyEq hev
    · exfalso; apply hlt; simpa using hη
    · exact hF_pos r hrp

private lemma bryantFRad_deriv_zero : deriv bryantFRad 0 = 0 :=
  deriv_zero_eq_zero_of_even
    (bryantFRad_contDiff.differentiable (by simp)).differentiableAt bryantFRad_even

private lemma bryantFRad_hasDerivAt_pos {r : ℝ} (hr : 0 < r) :
    HasDerivAt bryantFRad
      (((bryantTraj (bryantTOfR r)).2 - 2 * (bryantTraj (bryantTOfR r)).1) / bryantW r) r := by
  let g : ℝ → ℝ := fun ρ =>
    ((bryantTraj (bryantTOfR ρ)).2 - 2 * (bryantTraj (bryantTOfR ρ)).1) / bryantW ρ
  have hg_cont : ContinuousOn g (Ioi 0) :=
    (((continuous_snd.continuousOn.comp
      (bryantTraj_contDiff.continuous.continuousOn.comp bryantTOfR_spec.1.continuousOn
        (mapsTo_univ _ _)) (mapsTo_univ _ _)).sub
      (continuousOn_const.mul (continuous_fst.continuousOn.comp
        (bryantTraj_contDiff.continuous.continuousOn.comp bryantTOfR_spec.1.continuousOn
          (mapsTo_univ _ _)) (mapsTo_univ _ _)))).div
      bryantW_contDiff.continuous.continuousOn fun ρ hρ => (bryantW_pos hρ).ne')
  let a := Real.sqrt bryantEta / 2
  have ha : 0 < a := div_pos (Real.sqrt_pos.mpr bryantTauOfS_spec.1) (by norm_num)
  have hsub : uIcc a r ⊆ Ioi 0 := fun ρ hρ => by
    rcases le_total a r with h | h
    · rw [uIcc_of_le h] at hρ; exact ha.trans_le hρ.1
    · rw [uIcc_of_ge h] at hρ; exact hr.trans_le hρ.1
  have hder := (intervalIntegral.integral_hasDerivAt_right (hg_cont.mono hsub).intervalIntegrable
    (hg_cont.stronglyMeasurableAtFilter isOpen_Ioi r hr)
    (hg_cont.continuousAt (isOpen_Ioi.mem_nhds hr))).const_add
    (∫ u in (0 : ℝ)..((Real.sqrt bryantEta / 2) ^ 2), bryantFhalfOfS u)
  exact hder.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hr) fun _ hρ => bryantFRad_eq_pos hρ)

private lemma bryantFRad_eq_soliton_pos {r : ℝ} (hr : 0 < r) :
    deriv (deriv bryantFRad) r = -2 * deriv (deriv bryantW) r / bryantW r ∧
    (deriv bryantW r / bryantW r) * deriv bryantFRad r =
      -deriv (deriv bryantW) r / bryantW r + (1 - deriv bryantW r ^ 2) / bryantW r ^ 2 := by
  let x := (bryantTraj (bryantTOfR r)).1
  let y := (bryantTraj (bryantTOfR r)).2
  have hw := bryantW_pos hr
  have heq : deriv bryantFRad =ᶠ[𝓝 r] fun ρ =>
      ((bryantTraj (bryantTOfR ρ)).2 - 2 * (bryantTraj (bryantTOfR ρ)).1) / bryantW ρ :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hr) fun ρ hρ =>
      (bryantFRad_hasDerivAt_pos hρ).deriv
  have hx_der : HasDerivAt (fun ρ => (bryantTraj (bryantTOfR ρ)).1)
      ((x * (x - y) + 1) / bryantW r) r := by
    have h := (BryantODE.hasDerivAt_fst_at (bryantTraj_spec.1 (bryantTOfR r))).comp r
      (bryantTOfR_spec.2.2.2 r hr)
    rw [← bryantW_eq_wt hr, ← div_eq_mul_inv] at h
    exact h
  have hy_der : HasDerivAt (fun ρ => (bryantTraj (bryantTOfR ρ)).2)
      ((x * (y - 2 * x)) / bryantW r) r := by
    have h := (BryantODE.hasDerivAt_snd_at (bryantTraj_spec.1 (bryantTOfR r))).comp r
      (bryantTOfR_spec.2.2.2 r hr)
    rw [← bryantW_eq_wt hr, ← div_eq_mul_inv] at h
    exact h
  have hw_der : HasDerivAt bryantW x r := bryantW_hasDerivAt_pos hr
  have hf_der2 : HasDerivAt (deriv bryantFRad)
      (((x * (y - 2 * x) / bryantW r - 2 * ((x * (x - y) + 1) / bryantW r)) * bryantW r -
        (y - 2 * x) * x) / bryantW r ^ 2) r :=
    ((hy_der.sub (hx_der.const_mul 2)).div hw_der hw.ne').congr_of_eventuallyEq heq
  rw [hf_der2.deriv, (bryantW_hasDerivAt2_pos hr).deriv, (bryantW_hasDerivAt_pos hr).deriv,
    (bryantFRad_hasDerivAt_pos hr).deriv]
  constructor <;> field_simp [hw.ne'] <;> ring

private lemma bryantFRad_deriv2_zero : deriv (deriv bryantFRad) 0 = 4 * bryantC0 := by
  have hd2 : ContDiff ℝ (2 : ℕ) bryantFRad := bryantFRad_contDiff.of_le (by simp)
  have hd1 : ContDiff ℝ (1 : ℕ) (deriv bryantFRad) := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, Nat.cast_succ] at hd2
    exact (contDiff_succ_iff_deriv.mp hd2).2.2
  have hf2_cont : Continuous (deriv (deriv bryantFRad)) := hd1.continuous_deriv le_rfl
  have hlim1 : Tendsto (deriv (deriv bryantFRad)) (𝓝[>] 0) (𝓝 (deriv (deriv bryantFRad) 0)) :=
    hf2_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim2 : Tendsto (deriv (deriv bryantFRad)) (𝓝[>] 0) (𝓝 (4 * bryantC0)) := by
    have h := bryantK01_tendsto_zero.const_mul (2 : ℝ)
    rw [show (2 : ℝ) * (2 * bryantC0) = 4 * bryantC0 by ring] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [(bryantFRad_eq_soliton_pos hr).1]
    ring
  exact tendsto_nhds_unique hlim1 hlim2

private lemma bryantW_conc {r : ℝ} (hr : 0 < r) : deriv (deriv bryantW) r < 0 := by
  have hk := bryantK01_pos hr
  have hw := bryantW_pos hr
  have hneg : 0 < -deriv (deriv bryantW) r := by
    have := mul_pos hk hw
    rw [div_mul_cancel₀ _ hw.ne'] at this
    exact this
  linarith

private lemma bryantW_abs_deriv_lt_one {r : ℝ} (hr : 0 < r) : |deriv bryantW r| < 1 := by
  have hd := bryantW_deriv_pos hr
  rw [abs_of_pos hd.1]
  exact hd.2

private lemma bryantW_div_tendsto_zero :
    Tendsto (fun r => bryantW r / r) (𝓝[>] 0) (𝓝 1) := by
  have hQ : Tendsto bryantQ (𝓝[>] 0) (𝓝 1) := by
    simpa [bryantQ_zero] using (bryantQ_contDiff.continuous.continuousAt (x := 0)).tendsto.mono_left
      nhdsWithin_le_nhds
  refine hQ.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hrp : 0 < r := hr
  change bryantQ r = (r * bryantQ r) / r
  rw [mul_div_cancel_left₀ _ hrp.ne']

end BryantSmoothFunctions

/-! ## Section 3: Existence and verification of the concrete Bryant soliton -/

section BryantConstruction

open DifferentialGeometry.Geometry.Metric

private lemma bryantProfile_exists :
    ∃ (w f : ℝ → ℝ),
      ContDiff ℝ ∞ w ∧ (∀ r, w (-r) = -w r) ∧ deriv w 0 = 1 ∧ (∀ r, 0 < r → 0 < w r) ∧
      (∀ r, 0 < r → deriv (deriv w) r < 0 ∧ |deriv w r| < 1) ∧
      ContDiff ℝ ∞ f ∧ (∀ r, f (-r) = f r) ∧
      (∀ r, 0 < r →
        deriv (deriv f) r = -2 * deriv (deriv w) r / w r ∧
        (deriv w r / w r) * deriv f r =
          -deriv (deriv w) r / w r + (1 - deriv w r ^ 2) / w r ^ 2) ∧
      (∃ κ : ℝ, 0 < κ ∧
        Tendsto (fun r => w r / r) (𝓝[>] 0) (𝓝 1) ∧
        Tendsto (fun r => -deriv (deriv w) r / w r) (𝓝[>] 0) (𝓝 κ) ∧
        Tendsto (fun r => (1 - deriv w r ^ 2) / w r ^ 2) (𝓝[>] 0) (𝓝 κ)) :=
  ⟨bryantW, bryantFRad, bryantW_contDiff, bryantW_odd, bryantW_deriv_zero,
    fun _ hr => bryantW_pos hr, fun _ hr => ⟨bryantW_conc hr, bryantW_abs_deriv_lt_one hr⟩,
    bryantFRad_contDiff, bryantFRad_even, fun _ hr => bryantFRad_eq_soliton_pos hr,
    2 * bryantC0, mul_pos (by norm_num) bryantC0_pos, bryantW_div_tendsto_zero,
    bryantK01_tendsto_zero, bryantK12_tendsto_zero⟩

lemma bryantProfile_exists_public :
    ∃ (w f : ℝ → ℝ),
      ContDiff ℝ ∞ w ∧ (∀ r, w (-r) = -w r) ∧ deriv w 0 = 1 ∧ (∀ r, 0 < r → 0 < w r) ∧
      (∀ r, 0 < r → deriv (deriv w) r < 0 ∧ |deriv w r| < 1) ∧
      ContDiff ℝ ∞ f ∧ (∀ r, f (-r) = f r) ∧
      (∀ r, 0 < r →
        deriv (deriv f) r = -2 * deriv (deriv w) r / w r ∧
        (deriv w r / w r) * deriv f r =
          -deriv (deriv w) r / w r + (1 - deriv w r ^ 2) / w r ^ 2) ∧
      (∃ κ : ℝ, 0 < κ ∧
        Tendsto (fun r => w r / r) (𝓝[>] 0) (𝓝 1) ∧
        Tendsto (fun r => -deriv (deriv w) r / w r) (𝓝[>] 0) (𝓝 κ) ∧
        Tendsto (fun r => (1 - deriv w r ^ 2) / w r ^ 2) (𝓝[>] 0) (𝓝 κ)) :=
  bryantProfile_exists

noncomputable def bryantMetricW : ℝ → ℝ := Classical.choose bryantProfile_exists_public

noncomputable def bryantMetricF : ℝ → ℝ :=
  Classical.choose (Classical.choose_spec bryantProfile_exists_public)

lemma bryantMetricWF_spec :
    ContDiff ℝ ∞ bryantMetricW ∧
    (∀ r, bryantMetricW (-r) = -bryantMetricW r) ∧
    deriv bryantMetricW 0 = 1 ∧
    (∀ r, 0 < r → 0 < bryantMetricW r) ∧
    (∀ r, 0 < r → deriv (deriv bryantMetricW) r < 0 ∧ |deriv bryantMetricW r| < 1) ∧
    ContDiff ℝ ∞ bryantMetricF ∧
    (∀ r, bryantMetricF (-r) = bryantMetricF r) ∧
    (∀ r, 0 < r →
      deriv (deriv bryantMetricF) r = -2 * deriv (deriv bryantMetricW) r / bryantMetricW r ∧
      (deriv bryantMetricW r / bryantMetricW r) * deriv bryantMetricF r =
        -deriv (deriv bryantMetricW) r / bryantMetricW r +
          (1 - deriv bryantMetricW r ^ 2) / bryantMetricW r ^ 2) ∧
    (∃ κ : ℝ, 0 < κ ∧
      Tendsto (fun r => bryantMetricW r / r) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun r => -deriv (deriv bryantMetricW) r / bryantMetricW r) (𝓝[>] 0) (𝓝 κ) ∧
      Tendsto (fun r => (1 - deriv bryantMetricW r ^ 2) / bryantMetricW r ^ 2)
        (𝓝[>] 0) (𝓝 κ)) :=
  Classical.choose_spec (Classical.choose_spec bryantProfile_exists_public)

/-- The explicit smooth 3D Bryant soliton metric on `BryantSpace = ℝ^3`. -/
def bryantMetric : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace :=
  radialMetricOfOdd bryantMetricW bryantMetricWF_spec.1 bryantMetricWF_spec.2.1
    bryantMetricWF_spec.2.2.1 bryantMetricWF_spec.2.2.2.1

/-- The explicit smooth radial Bryant soliton potential on `BryantSpace = ℝ^3`. -/
def bryantPotential : C^∞⟮𝓘(ℝ, BryantSpace), BryantSpace; ℝ⟯ :=
  ⟨fun x => bryantMetricF ‖x‖,
    (contDiff_norm_comp_of_even bryantMetricWF_spec.2.2.2.2.2.1
      bryantMetricWF_spec.2.2.2.2.2.2.1).contMDiff⟩

private lemma bryantMetric_inner_zero (v w : BryantSpace) :
    bryantMetric.inner 0 v w = ⟪v, w⟫_ℝ :=
  radialMetricOfOdd_inner_zero bryantMetricWF_spec.1 bryantMetricWF_spec.2.1
    bryantMetricWF_spec.2.2.1 bryantMetricWF_spec.2.2.2.1 v w

private lemma bryantMetric_inner_ne_zero {x : BryantSpace} (hx : x ≠ 0) (v w : BryantSpace) :
    bryantMetric.inner x v w = radialBilinearField bryantMetricW x v w :=
  radialMetricOfOdd_inner_ne_zero bryantMetricWF_spec.1 bryantMetricWF_spec.2.1
    bryantMetricWF_spec.2.2.1 bryantMetricWF_spec.2.2.2.1 hx v w

private lemma bryantMetric_isRotationallySymmetric : IsRotationallySymmetric bryantMetric := by
  intro A x v w
  let vE : BryantSpace := tangentSpaceModelContinuousLinearEquiv x v
  let wE : BryantSpace := tangentSpaceModelContinuousLinearEquiv x w
  by_cases hx : x = 0
  · subst hx
    have h01 : bryantMetric.inner (A 0) (A vE) (A wE) = ⟪A vE, A wE⟫_ℝ := by
      rw [map_zero]
      exact bryantMetric_inner_zero (A vE) (A wE)
    have h02 : bryantMetric.inner 0 vE wE = ⟪vE, wE⟫_ℝ := bryantMetric_inner_zero vE wE
    exact h01.trans ((A.inner_map_map vE wE).trans h02.symm)
  · have hAx : A x ≠ 0 := fun h0 => hx (A.injective (h0.trans A.map_zero.symm))
    have h1 : bryantMetric.inner (A x) (A vE) (A wE) =
        radialBilinearField bryantMetricW (A x) (A vE) (A wE) :=
      bryantMetric_inner_ne_zero hAx (A vE) (A wE)
    have h2 : bryantMetric.inner x vE wE = radialBilinearField bryantMetricW x vE wE :=
      bryantMetric_inner_ne_zero hx vE wE
    exact h1.trans ((radialBilinearField_linearIsometry A.toLinearIsometry
      bryantMetricW x vE wE).trans h2.symm)

private lemma bryantPotential_isRotationallySymmetricFunction :
    IsRotationallySymmetricFunction bryantPotential := by
  intro A x
  change bryantMetricF ‖A x‖ = bryantMetricF ‖x‖
  rw [A.norm_map]

private lemma bryantMetric_tangentBilinear_eq {x : BryantSpace} (hx : x ≠ 0) :
    (fun y : BryantSpace => tangentBilinearFormToModel y (bryantMetric.inner y)) =ᶠ[𝓝 x]
      radialBilinearField bryantMetricW := by
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  ext u v
  rw [tangentBilinearFormToModel_apply]
  exact bryantMetric_inner_ne_zero hy u v

private lemma bryantMetric_complete : RiemannianMetricComplete bryantMetric := by
  let φ : BryantSpace → ℝ := fun x => Real.sqrt (1 + ‖x‖ ^ 2)
  have hsq_pos : ∀ x : BryantSpace, 0 < 1 + ‖x‖ ^ 2 := fun x => by positivity
  have hφ_cd : ContDiff ℝ ∞ φ :=
    (contDiff_const.add (contDiff_id.norm_sq ℝ)).sqrt (fun x => (hsq_pos x).ne')
  have hφ_cmd : ContMDiff 𝓘(ℝ, BryantSpace) 𝓘(ℝ, ℝ) ∞ φ := hφ_cd.contMDiff
  have hcpt : ∀ c : ℝ, IsCompact { x : BryantSpace | φ x ≤ c } := by
    intro c
    have hclosed : IsClosed { x : BryantSpace | φ x ≤ c } :=
      isClosed_le hφ_cd.continuous continuous_const
    have hsub : { x : BryantSpace | φ x ≤ c } ⊆ Metric.closedBall 0 (max 0 c) := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : ‖x‖ ≤ φ x := by
        have hle : ‖x‖ ^ 2 ≤ 1 + ‖x‖ ^ 2 := le_add_of_nonneg_left zero_le_one
        have hsq : Real.sqrt (‖x‖ ^ 2) ≤ Real.sqrt (1 + ‖x‖ ^ 2) := Real.sqrt_le_sqrt hle
        rwa [Real.sqrt_sq (norm_nonneg x)] at hsq
      exact (h1.trans hx).trans (le_max_right 0 c)
    exact (isCompact_closedBall (0 : BryantSpace) (max 0 c)).of_isClosed_subset hclosed hsub
  have hbound : ∀ (x : BryantSpace) (v : TangentSpace 𝓘(ℝ, BryantSpace) x),
      (mvfderiv 𝓘(ℝ, BryantSpace) φ x v) * (mvfderiv 𝓘(ℝ, BryantSpace) φ x v) ≤
        bryantMetric.inner x v v := by
    intro x v
    let vE : BryantSpace := tangentSpaceModelContinuousLinearEquiv x v
    have hnorm_der : HasFDerivAt (fun y : BryantSpace => (1 : ℝ) + ‖y‖ ^ 2)
        ((2 : ℝ) • (innerSL ℝ x)) x := by
      have h1 := ((hasFDerivAt_id x).inner (𝕜 := ℝ) (hasFDerivAt_id x)).const_add (1 : ℝ)
      have h2 : (fun t : BryantSpace => (1 : ℝ) + ⟪id t, id t⟫_ℝ) =
          fun y => (1 : ℝ) + ‖y‖ ^ 2 :=
        funext fun y => by simp
      rw [h2] at h1
      refine h1.congr_fderiv ?_
      ext y
      simp [two_smul, real_inner_comm]
    have hφ_der : HasFDerivAt φ ((1 / (2 * φ x)) • ((2 : ℝ) • (innerSL ℝ x))) x := by
      have := hnorm_der.sqrt (hsq_pos x).ne'
      refine this.congr_fderiv ?_
      ext y
      simp [φ, smul_eq_mul]
    have hdv : mvfderiv 𝓘(ℝ, BryantSpace) φ x v = ⟪x, vE⟫_ℝ / φ x := by
      rw [mvfderiv_model_apply_eq_fderiv, hφ_der.fderiv]
      change ((1 / (2 * φ x)) • ((2 : ℝ) • (innerSL ℝ x))) vE = ⟪x, vE⟫_ℝ / φ x
      simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
      have hne : φ x ≠ 0 := (Real.sqrt_pos.mpr (hsq_pos x)).ne'
      field_simp [hne]
    rw [hdv]
    by_cases hx : x = 0
    · subst hx
      simp only [inner_zero_left, zero_div, mul_zero]
      change 0 ≤ bryantMetric.inner 0 vE vE
      rw [bryantMetric_inner_zero vE vE, real_inner_self_eq_norm_sq]
      exact sq_nonneg _
    · have hinner_sq : ⟪NormedSpace.normalize x, vE⟫_ℝ ^ 2 ≤
          radialBilinearField bryantMetricW x vE vE :=
        inner_sq_le_radialBilinearField bryantMetricW hx vE
      have hmet : radialBilinearField bryantMetricW x vE vE = bryantMetric.inner x vE vE :=
        (bryantMetric_inner_ne_zero hx vE vE).symm
      rw [hmet] at hinner_sq
      have hnorm_eq : ⟪NormedSpace.normalize x, vE⟫_ℝ ^ 2 = ⟪x, vE⟫_ℝ ^ 2 / ‖x‖ ^ 2 := by
        simp only [NormedSpace.normalize, inner_smul_left, RCLike.conj_to_real, mul_pow, inv_pow]
        ring
      rw [hnorm_eq] at hinner_sq
      have hx2 : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
      have hφ2 : φ x ^ 2 = 1 + ‖x‖ ^ 2 := Real.sq_sqrt (hsq_pos x).le
      calc (⟪x, vE⟫_ℝ / φ x) * (⟪x, vE⟫_ℝ / φ x)
          = ⟪x, vE⟫_ℝ ^ 2 / (1 + ‖x‖ ^ 2) := by rw [← hφ2]; ring
        _ ≤ ⟪x, vE⟫_ℝ ^ 2 / ‖x‖ ^ 2 :=
            div_le_div_of_nonneg_left (sq_nonneg _) hx2 (le_add_of_nonneg_left zero_le_one)
        _ ≤ bryantMetric.inner x v v := hinner_sq
  exact RiemannianMetricComplete.of_properFun hcpt
    (fun x y => ofReal_abs_sub_le_riemannianEDistOf bryantMetric φ hφ_cmd hbound x y)

private lemma contMDiff_constantModelVectorField (v : BryantSpace) :
    ContMDiff 𝓘(ℝ, BryantSpace) (𝓘(ℝ, BryantSpace).prod 𝓘(ℝ, BryantSpace)) ∞
      (fun y : BryantSpace => (⟨y, constantModelVectorField v y⟩ :
        TangentBundle 𝓘(ℝ, BryantSpace) BryantSpace)) := by
  have h : (fun y : BryantSpace => (⟨y, constantModelVectorField v y⟩ :
      TangentBundle 𝓘(ℝ, BryantSpace) BryantSpace)) =
      fun y : BryantSpace => (⟨y, (show TangentSpace 𝓘(ℝ, BryantSpace) y from v)⟩ :
        TangentBundle 𝓘(ℝ, BryantSpace) BryantSpace) :=
    funext fun _ => rfl
  rw [h]
  exact contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const

private lemma contMDiffAt_constantModelVectorField (v x : BryantSpace) :
    ContMDiffAt 𝓘(ℝ, BryantSpace) (𝓘(ℝ, BryantSpace).prod 𝓘(ℝ, BryantSpace)) ∞
      (fun y : BryantSpace => (⟨y, constantModelVectorField v y⟩ :
        TangentBundle 𝓘(ℝ, BryantSpace) BryantSpace)) x :=
  (contMDiff_constantModelVectorField v) x

private lemma mdifferentiableAt_constantModelVectorField (v x : BryantSpace) :
    MDifferentiableAt 𝓘(ℝ, BryantSpace) (𝓘(ℝ, BryantSpace).prod 𝓘(ℝ, BryantSpace))
      (fun y : BryantSpace => (⟨y, constantModelVectorField v y⟩ :
        TangentBundle 𝓘(ℝ, BryantSpace) BryantSpace)) x :=
  (contMDiffAt_constantModelVectorField v x).mdifferentiableAt (by simp)

private lemma continuous_constantModelVectorField (v : BryantSpace) :
    Continuous (fun y : BryantSpace => (⟨y, constantModelVectorField v y⟩ :
      TangentBundle 𝓘(ℝ, BryantSpace) BryantSpace)) :=
  (contMDiff_constantModelVectorField v).continuous

private lemma hessFun_comp_of_contDiffOn_local
    {f : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    {u : BryantSpace → ℝ} (hu : ContMDiff 𝓘(ℝ, BryantSpace) 𝓘(ℝ, ℝ) ∞ u)
    (x : BryantSpace) (hx : u x ∈ s) (v w : TangentSpace 𝓘(ℝ, BryantSpace) x) :
    hessFun bryantMetric (fun y => f (u y)) x v w =
      deriv (deriv f) (u x) * mvfderiv 𝓘(ℝ, BryantSpace) u x v *
        mvfderiv 𝓘(ℝ, BryantSpace) u x w +
        deriv f (u x) * hessFun bryantMetric u x v w := by
  obtain ⟨F, hF, heq⟩ := DifferentialGeometry.exists_smooth_germ (I := 𝓘(ℝ))
    hs hx (contMDiffOn_iff_contDiffOn.mpr hf)
  have hF' : ContDiff ℝ ∞ F := contMDiff_iff_contDiff.mp hF
  have hc := heq.comp_tendsto
    (show Tendsto u (𝓝 x) (𝓝 (u x)) from hu.continuous.continuousAt.tendsto)
  change (fun y => F (u y)) =ᶠ[𝓝 x] (fun y => f (u y)) at hc
  rw [← hessFun_congr bryantMetric hc, hessFun_comp bryantMetric hF' hu,
    heq.deriv_eq, heq.deriv.deriv_eq]

private lemma bryantMetric_ricci_basis {x : BryantSpace} (hx : x ≠ 0)
    (b : OrthonormalBasis (Fin 3) ℝ BryantSpace) (hb : b 0 = NormedSpace.normalize x) :
    let B := radialMetricBasis bryantMetricW hx
      (bryantMetricWF_spec.2.2.2.1 ‖x‖ (norm_pos_iff.mpr hx)).ne' b
    ∀ i j : Fin 3,
      ricciTensor bryantMetric x (B i) (B j) =
        if i = j then
          if i = 0 then -2 * deriv (deriv bryantMetricW) ‖x‖ / bryantMetricW ‖x‖
          else -deriv (deriv bryantMetricW) ‖x‖ / bryantMetricW ‖x‖ +
            (1 - deriv bryantMetricW ‖x‖ ^ 2) / bryantMetricW ‖x‖ ^ 2
        else 0 := by
  intro B i j
  have hw_pos : 0 < bryantMetricW ‖x‖ := bryantMetricWF_spec.2.2.2.1 ‖x‖ (norm_pos_iff.mpr hx)
  have hw_ne : bryantMetricW ‖x‖ ≠ 0 := hw_pos.ne'
  have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hr_ne : ‖x‖ ≠ 0 := hr_pos.ne'
  have hB_orth : ∀ p q : Fin 3, bryantMetric.inner x (B p) (B q) = if p = q then 1 else 0 := by
    intro p q
    refine metric_inner_radialMetricBasis bryantMetric ?_ hx hw_ne b hb p q
    ext u v
    rw [tangentBilinearFormToModel_apply]
    exact bryantMetric_inner_ne_zero hx u v
  let eFin : Fin (Module.finrank ℝ BryantSpace) ≃ Fin 3 := finCongr finrank_euclideanSpace_fin
  let B' : Fin (Module.finrank ℝ BryantSpace) → TangentSpace 𝓘(ℝ, BryantSpace) x :=
    fun k => B (eFin k)
  have hB'_orth : ∀ p q : Fin (Module.finrank ℝ BryantSpace),
      bryantMetric.inner x (B' p) (B' q) = if p = q then 1 else 0 := fun p q => by
    dsimp only [B']
    rw [hB_orth]
    simp [eFin.apply_eq_iff_eq]
  have hricci := ricciTensor_eq_orthonormal_trace bryantMetric x (B i) (B j) B' hB'_orth
  rw [hricci]
  have hsum_eq : (∑ k : Fin (Module.finrank ℝ BryantSpace),
      bryantMetric.inner x
        (riemannOp (leviCivitaConnection bryantMetric) x (B' k) (B i) (B j)) (B' k)) =
      ∑ k : Fin 3,
        metricRm04StandardAt bryantMetric x (B k) (B i) (B j) (B k) := by
    have he := Fintype.sum_equiv eFin
      (fun k => bryantMetric.inner x
        (riemannOp (leviCivitaConnection bryantMetric) x (B' k) (B i) (B j)) (B' k))
      (fun k => metricRm04StandardAt bryantMetric x (B k) (B i) (B j) (B k))
      (fun k => by dsimp only [B']; rw [bryantMetric.symm, eq_inner_riem])
    exact he
  rw [hsum_eq]
  have hBi : ∀ p : Fin 3, B p = (tangentSpaceModelContinuousLinearEquiv x).symm
      ((if p = 0 then 1 else ‖x‖ / bryantMetricW ‖x‖) • b p) := fun p =>
    radialMetricBasis_apply bryantMetricW hx hw_ne b p
  have hrm_std := fun p q s t => metricRm04StdAt_radialBilinearField bryantMetric
    (bryantMetric_tangentBilinear_eq hx) bryantMetricWF_spec.1 hx hw_ne
    ((if p = 0 then 1 else ‖x‖ / bryantMetricW ‖x‖) • b p)
    ((if q = 0 then 1 else ‖x‖ / bryantMetricW ‖x‖) • b q)
    ((if s = 0 then 1 else ‖x‖ / bryantMetricW ‖x‖) • b s)
    ((if t = 0 then 1 else ‖x‖ / bryantMetricW ‖x‖) • b t)
  simp_rw [hBi, hrm_std]
  have hbb : ∀ p q : Fin 3, ⟪b p, b q⟫_ℝ = if p = q then 1 else 0 := fun p q => by
    by_cases hpq : p = q
    · subst hpq; simp [b.orthonormal.1 p]
    · simp [hpq, b.orthonormal.2 hpq]
  have hxb : ∀ p : Fin 3, ⟪x, b p⟫_ℝ = if p = 0 then ‖x‖ else 0 := by
    intro p
    by_cases hp : p = 0
    · subst hp
      simp only [ite_true, hb, NormedSpace.normalize, inner_smul_right,
        real_inner_self_eq_norm_sq, mul_comm, sq]
      exact mul_inv_cancel_right₀ hr_ne ‖x‖
    · simp only [hp, ite_false]
      have h0 : ⟪b 0, b p⟫_ℝ = 0 := by rw [hbb 0 p]; simp [Ne.symm hp]
      rw [hb] at h0
      simp only [NormedSpace.normalize, inner_smul_left, RCLike.conj_to_real] at h0
      exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hr_ne)
  simp only [Fin.sum_univ_three, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hbb, hxb]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hw_ne, hr_ne] <;> ring

private lemma bryantMetric_hessFun_normSq {x : BryantSpace} (hx : x ≠ 0)
    (b : OrthonormalBasis (Fin 3) ℝ BryantSpace) (hb : b 0 = NormedSpace.normalize x) :
    let B := radialMetricBasis bryantMetricW hx
      (bryantMetricWF_spec.2.2.2.1 ‖x‖ (norm_pos_iff.mpr hx)).ne' b
    ∀ i j : Fin 3,
      hessFun bryantMetric (fun y : BryantSpace => ‖y‖ ^ 2) x (B i) (B j) =
        if i = j then
          if i = 0 then 2
          else 2 * ‖x‖ * (deriv bryantMetricW ‖x‖ / bryantMetricW ‖x‖)
        else 0 := by
  intro B i j
  let u : BryantSpace → ℝ := fun y => ‖y‖ ^ 2
  have hu_cd : ContDiff ℝ ∞ u := contDiff_id.norm_sq ℝ
  have hu_cmd : ContMDiff 𝓘(ℝ, BryantSpace) 𝓘(ℝ, ℝ) ∞ u := hu_cd.contMDiff
  have hu_der : ∀ y : BryantSpace, HasFDerivAt u ((2 : ℝ) • (innerSL ℝ y)) y := fun y => by
    have h1 := (hasFDerivAt_id y).inner (𝕜 := ℝ) (hasFDerivAt_id y)
    have h2 : (fun t : BryantSpace => ⟪id t, id t⟫_ℝ) = u :=
      funext fun z => real_inner_self_eq_norm_sq z
    rw [h2] at h1
    refine h1.congr_fderiv ?_
    ext z
    simp [two_smul, real_inner_comm]
  have hgrad_eq : ∀ y : BryantSpace,
      gradFun bryantMetric u y = constantModelVectorField ((2 : ℝ) • y) y := by
    intro y
    have hinner : ∀ z : TangentSpace 𝓘(ℝ, BryantSpace) y,
        bryantMetric.inner y (gradFun bryantMetric u y) z =
          bryantMetric.inner y (constantModelVectorField ((2 : ℝ) • y) y) z := by
      intro z
      let zE : BryantSpace := tangentSpaceModelContinuousLinearEquiv y z
      have hdv : mvfderiv 𝓘(ℝ, BryantSpace) u y z = fderiv ℝ u y zE :=
        mvfderiv_model_apply_eq_fderiv z
      have heq1 : bryantMetric.inner y (gradFun bryantMetric u y) z =
          mvfderiv 𝓘(ℝ, BryantSpace) u y z := inner_gradFun bryantMetric u y z
      rw [heq1, hdv, (hu_der y).fderiv]
      simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
      have hconst2 : constantModelVectorField ((2 : ℝ) • y) y =
          (2 : ℝ) • (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, BryantSpace)) y).symm y := by
        dsimp only [constantModelVectorField]
        exact map_smul ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, BryantSpace)) y).symm)
          (2 : ℝ) y
      have hz_eq : z = (tangentSpaceModelContinuousLinearEquiv y).symm zE :=
        ((tangentSpaceModelContinuousLinearEquiv y).symm_apply_apply z).symm
      rw [hconst2, hz_eq, map_smul, smul_apply, smul_eq_mul]
      by_cases hy : y = 0
      · subst hy
        simp only [inner_zero_left, map_zero, zero_apply, mul_zero]
      · have hmet : bryantMetric.inner y ((tangentSpaceModelContinuousLinearEquiv y).symm y)
            ((tangentSpaceModelContinuousLinearEquiv y).symm zE) =
            radialBilinearField bryantMetricW y y zE := bryantMetric_inner_ne_zero hy y zE
        rw [hmet, radialBilinearField_radial]
    by_contra hne
    have hpos := bryantMetric.pos y
      (gradFun bryantMetric u y - constantModelVectorField ((2 : ℝ) • y) y) (sub_ne_zero.mpr hne)
    have hzero : bryantMetric.inner y
        (gradFun bryantMetric u y - constantModelVectorField ((2 : ℝ) • y) y)
        (gradFun bryantMetric u y - constantModelVectorField ((2 : ℝ) • y) y) = 0 := by
      set d := gradFun bryantMetric u y - constantModelVectorField ((2 : ℝ) • y) y
      have h1 : bryantMetric.inner y d (gradFun bryantMetric u y) =
          bryantMetric.inner y d (constantModelVectorField ((2 : ℝ) • y) y) := by
        rw [bryantMetric.symm, hinner d, bryantMetric.symm]
      rw [map_sub, h1, sub_self]
    linarith
  let s : Fin 3 → (∀ y : BryantSpace, TangentSpace 𝓘(ℝ, BryantSpace) y) :=
    fun m => (fun y => 2 * ⟪y, b m⟫_ℝ) • constantModelVectorField (b m)
  have hgrad_sum : gradFun bryantMetric u = s 0 + (s 1 + s 2) := by
    funext y
    rw [hgrad_eq y]
    change ((2 : ℝ) • y : BryantSpace) =
      (2 * ⟪y, b 0⟫_ℝ) • b 0 + ((2 * ⟪y, b 1⟫_ℝ) • b 1 + (2 * ⟪y, b 2⟫_ℝ) • b 2)
    have hrep := b.sum_repr' y
    simp only [Fin.sum_univ_three] at hrep
    conv_lhs => rw [← hrep]
    simp only [real_inner_comm]
    module
  have hcov_univ :=
    (leviCivitaConnection (I := 𝓘(ℝ, BryantSpace)) bryantMetric).isCovariantDerivativeOnUniv
  have hc_cd : ∀ m : Fin 3, ContDiff ℝ ∞ (fun y : BryantSpace => 2 * ⟪y, b m⟫_ℝ) := fun m => by
    have h : (fun y : BryantSpace => 2 * (innerSL ℝ (b m)) y) =
        fun y => 2 * ⟪y, b m⟫_ℝ := funext fun y => by simp [real_inner_comm]
    rw [← h]
    exact contDiff_const.mul (innerSL ℝ (b m)).contDiff
  have hc_md : ∀ m : Fin 3, ContMDiff 𝓘(ℝ, BryantSpace) 𝓘(ℝ, ℝ) ∞
      (fun y : BryantSpace => 2 * ⟪y, b m⟫_ℝ) := fun m => (hc_cd m).contMDiff
  have hm_term : ∀ m : Fin 3, MDifferentiableAt 𝓘(ℝ, BryantSpace)
      (𝓘(ℝ, BryantSpace).prod 𝓘(ℝ, BryantSpace))
      (fun y => (⟨y, s m y⟩ : TangentBundle 𝓘(ℝ, BryantSpace) BryantSpace)) x := fun m => by
    have hcd : ContDiff ℝ ∞ (fun y : BryantSpace => (2 * ⟪y, b m⟫_ℝ) • b m) :=
      (hc_cd m).smul contDiff_const
    have hcmd : ContMDiff 𝓘(ℝ, BryantSpace) (𝓘(ℝ, BryantSpace).prod 𝓘(ℝ, BryantSpace)) ∞
        (fun y : BryantSpace => (⟨y, s m y⟩ :
          TangentBundle 𝓘(ℝ, BryantSpace) BryantSpace)) := by
      have heq : (fun y : BryantSpace => (⟨y, s m y⟩ :
            TangentBundle 𝓘(ℝ, BryantSpace) BryantSpace)) =
          fun y : BryantSpace => (⟨y, (show TangentSpace 𝓘(ℝ, BryantSpace) y from
            (2 * ⟪y, b m⟫_ℝ) • b m)⟩ : TangentBundle 𝓘(ℝ, BryantSpace) BryantSpace) :=
        funext fun _ => rfl
      rw [heq]
      exact contMDiff_vectorSpace_iff_contDiff.mpr hcd
    exact hcmd.mdifferentiableAt (by simp)
  have hm12 : MDifferentiableAt 𝓘(ℝ, BryantSpace)
      (𝓘(ℝ, BryantSpace).prod 𝓘(ℝ, BryantSpace))
      (fun y => (⟨y, (s 1 + s 2) y⟩ :
        TangentBundle 𝓘(ℝ, BryantSpace) BryantSpace)) x := by
    have hcd : ContDiff ℝ ∞ (fun y : BryantSpace =>
        (2 * ⟪y, b 1⟫_ℝ) • b 1 + (2 * ⟪y, b 2⟫_ℝ) • b 2) :=
      ((hc_cd 1).smul contDiff_const).add ((hc_cd 2).smul contDiff_const)
    have hcmd : ContMDiff 𝓘(ℝ, BryantSpace) (𝓘(ℝ, BryantSpace).prod 𝓘(ℝ, BryantSpace)) ∞
        (fun y : BryantSpace => (⟨y, (s 1 + s 2) y⟩ :
          TangentBundle 𝓘(ℝ, BryantSpace) BryantSpace)) := by
      have heq : (fun y : BryantSpace => (⟨y, (s 1 + s 2) y⟩ :
            TangentBundle 𝓘(ℝ, BryantSpace) BryantSpace)) =
          fun y : BryantSpace => (⟨y, (show TangentSpace 𝓘(ℝ, BryantSpace) y from
            (2 * ⟪y, b 1⟫_ℝ) • b 1 + (2 * ⟪y, b 2⟫_ℝ) • b 2)⟩ :
            TangentBundle 𝓘(ℝ, BryantSpace) BryantSpace) :=
        funext fun _ => rfl
      rw [heq]
      exact contMDiff_vectorSpace_iff_contDiff.mpr hcd
    exact hcmd.mdifferentiableAt (by simp)
  have hcov_grad : ∀ v, (leviCivitaConnection bryantMetric (gradFun bryantMetric u) x) v =
      ∑ m : Fin 3, (mvfderiv 𝓘(ℝ, BryantSpace) (fun y => 2 * ⟪y, b m⟫_ℝ) x v •
        constantModelVectorField (b m) x +
        (2 * ⟪x, b m⟫_ℝ) • (leviCivitaConnection bryantMetric
          (constantModelVectorField (b m)) x) v) := by
    intro v
    rw [hgrad_sum, hcov_univ.add (hm_term 0) hm12, add_apply,
      hcov_univ.add (hm_term 1) (hm_term 2), add_apply]
    have hl : ∀ m : Fin 3,
        (leviCivitaConnection bryantMetric (s m) x) v =
          mvfderiv 𝓘(ℝ, BryantSpace) (fun y => 2 * ⟪y, b m⟫_ℝ) x v •
            constantModelVectorField (b m) x +
            (2 * ⟪x, b m⟫_ℝ) • (leviCivitaConnection bryantMetric
              (constantModelVectorField (b m)) x) v := fun m => by
      dsimp only [s]
      rw [hcov_univ.leibniz (mdifferentiableAt_constantModelVectorField (b m) x)
        ((hc_md m).mdifferentiableAt (by simp))]
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
      rw [add_comm]
    simp only [Fin.sum_univ_three, hl, add_assoc]
  rw [hessFun_eq_cov_grad bryantMetric hu_cmd x (B i) (B j), hcov_grad (B i)]
  have hw_pos : 0 < bryantMetricW ‖x‖ := bryantMetricWF_spec.2.2.2.1 ‖x‖ (norm_pos_iff.mpr hx)
  have hw_ne : bryantMetricW ‖x‖ ≠ 0 := hw_pos.ne'
  have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hr_ne : ‖x‖ ≠ 0 := hr_pos.ne'
  have hBi : ∀ p : Fin 3, B p = (tangentSpaceModelContinuousLinearEquiv x).symm
      ((if p = 0 then 1 else ‖x‖ / bryantMetricW ‖x‖) • b p) := fun p =>
    radialMetricBasis_apply bryantMetricW hx hw_ne b p
  have hder_c : ∀ m : Fin 3, mvfderiv 𝓘(ℝ, BryantSpace) (fun y => 2 * ⟪y, b m⟫_ℝ) x (B i) =
      2 * ⟪((if i = 0 then 1 else ‖x‖ / bryantMetricW ‖x‖) • b i), b m⟫_ℝ := fun m => by
    rw [mvfderiv_model_apply_eq_fderiv]
    have hfd : HasFDerivAt (fun y : BryantSpace => 2 * ⟪y, b m⟫_ℝ)
        ((2 : ℝ) • (innerSL ℝ (b m))) x := by
      have h1 : HasFDerivAt (fun y : BryantSpace => ⟪y, b m⟫_ℝ) (innerSL ℝ (b m)) x := by
        simpa [real_inner_comm] using (innerSL ℝ (b m)).hasFDerivAt
      simpa using h1.const_mul 2
    rw [hfd.fderiv, hBi i, ContinuousLinearEquiv.apply_symm_apply]
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_comm]
  have hlc : ∀ m : Fin 3,
      (leviCivitaConnection bryantMetric (constantModelVectorField (b m)) x) (B i) =
        let r := ‖x‖
        let a' := deriv bryantMetricW r
        let α := a' / (bryantMetricW r * r) - 1 / r ^ 2
        let β := (1 - bryantMetricW r * a' / r) / r ^ 2
        let γ := -(2 * α + β) / r ^ 2
        let u_e := (if i = 0 then 1 else r / bryantMetricW r) • b i
        (tangentSpaceModelContinuousLinearEquiv x).symm
          (α • (⟪x, u_e⟫_ℝ • b m + ⟪x, b m⟫_ℝ • u_e) +
            (β * ⟪u_e, b m⟫_ℝ + γ * ⟪x, u_e⟫_ℝ * ⟪x, b m⟫_ℝ) • x) := fun m => by
    have hw_der : HasDerivAt bryantMetricW (deriv bryantMetricW ‖x‖) ‖x‖ :=
      (bryantMetricWF_spec.1.differentiable (by simp) _).hasDerivAt
    have h := leviCivita_const_of_radialBilinearField bryantMetric
      (bryantMetric_tangentBilinear_eq hx) hw_der hx hw_ne
      ((if i = 0 then 1 else ‖x‖ / bryantMetricW ‖x‖) • b i) (b m)
    rw [← hBi i] at h
    exact (tangentSpaceModelContinuousLinearEquiv x).injective (by simpa using h)
  have hmet_symm : ∀ z w : BryantSpace,
      bryantMetric.inner x ((tangentSpaceModelContinuousLinearEquiv x).symm z)
        ((tangentSpaceModelContinuousLinearEquiv x).symm w) =
        radialBilinearField bryantMetricW x z w := fun z w =>
    bryantMetric_inner_ne_zero hx z w
  have hbb : ∀ p q : Fin 3, ⟪b p, b q⟫_ℝ = if p = q then 1 else 0 := fun p q => by
    by_cases hpq : p = q
    · subst hpq; simp [b.orthonormal.1 p]
    · simp [hpq, b.orthonormal.2 hpq]
  have hxb : ∀ p : Fin 3, ⟪x, b p⟫_ℝ = if p = 0 then ‖x‖ else 0 := by
    intro p
    by_cases hp : p = 0
    · subst hp
      simp only [ite_true, hb, NormedSpace.normalize, inner_smul_right,
        real_inner_self_eq_norm_sq, mul_comm, sq]
      exact mul_inv_cancel_right₀ hr_ne ‖x‖
    · simp only [hp, ite_false]
      have h0 : ⟪b 0, b p⟫_ℝ = 0 := by rw [hbb 0 p]; simp [Ne.symm hp]
      rw [hb] at h0
      simp only [NormedSpace.normalize, inner_smul_left, RCLike.conj_to_real] at h0
      exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hr_ne)
  have hr_rad : ∀ z : BryantSpace, radialBilinearField bryantMetricW x x z = ⟪x, z⟫_ℝ := fun z =>
    radialBilinearField_radial bryantMetricW x z
  have hr_rad_r : ∀ z : BryantSpace, radialBilinearField bryantMetricW x z x = ⟪x, z⟫_ℝ := fun z =>
    (radialBilinearField_symm bryantMetricW x z x).trans (hr_rad z)
  have hB_orth : ∀ p q : Fin 3, bryantMetric.inner x (B p) (B q) = if p = q then 1 else 0 := by
    intro p q
    refine metric_inner_radialMetricBasis bryantMetric ?_ hx hw_ne b hb p q
    ext u v
    rw [tangentBilinearFormToModel_apply]
    exact bryantMetric_inner_ne_zero hx u v
  have hr_bb : ∀ p q : Fin 3, radialBilinearField bryantMetricW x (b p) (b q) =
      if p = q then (if p = 0 then 1 else (bryantMetricW ‖x‖ / ‖x‖) ^ 2) else 0 := by
    intro p q
    have h0 : bryantMetric.inner x (B p) (B q) = if p = q then 1 else 0 := hB_orth p q
    rw [hBi p, hBi q, hmet_symm] at h0
    by_cases hp : p = 0
    · subst hp
      simp only [ite_true, one_smul] at h0
      by_cases hq : q = 0
      · subst hq; simpa using h0
      · simp only [hq, Ne.symm hq, ite_false, map_smul, smul_eq_mul] at h0 ⊢
        exact (mul_eq_zero.mp h0).resolve_left (div_ne_zero hr_ne hw_ne)
    · by_cases hq : q = 0
      · subst hq
        rw [radialBilinearField_symm] at h0 ⊢
        simp only [hp, ite_true, ite_false, one_smul, map_smul, smul_eq_mul] at h0
        simpa [Ne.symm hp, hp] using (mul_eq_zero.mp h0).resolve_left (div_ne_zero hr_ne hw_ne)
      · simp only [hp, hq, ite_false, map_smul, smul_apply, smul_eq_mul] at h0
        have hfac_ne : (‖x‖ / bryantMetricW ‖x‖) ≠ 0 := div_ne_zero hr_ne hw_ne
        by_cases hpq : p = q
        · subst hpq
          simp only [ite_true, hp, ite_false] at h0 ⊢
          have hsq : radialBilinearField bryantMetricW x (b p) (b p) =
              ((‖x‖ / bryantMetricW ‖x‖) * (‖x‖ / bryantMetricW ‖x‖))⁻¹ := by
            field_simp [hr_ne, hw_ne] at h0 ⊢
            linarith
          rw [hsq]
          field_simp [hr_ne, hw_ne]
        · simp only [hpq, ite_false] at h0 ⊢
          exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hfac_ne)).resolve_left hfac_ne
  have hxb1 : 2 * ⟪x, b 1⟫_ℝ = 0 := by rw [hxb 1]; norm_num
  have hxb2 : 2 * ⟪x, b 2⟫_ℝ = 0 := by rw [hxb 2]; norm_num
  rw [Fin.sum_univ_three, hxb1, hxb2, zero_smul, add_zero, zero_smul, add_zero,
    hder_c 0, hder_c 1, hder_c 2, hlc 0]
  simp only [constantModelVectorField, ← map_smul, ← map_add]
  rw [hBi j, hmet_symm]
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  simp only [hr_rad, hr_bb, hxb, hbb]
  set r := ‖x‖
  set w := bryantMetricW r
  set w' := deriv bryantMetricW r
  clear_value r w w'
  fin_cases i <;> fin_cases j <;>
    simp [-mul_eq_zero, -add_eq_right, -add_eq_left] <;>
    field_simp [hw_ne, hr_ne] <;>
    ring

private lemma bryantMetric_hessFun_basis {x : BryantSpace} (hx : x ≠ 0)
    (b : OrthonormalBasis (Fin 3) ℝ BryantSpace) (hb : b 0 = NormedSpace.normalize x) :
    let B := radialMetricBasis bryantMetricW hx
      (bryantMetricWF_spec.2.2.2.1 ‖x‖ (norm_pos_iff.mpr hx)).ne' b
    ∀ i j : Fin 3,
      hessFun bryantMetric bryantPotential x (B i) (B j) =
        if i = j then
          if i = 0 then deriv (deriv bryantMetricF) ‖x‖
          else (deriv bryantMetricW ‖x‖ / bryantMetricW ‖x‖) * deriv bryantMetricF ‖x‖
        else 0 := by
  intro B i j
  let r := ‖x‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hx
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hw_pos : 0 < bryantMetricW r := bryantMetricWF_spec.2.2.2.1 r hr_pos
  have hw_ne : bryantMetricW r ≠ 0 := hw_pos.ne'
  have hf_cd_all : ContDiff ℝ ∞ bryantMetricF := bryantMetricWF_spec.2.2.2.2.2.1
  let f : ℝ → ℝ := fun s => bryantMetricF (Real.sqrt s)
  have hf_cd : ContDiffOn ℝ ∞ f (Ioi 0) :=
    hf_cd_all.contDiffOn.comp (contDiffOn_id.sqrt fun _ hs => hs.ne') (mapsTo_univ _ _)
  let u : BryantSpace → ℝ := fun y => ‖y‖ ^ 2
  have hu_cd : ContDiff ℝ ∞ u := contDiff_id.norm_sq ℝ
  have hu_cmd : ContMDiff 𝓘(ℝ, BryantSpace) 𝓘(ℝ, ℝ) ∞ u := hu_cd.contMDiff
  have heq_pot : (bryantPotential : BryantSpace → ℝ) =ᶠ[𝓝 x] fun y => f (u y) := by
    refine Eventually.of_forall fun y => ?_
    change bryantMetricF ‖y‖ = f (u y)
    dsimp only [f, u]
    rw [Real.sqrt_sq (norm_nonneg y)]
  rw [hessFun_congr bryantMetric heq_pot,
    hessFun_comp_of_contDiffOn_local isOpen_Ioi hf_cd hu_cmd x (sq_pos_of_pos hr_pos) (B i) (B j)]
  have hder_f : ∀ s ∈ Ioi (0 : ℝ),
      HasDerivAt f (deriv bryantMetricF (Real.sqrt s) / (2 * Real.sqrt s)) s := by
    intro s hs
    have h1 : HasDerivAt bryantMetricF (deriv bryantMetricF (Real.sqrt s)) (Real.sqrt s) :=
      (hf_cd_all.differentiable (by simp) _).hasDerivAt
    have h2 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt s)) s := by
      simpa [one_div] using Real.hasDerivAt_sqrt hs.ne'
    exact (h1.comp s h2).congr_deriv (by ring)
  have hf1 : deriv f (r ^ 2) = deriv bryantMetricF r / (2 * r) := by
    have h := (hder_f (r ^ 2) (sq_pos_of_pos hr_pos)).deriv
    simpa [Real.sqrt_sq hr_pos.le] using h
  have hf2 : deriv (deriv f) (r ^ 2) =
      deriv (deriv bryantMetricF) r / (4 * r ^ 2) - deriv bryantMetricF r / (4 * r ^ 3) := by
    have heq_f' : deriv f =ᶠ[𝓝 (r ^ 2)]
        fun s => deriv bryantMetricF (Real.sqrt s) / (2 * Real.sqrt s) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds (sq_pos_of_pos hr_pos))
        fun s hs => (hder_f s hs).deriv
    have hf'_diff : HasDerivAt (fun s => deriv bryantMetricF (Real.sqrt s) / (2 * Real.sqrt s))
        (deriv (deriv bryantMetricF) r / (4 * r ^ 2) -
          deriv bryantMetricF r / (4 * r ^ 3)) (r ^ 2) := by
      have hf'cd : DifferentiableAt ℝ (deriv bryantMetricF) r :=
        ((contDiff_infty_iff_deriv.mp hf_cd_all).2.differentiable (by simp) r)
      have hsq : HasDerivAt Real.sqrt (1 / (2 * r)) (r ^ 2) := by
        simpa [one_div, Real.sqrt_sq hr_pos.le] using
          Real.hasDerivAt_sqrt (sq_pos_of_pos hr_pos).ne'
      have hnum : HasDerivAt (fun s => deriv bryantMetricF (Real.sqrt s))
          (deriv (deriv bryantMetricF) r * (1 / (2 * r))) (r ^ 2) :=
        hf'cd.hasDerivAt.comp_of_eq (r ^ 2) hsq (Real.sqrt_sq hr_pos.le).symm
      have hden : HasDerivAt (fun s => 2 * Real.sqrt s) (2 * (1 / (2 * r))) (r ^ 2) :=
        hsq.const_mul 2
      have hdiv := hnum.div hden (by simp [Real.sqrt_sq hr_pos.le, hr_ne])
      refine hdiv.congr_deriv ?_
      rw [Real.sqrt_sq hr_pos.le]
      field_simp [hr_ne]
      ring
    exact (hf'_diff.congr_of_eventuallyEq heq_f').deriv
  have hu_der : HasFDerivAt u ((2 : ℝ) • (innerSL ℝ x)) x := by
    have h1 := (hasFDerivAt_id x).inner (𝕜 := ℝ) (hasFDerivAt_id x)
    have h2 : (fun t : BryantSpace => ⟪id t, id t⟫_ℝ) = u :=
      funext fun z => real_inner_self_eq_norm_sq z
    rw [h2] at h1
    refine h1.congr_fderiv ?_
    ext z
    simp [two_smul, real_inner_comm]
  have hdu : ∀ p : Fin 3,
      mvfderiv 𝓘(ℝ, BryantSpace) u x (B p) = if p = 0 then 2 * r else 0 := by
    intro p
    rw [mvfderiv_model_apply_eq_fderiv, hu_der.fderiv,
      radialMetricBasis_apply bryantMetricW hx hw_ne b p, ContinuousLinearEquiv.apply_symm_apply]
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
    by_cases hp : p = 0
    · subst hp
      simp only [ite_true, one_smul, hb, NormedSpace.normalize, inner_smul_right,
        real_inner_self_eq_norm_sq, mul_comm, sq]
      rw [mul_inv_cancel_right₀ hr_ne ‖x‖]
    · simp only [hp, ite_false, inner_smul_right]
      have h0 : ⟪b 0, b p⟫_ℝ = 0 := b.orthonormal.2 (Ne.symm hp)
      rw [hb] at h0
      simp only [NormedSpace.normalize, inner_smul_left, RCLike.conj_to_real] at h0
      have hxp : ⟪x, b p⟫_ℝ = 0 := (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hr_ne)
      rw [hxp, mul_zero, mul_zero]
  have hhess_u := bryantMetric_hessFun_normSq hx b hb i j
  change deriv (deriv f) (r ^ 2) * mvfderiv 𝓘(ℝ, BryantSpace) u x (B i) *
      mvfderiv 𝓘(ℝ, BryantSpace) u x (B j) +
      deriv f (r ^ 2) * hessFun bryantMetric u x (B i) (B j) = _
  rw [hf1, hf2, hdu i, hdu j, hhess_u]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hr_ne, hw_ne] <;> ring

private lemma bryantMetric_soliton_ne_zero {x : BryantSpace} (hx : x ≠ 0)
    (v w : TangentSpace 𝓘(ℝ, BryantSpace) x) :
    ricciTensor bryantMetric x v w = hessFun bryantMetric bryantPotential x v w := by
  obtain ⟨b, hb⟩ := exists_radial_orthonormalBasis hx
  have hw_pos : 0 < bryantMetricW ‖x‖ := bryantMetricWF_spec.2.2.2.1 ‖x‖ (norm_pos_iff.mpr hx)
  let B := radialMetricBasis bryantMetricW hx hw_pos.ne' b
  have hbasis : ∀ i j : Fin 3,
      ricciTensor bryantMetric x (B i) (B j) =
        hessFun bryantMetric bryantPotential x (B i) (B j) := by
    intro i j
    rw [bryantMetric_ricci_basis hx b hb i j, bryantMetric_hessFun_basis hx b hb i j]
    have hode := bryantMetricWF_spec.2.2.2.2.2.2.2.1 ‖x‖ (norm_pos_iff.mpr hx)
    split_ifs with hij hi0
    · exact hode.1.symm
    · exact hode.2.symm
    · rfl
  have hv := B.sum_repr v
  have hw := B.sum_repr w
  conv_lhs => rw [← hv, ← hw]
  conv_rhs => rw [← hv, ← hw]
  simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact Finset.sum_congr rfl fun j _ => congrArg ((B.repr v) j * ·) (hbasis j i)

private lemma bryantMetric_isSteadySoliton :
    IsSteadyGradientRicciSoliton bryantMetric bryantPotential := by
  refine ⟨bryantMetric_complete, fun x v w => ?_⟩
  by_cases hx : x = 0
  · subst hx
    let e₀ : BryantSpace := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    let vE : BryantSpace := tangentSpaceModelContinuousLinearEquiv 0 v
    let wE : BryantSpace := tangentSpaceModelContinuousLinearEquiv 0 w
    have hlim_ric : Tendsto (fun r : ℝ =>
        ricciTensor bryantMetric (r • e₀) (constantModelVectorField vE (r • e₀))
          (constantModelVectorField wE (r • e₀)))
        (𝓝[>] 0) (𝓝 (ricciTensor bryantMetric 0 v w)) := by
      have hrc := ricciTensor_contMDiff bryantMetric
      have hv' := contMDiff_constantModelVectorField vE
      have hw' := contMDiff_constantModelVectorField wE
      have hcomp := hrc.clm_bundle_apply₂ hv' hw'
      have hcont : Continuous (fun y : BryantSpace =>
          ricciTensor bryantMetric y (constantModelVectorField vE y)
            (constantModelVectorField wE y)) :=
        continuous_iff_continuousAt.mpr fun y =>
          (contMDiffAt_totalSpace.mp (hcomp y)).2.continuousAt
      have h0 : (fun r : ℝ => r • e₀) 0 = (0 : BryantSpace) := zero_smul ℝ e₀
      have h_eq : ricciTensor bryantMetric 0 (constantModelVectorField vE 0)
          (constantModelVectorField wE 0) = ricciTensor bryantMetric 0 v w := by
        simp only [constantModelVectorField, vE, wE,
          ContinuousLinearEquiv.symm_apply_apply]
      rw [← h_eq, ← h0]
      exact (hcont.comp (continuous_id.smul continuous_const)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have hlim_hess : Tendsto (fun r : ℝ =>
        hessFun bryantMetric bryantPotential (r • e₀) (constantModelVectorField vE (r • e₀))
          (constantModelVectorField wE (r • e₀)))
        (𝓝[>] 0) (𝓝 (hessFun bryantMetric bryantPotential 0 v w)) := by
      have hpot : ContMDiff 𝓘(ℝ, BryantSpace) 𝓘(ℝ, ℝ) ∞ (bryantPotential : BryantSpace → ℝ) :=
        bryantPotential.contMDiff
      have hgrad : ∀ y : BryantSpace,
          ContMDiffAt 𝓘(ℝ, BryantSpace) (𝓘(ℝ, BryantSpace).prod 𝓘(ℝ, BryantSpace)) ((0 : ℕ) + 1)
            (fun z => (⟨z, gradFun bryantMetric bryantPotential z⟩ :
              TangentBundle 𝓘(ℝ, BryantSpace) BryantSpace)) y := fun y =>
        (gradFun_contMDiff_total bryantMetric hpot).contMDiffAt.of_le (by simp)
      have hcov : Continuous (fun y : BryantSpace =>
          (⟨y, (leviCivitaConnection bryantMetric) (gradFun bryantMetric bryantPotential) y⟩ :
            Bundle.TotalSpace (BryantSpace →L[ℝ] BryantSpace)
              (fun z => TangentSpace 𝓘(ℝ, BryantSpace) z →L[ℝ]
                TangentSpace 𝓘(ℝ, BryantSpace) z))) :=
        continuous_iff_continuousAt.mpr fun y =>
          (contMDiffAt_covariantDerivative
            (leviCivitaConnection_contMDiffCovariantDerivative bryantMetric) (hgrad y)).continuousAt
      have hV : Continuous (fun y : BryantSpace =>
          (⟨y, (leviCivitaConnection bryantMetric) (gradFun bryantMetric bryantPotential) y
            (constantModelVectorField vE y)⟩ :
            TangentBundle 𝓘(ℝ, BryantSpace) BryantSpace)) :=
        continuous_iff_continuousAt.mpr fun y =>
          hcov.continuousAt.clm_bundle_apply (continuous_constantModelVectorField vE).continuousAt
      have hinner : Continuous (fun y : BryantSpace =>
          bryantMetric.inner y
            ((leviCivitaConnection bryantMetric) (gradFun bryantMetric bryantPotential) y
              (constantModelVectorField vE y)) (constantModelVectorField wE y)) :=
        continuousOn_univ.mp (continuousOn_metric_inner bryantMetric
          hV.continuousOn (continuous_constantModelVectorField wE).continuousOn)
      have hcont : Continuous (fun y : BryantSpace =>
          hessFun bryantMetric bryantPotential y (constantModelVectorField vE y)
            (constantModelVectorField wE y)) :=
        hinner.congr fun y => (hessFun_eq_cov_grad bryantMetric hpot y _ _).symm
      have h0 : (fun r : ℝ => r • e₀) 0 = (0 : BryantSpace) := zero_smul ℝ e₀
      have h_eq : hessFun bryantMetric bryantPotential 0 (constantModelVectorField vE 0)
          (constantModelVectorField wE 0) = hessFun bryantMetric bryantPotential 0 v w := by
        simp only [constantModelVectorField, vE, wE,
          ContinuousLinearEquiv.symm_apply_apply]
      rw [← h_eq, ← h0]
      exact (hcont.comp (continuous_id.smul continuous_const)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have hev : (fun r : ℝ => ricciTensor bryantMetric (r • e₀)
          (constantModelVectorField vE (r • e₀)) (constantModelVectorField wE (r • e₀))) =ᶠ[𝓝[>] 0]
        (fun r : ℝ => hessFun bryantMetric bryantPotential (r • e₀)
          (constantModelVectorField vE (r • e₀)) (constantModelVectorField wE (r • e₀))) := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr_pos : 0 < r := hr
      have hne : r • e₀ ≠ 0 := smul_ne_zero hr_pos.ne' (by intro h; simp [h] at he₀)
      exact bryantMetric_soliton_ne_zero hne _ _
    exact tendsto_nhds_unique hlim_ric (hlim_hess.congr' hev.symm)
  · exact bryantMetric_soliton_ne_zero hx v w

private lemma bryantMetric_posCurv : HasPositiveSectionalCurvature bryantMetric := by
  intro x v w hvw
  rw [sectionalCurvature_eq_metricRm04StandardAt_div]
  have hden := sectionalCurvatureDenominator_pos_of_linearIndependent bryantMetric x v w hvw
  refine div_pos ?_ hden
  obtain ⟨κ, hκ, hW_lim, hK01_lim, hK12_lim⟩ := bryantMetricWF_spec.2.2.2.2.2.2.2.2
  have hw_pos : ∀ r : ℝ, 0 < r → 0 < bryantMetricW r := bryantMetricWF_spec.2.2.2.1
  by_cases hx : x = 0
  · subst hx
    let e₀ : BryantSpace := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    let vE : BryantSpace := tangentSpaceModelContinuousLinearEquiv 0 v
    let wE : BryantSpace := tangentSpaceModelContinuousLinearEquiv 0 w
    have hcont : Continuous (fun r : ℝ =>
        metricRm04StandardAt bryantMetric (r • e₀) (constantModelVectorField vE (r • e₀))
          (constantModelVectorField wE (r • e₀)) (constantModelVectorField wE (r • e₀))
          (constantModelVectorField vE (r • e₀))) :=
      continuous_sectional_contraction bryantMetric (fun r => r • e₀)
        (continuous_id.smul continuous_const)
        (fun r => constantModelVectorField vE (r • e₀))
        (fun r => constantModelVectorField wE (r • e₀))
        ((continuous_constantModelVectorField vE).comp (continuous_id.smul continuous_const))
        ((continuous_constantModelVectorField wE).comp (continuous_id.smul continuous_const))
    have hlim_lhs : Tendsto (fun r : ℝ =>
        metricRm04StandardAt bryantMetric (r • e₀) (constantModelVectorField vE (r • e₀))
          (constantModelVectorField wE (r • e₀)) (constantModelVectorField wE (r • e₀))
          (constantModelVectorField vE (r • e₀)))
        (𝓝[>] 0) (𝓝 (metricRm04StandardAt bryantMetric 0 v w w v)) := by
      have h0 : (fun r : ℝ => r • e₀) 0 = (0 : BryantSpace) := zero_smul ℝ e₀
      have h_eq : metricRm04StandardAt bryantMetric 0 (constantModelVectorField vE 0)
          (constantModelVectorField wE 0) (constantModelVectorField wE 0)
          (constantModelVectorField vE 0) = metricRm04StandardAt bryantMetric 0 v w w v := by
        simp only [constantModelVectorField, vE, wE,
          ContinuousLinearEquiv.symm_apply_apply]
      rw [← h_eq, ← h0]
      exact (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have hkR_lim : Tendsto (fun r : ℝ => -bryantMetricW r * deriv (deriv bryantMetricW) r / r ^ 2)
        (𝓝[>] 0) (𝓝 κ) := by
      have h := (hW_lim.pow 2).mul hK01_lim
      rw [one_pow, one_mul] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hrp : 0 < r := hr
      have hwp : 0 < bryantMetricW r := hw_pos r hrp
      field_simp [hrp.ne', hwp.ne']
    have hkT_lim : Tendsto
        (fun r : ℝ => bryantMetricW r ^ 2 * (1 - deriv bryantMetricW r ^ 2) / r ^ 4)
        (𝓝[>] 0) (𝓝 κ) := by
      have h := (hW_lim.pow 4).mul hK12_lim
      rw [one_pow, one_mul] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hrp : 0 < r := hr
      have hwp : 0 < bryantMetricW r := hw_pos r hrp
      field_simp [hrp.ne', hwp.ne']
    let D_0 := ‖vE‖ ^ 2 * ‖wE‖ ^ 2 - ⟪vE, wE⟫_ℝ ^ 2
    let D_e := ⟪e₀, vE⟫_ℝ ^ 2 * ‖wE‖ ^ 2 + ⟪e₀, wE⟫_ℝ ^ 2 * ‖vE‖ ^ 2 -
      2 * ⟪e₀, vE⟫_ℝ * ⟪e₀, wE⟫_ℝ * ⟪vE, wE⟫_ℝ
    have hlim_rhs : Tendsto (fun r : ℝ =>
        (bryantMetricW r ^ 2 * (1 - deriv bryantMetricW r ^ 2) / r ^ 4) * D_0 +
          (-bryantMetricW r * deriv (deriv bryantMetricW) r / r ^ 2 -
            bryantMetricW r ^ 2 * (1 - deriv bryantMetricW r ^ 2) / r ^ 4) * D_e)
        (𝓝[>] 0) (𝓝 (κ * D_0)) := by
      have h := (hkT_lim.mul (tendsto_const_nhds (x := D_0))).add
        ((hkR_lim.sub hkT_lim).mul (tendsto_const_nhds (x := D_e)))
      simpa [sub_self, zero_mul, add_zero] using h
    have hev : (fun r : ℝ =>
        metricRm04StandardAt bryantMetric (r • e₀) (constantModelVectorField vE (r • e₀))
          (constantModelVectorField wE (r • e₀)) (constantModelVectorField wE (r • e₀))
          (constantModelVectorField vE (r • e₀))) =ᶠ[𝓝[>] 0]
        (fun r : ℝ => (bryantMetricW r ^ 2 * (1 - deriv bryantMetricW r ^ 2) / r ^ 4) * D_0 +
          (-bryantMetricW r * deriv (deriv bryantMetricW) r / r ^ 2 -
            bryantMetricW r ^ 2 * (1 - deriv bryantMetricW r ^ 2) / r ^ 4) * D_e) := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hrp : 0 < r := hr
      have hne : r • e₀ ≠ 0 := smul_ne_zero hrp.ne' (by intro h; simp [h] at he₀)
      have hnorm : ‖r • e₀‖ = r := by rw [norm_smul, Real.norm_of_nonneg hrp.le, he₀, mul_one]
      have hrm := metricRm04StdAt_radialBilinearField bryantMetric
        (bryantMetric_tangentBilinear_eq hne) bryantMetricWF_spec.1 hne
        (by rw [hnorm]; exact (hw_pos r hrp).ne') vE wE wE vE
      rw [hnorm] at hrm
      simp only [constantModelVectorField] at hrm ⊢
      rw [hrm]
      simp only [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      have hvw_eq : ⟪wE, vE⟫_ℝ = ⟪vE, wE⟫_ℝ := real_inner_comm _ _
      dsimp only [D_0, D_e]
      simp only [hvw_eq]
      field_simp [hrp.ne']
      ring
    have heq_val : metricRm04StandardAt bryantMetric 0 v w w v = κ * D_0 :=
      tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' hev.symm)
    rw [heq_val]
    have hD0 : 0 < D_0 := by
      have h0 : sectionalCurvatureDenominator bryantMetric 0 v w = D_0 := by
        dsimp only [sectionalCurvatureDenominator, D_0]
        change bryantMetric.inner 0 vE vE * bryantMetric.inner 0 wE wE -
          bryantMetric.inner 0 vE wE ^ 2 = _
        rw [bryantMetric_inner_zero, bryantMetric_inner_zero, bryantMetric_inner_zero,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      linarith
    exact mul_pos hκ hD0
  · have hrp : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hprops := bryantMetricWF_spec.2.2.2.2.1 ‖x‖ hrp
    exact metricRm04StdAt_radialBilinearField_pos bryantMetric (bryantMetric_tangentBilinear_eq hx)
      bryantMetricWF_spec.1 hx (hw_pos ‖x‖ hrp) hprops.1 hprops.2 v w hden

private lemma bryantMetric_not_flat : ¬ IsFlatMetric bryantMetric := by
  intro hflat
  let e₀ : BryantSpace := EuclideanSpace.single 0 1
  let e₁ : BryantSpace := EuclideanSpace.single 1 1
  let v₀ : TangentSpace 𝓘(ℝ, BryantSpace) (0 : BryantSpace) :=
    (tangentSpaceModelContinuousLinearEquiv (0 : BryantSpace)).symm e₀
  let v₁ : TangentSpace 𝓘(ℝ, BryantSpace) (0 : BryantSpace) :=
    (tangentSpaceModelContinuousLinearEquiv (0 : BryantSpace)).symm e₁
  have hli : LinearIndependent ℝ ![v₀, v₁] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : (∑ j : Fin 2, c j • ![e₀, e₁] j) 0 = 0 := by
      have h := congrArg (tangentSpaceModelContinuousLinearEquiv (0 : BryantSpace)) hc
      simp only [map_zero, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, v₀, v₁] at h
      simpa [Fin.sum_univ_two] using congrArg (fun x : BryantSpace => x 0) h
    have h1 : (∑ j : Fin 2, c j • ![e₀, e₁] j) 1 = 0 := by
      have h := congrArg (tangentSpaceModelContinuousLinearEquiv (0 : BryantSpace)) hc
      simp only [map_zero, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, v₀, v₁] at h
      simpa [Fin.sum_univ_two] using congrArg (fun x : BryantSpace => x 1) h
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e₀, e₁, EuclideanSpace.single] at h0 h1
    simp only [PiLp.single_apply] at h0 h1
    fin_cases i <;> simp_all
  have hpos := bryantMetric_posCurv 0 v₀ v₁ hli
  rw [sectionalCurvature_eq_metricRm04StandardAt_div] at hpos
  have hzero : metricRm04StandardAt bryantMetric 0 v₀ v₁ v₁ v₀ = 0 := by
    change (metricRm04At bryantMetric 0) ![v₀, v₁, v₁, v₀] = 0
    rw [hflat 0]
    simp
  rw [hzero, zero_div] at hpos
  exact lt_irrefl 0 hpos

/-- The concrete `bryantMetric` and `bryantPotential` satisfy `IsBryantSoliton`. -/
theorem isBryantSoliton_bryant : IsBryantSoliton bryantMetric bryantPotential :=
  ⟨bryantMetric_isSteadySoliton, bryantMetric_isRotationallySymmetric,
    bryantPotential_isRotationallySymmetricFunction, bryantMetric_not_flat⟩

/-- Existence of the 3D Bryant steady gradient Ricci soliton (`BryantSolitonExistsStatement`). -/
theorem bryantSoliton_exists : BryantSolitonExistsStatement :=
  ⟨bryantMetric, bryantPotential, isBryantSoliton_bryant⟩

end BryantConstruction

/-! ## Section 4: Uniqueness, positive curvature, and unique scalar curvature tip -/

section BryantUniqueness

open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

private def eStd (i : Fin 3) : BryantSpace := EuclideanSpace.single i 1

private lemma eStd_norm (i : Fin 3) : ‖eStd i‖ = 1 := by
  simp [eStd]

private lemma eStd_ne_zero (i : Fin 3) : eStd i ≠ 0 := by
  intro h
  have := eStd_norm i
  simp [h] at this

private lemma eStd_inner (i j : Fin 3) : ⟪eStd i, eStd j⟫_ℝ = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    simp [eStd_norm i]
  · simp [hij, eStd, EuclideanSpace.single, PiLp.inner_apply, PiLp.single_apply]

private def diagSignLIE (ε : Fin 3 → ℝ) (hε : ∀ i, ε i ^ 2 = 1) :
    BryantSpace ≃ₗᵢ[ℝ] BryantSpace where
  toFun v := (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun i => ε i * v i)
  invFun v := (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun i => ε i * v i)
  left_inv v := by
    ext i
    simp [← mul_assoc, ← sq, hε i]
  right_inv v := by
    ext i
    simp [← mul_assoc, ← sq, hε i]
  map_add' u v := by
    ext i
    simp [mul_add]
  map_smul' c v := by
    ext i
    simp [mul_left_comm]
  norm_map' v := by
    refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (ε i * v i) ^ 2 = (v i) ^ 2
    rw [mul_pow, hε i, one_mul]

private def permLIE (σ : Equiv.Perm (Fin 3)) : BryantSpace ≃ₗᵢ[ℝ] BryantSpace where
  toFun v := (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun i => v (σ.symm i))
  invFun v := (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun i => v (σ i))
  left_inv v := by ext i; simp
  right_inv v := by ext i; simp
  map_add' u v := by ext i; simp
  map_smul' c v := by ext i; simp
  norm_map' v := by
    refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    refine Equiv.sum_comp σ.symm (fun i => v i ^ 2)

private def flip0LIE : BryantSpace ≃ₗᵢ[ℝ] BryantSpace :=
  diagSignLIE ![-1, 1, 1] (fun i => by fin_cases i <;> norm_num)

private def flip1LIE : BryantSpace ≃ₗᵢ[ℝ] BryantSpace :=
  diagSignLIE ![1, -1, 1] (fun i => by fin_cases i <;> norm_num)

private def flip2LIE : BryantSpace ≃ₗᵢ[ℝ] BryantSpace :=
  diagSignLIE ![1, 1, -1] (fun i => by fin_cases i <;> norm_num)

private def swap12LIE : BryantSpace ≃ₗᵢ[ℝ] BryantSpace := permLIE (Equiv.swap 1 2)

private def swap01LIE : BryantSpace ≃ₗᵢ[ℝ] BryantSpace := permLIE (Equiv.swap 0 1)

private lemma flip0LIE_eStd (i : Fin 3) :
    flip0LIE (eStd i) = if i = 0 then -eStd 0 else eStd i := by
  ext k
  fin_cases i <;> fin_cases k <;>
    simp [flip0LIE, diagSignLIE, eStd, EuclideanSpace.single, PiLp.single_apply]

private lemma flip1LIE_eStd (i : Fin 3) :
    flip1LIE (eStd i) = if i = 1 then -eStd 1 else eStd i := by
  ext k
  fin_cases i <;> fin_cases k <;>
    simp [flip1LIE, diagSignLIE, eStd, EuclideanSpace.single, PiLp.single_apply]

private lemma flip2LIE_eStd (i : Fin 3) :
    flip2LIE (eStd i) = if i = 2 then -eStd 2 else eStd i := by
  ext k
  fin_cases i <;> fin_cases k <;>
    simp [flip2LIE, diagSignLIE, eStd, EuclideanSpace.single, PiLp.single_apply]

private lemma swap12LIE_eStd (i : Fin 3) :
    swap12LIE (eStd i) = eStd (Equiv.swap 1 2 i) := by
  ext k
  fin_cases i <;> fin_cases k <;>
    simp [swap12LIE, permLIE, eStd, EuclideanSpace.single, PiLp.single_apply, Equiv.swap_apply_def]

private lemma swap01LIE_eStd (i : Fin 3) :
    swap01LIE (eStd i) = eStd (Equiv.swap 0 1 i) := by
  ext k
  fin_cases i <;> fin_cases k <;>
    simp [swap01LIE, permLIE, eStd, EuclideanSpace.single, PiLp.single_apply, Equiv.swap_apply_def]

private lemma bryant_decompose_eStd (v : BryantSpace) :
    v = ⟪eStd 0, v⟫_ℝ • eStd 0 + ⟪eStd 1, v⟫_ℝ • eStd 1 + ⟪eStd 2, v⟫_ℝ • eStd 2 := by
  have h0 : ⟪eStd 0, v⟫_ℝ = v.ofLp 0 := by
    simp [eStd, EuclideanSpace.single, PiLp.inner_apply, PiLp.single_apply]
  have h1 : ⟪eStd 1, v⟫_ℝ = v.ofLp 1 := by
    simp [eStd, EuclideanSpace.single, PiLp.inner_apply, PiLp.single_apply]
  have h2 : ⟪eStd 2, v⟫_ℝ = v.ofLp 2 := by
    simp [eStd, EuclideanSpace.single, PiLp.inner_apply, PiLp.single_apply]
  rw [h0, h1, h2]
  ext k
  fin_cases k <;> simp [eStd, EuclideanSpace.single]

private def radialAlpha (h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace) (r : ℝ) : ℝ :=
  h.inner (r • eStd 0) (eStd 0) (eStd 0)

private def radialBeta (h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace) (r : ℝ) : ℝ :=
  h.inner (r • eStd 0) (eStd 1) (eStd 1)

private def radialPot (f : C^∞⟮𝓘(ℝ, BryantSpace), BryantSpace; ℝ⟯) (r : ℝ) : ℝ :=
  f (r • eStd 0)

private lemma radialAxis_contDiff (h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace)
    (u v : BryantSpace) :
    ContDiff ℝ ∞ (fun r : ℝ =>
      h.inner (r • eStd 0) (u : TangentSpace 𝓘(ℝ, BryantSpace) (r • eStd 0))
        (v : TangentSpace 𝓘(ℝ, BryantSpace) (r • eStd 0))) := by
  let su : Cₛ^∞⟮𝓘(ℝ, BryantSpace); BryantSpace, TangentSpace 𝓘(ℝ, BryantSpace)⟯ :=
    ⟨fun y => constantModelVectorField u y, contMDiff_constantModelVectorField u⟩
  let sv : Cₛ^∞⟮𝓘(ℝ, BryantSpace); BryantSpace, TangentSpace 𝓘(ℝ, BryantSpace)⟯ :=
    ⟨fun y => constantModelVectorField v y, contMDiff_constantModelVectorField v⟩
  have hm := contMDiff_metric_inner (I := 𝓘(ℝ, BryantSpace)) h su sv
  have hline : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, BryantSpace) ∞ (fun r : ℝ => r • eStd 0) :=
    (contDiff_id.smul contDiff_const).contMDiff
  exact contMDiff_iff_contDiff.mp (hm.comp hline)

private lemma radialAlpha_contDiff (h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace) :
    ContDiff ℝ ∞ (radialAlpha h) :=
  radialAxis_contDiff h (eStd 0) (eStd 0)

private lemma radialBeta_contDiff (h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace) :
    ContDiff ℝ ∞ (radialBeta h) :=
  radialAxis_contDiff h (eStd 1) (eStd 1)

private lemma radialPot_contDiff (f : C^∞⟮𝓘(ℝ, BryantSpace), BryantSpace; ℝ⟯) :
    ContDiff ℝ ∞ (radialPot f) := by
  have hline : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, BryantSpace) ∞ (fun r : ℝ => r • eStd 0) :=
    (contDiff_id.smul contDiff_const).contMDiff
  exact contMDiff_iff_contDiff.mp (f.contMDiff.comp hline)

private lemma radialAlpha_pos (h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace)
    (r : ℝ) : 0 < radialAlpha h r :=
  h.pos (r • eStd 0) (eStd 0) (eStd_ne_zero 0)

private lemma radialBeta_pos (h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace)
    (r : ℝ) : 0 < radialBeta h r :=
  h.pos (r • eStd 0) (eStd 1) (eStd_ne_zero 1)

private lemma radialAlpha_even {h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace}
    (hsym : IsRotationallySymmetric h) (r : ℝ) : radialAlpha h (-r) = radialAlpha h r := by
  have hx : flip0LIE (r • eStd 0) = (-r) • eStd 0 := by
    rw [map_smul, flip0LIE_eStd 0]; simp [smul_neg, neg_smul]
  have hv : flip0LIE (eStd 0) = -eStd 0 := by simp [flip0LIE_eStd 0]
  have h1 := hsym flip0LIE (r • eStd 0) (eStd 0) (eStd 0)
  rw [hx, hv] at h1
  have hneg : h.inner ((-r) • eStd 0)
      ((tangentSpaceModelContinuousLinearEquiv ((-r) • eStd 0)).symm (-eStd 0))
      ((tangentSpaceModelContinuousLinearEquiv ((-r) • eStd 0)).symm (-eStd 0)) =
      h.inner ((-r) • eStd 0)
        ((tangentSpaceModelContinuousLinearEquiv ((-r) • eStd 0)).symm (eStd 0))
        ((tangentSpaceModelContinuousLinearEquiv ((-r) • eStd 0)).symm (eStd 0)) := by
    simp only [map_neg, neg_apply, neg_neg]
  have h1' : h.inner ((-r) • eStd 0)
      ((tangentSpaceModelContinuousLinearEquiv ((-r) • eStd 0)).symm (-eStd 0))
      ((tangentSpaceModelContinuousLinearEquiv ((-r) • eStd 0)).symm (-eStd 0)) =
      radialAlpha h r := h1
  exact hneg.symm.trans h1'

private lemma radialBeta_even {h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace}
    (hsym : IsRotationallySymmetric h) (r : ℝ) : radialBeta h (-r) = radialBeta h r := by
  have hx : flip0LIE (r • eStd 0) = (-r) • eStd 0 := by
    rw [map_smul, flip0LIE_eStd 0]; simp [smul_neg, neg_smul]
  have hv : flip0LIE (eStd 1) = eStd 1 := by simp [flip0LIE_eStd 1]
  have h1 := hsym flip0LIE (r • eStd 0) (eStd 1) (eStd 1)
  rw [hx, hv] at h1
  exact h1

private lemma radialPot_even {f : C^∞⟮𝓘(ℝ, BryantSpace), BryantSpace; ℝ⟯}
    (hfsym : IsRotationallySymmetricFunction f) (r : ℝ) : radialPot f (-r) = radialPot f r := by
  have hx : flip0LIE (r • eStd 0) = (-r) • eStd 0 := by
    rw [map_smul, flip0LIE_eStd 0]; simp [smul_neg, neg_smul]
  simpa [radialPot, hx] using hfsym flip0LIE (r • eStd 0)

private lemma radialAlpha_zero_eq_radialBeta_zero
    {h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace}
    (hsym : IsRotationallySymmetric h) : radialAlpha h 0 = radialBeta h 0 := by
  have h1 := hsym swap01LIE (0 : BryantSpace) (eStd 0) (eStd 0)
  have he : swap01LIE (eStd 0) = eStd 1 := by simp [swap01LIE_eStd 0]
  rw [map_zero, he] at h1
  have h0 : (0 : ℝ) • eStd 0 = 0 := zero_smul ℝ (eStd 0)
  rw [radialAlpha, radialBeta, h0]
  exact h1.symm

private lemma radial_inner_axis {h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace}
    (hsym : IsRotationallySymmetric h) (r : ℝ) (u v : BryantSpace) :
    h.inner (r • eStd 0) u v =
      (radialAlpha h r - radialBeta h r) * ⟪eStd 0, u⟫_ℝ * ⟪eStd 0, v⟫_ℝ +
        radialBeta h r * ⟪u, v⟫_ℝ := by
  let x0 : BryantSpace := r • eStd 0
  let φ := (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, BryantSpace)) x0).symm
  have h01 : h.inner x0 (φ (eStd 0)) (φ (eStd 1)) = 0 := by
    have hs := hsym flip1LIE x0 (eStd 0) (eStd 1)
    have hx : flip1LIE x0 = x0 := by dsimp [x0]; rw [map_smul, flip1LIE_eStd 0]; simp
    have hv0 : flip1LIE (eStd 0) = eStd 0 := by simp [flip1LIE_eStd 0]
    have hv1 : flip1LIE (eStd 1) = -eStd 1 := by simp [flip1LIE_eStd 1]
    rw [hx, hv0, hv1] at hs
    have hs' : h.inner x0 (φ (eStd 0)) (φ (-eStd 1)) = h.inner x0 (φ (eStd 0)) (φ (eStd 1)) := hs
    rw [map_neg, map_neg] at hs'
    linarith
  have h02 : h.inner x0 (φ (eStd 0)) (φ (eStd 2)) = 0 := by
    have hs := hsym flip2LIE x0 (eStd 0) (eStd 2)
    have hx : flip2LIE x0 = x0 := by dsimp [x0]; rw [map_smul, flip2LIE_eStd 0]; simp
    have hv0 : flip2LIE (eStd 0) = eStd 0 := by simp [flip2LIE_eStd 0]
    have hv2 : flip2LIE (eStd 2) = -eStd 2 := by simp [flip2LIE_eStd 2]
    rw [hx, hv0, hv2] at hs
    have hs' : h.inner x0 (φ (eStd 0)) (φ (-eStd 2)) = h.inner x0 (φ (eStd 0)) (φ (eStd 2)) := hs
    rw [map_neg, map_neg] at hs'
    linarith
  have h12 : h.inner x0 (φ (eStd 1)) (φ (eStd 2)) = 0 := by
    have hs := hsym flip1LIE x0 (eStd 1) (eStd 2)
    have hx : flip1LIE x0 = x0 := by dsimp [x0]; rw [map_smul, flip1LIE_eStd 0]; simp
    have hv1 : flip1LIE (eStd 1) = -eStd 1 := by simp [flip1LIE_eStd 1]
    have hv2 : flip1LIE (eStd 2) = eStd 2 := by simp [flip1LIE_eStd 2]
    rw [hx, hv1, hv2] at hs
    have hs' : h.inner x0 (φ (-eStd 1)) (φ (eStd 2)) = h.inner x0 (φ (eStd 1)) (φ (eStd 2)) := hs
    rw [map_neg, map_neg, neg_apply] at hs'
    linarith
  have h22 : h.inner x0 (φ (eStd 2)) (φ (eStd 2)) = radialBeta h r := by
    have hs := hsym swap12LIE x0 (eStd 1) (eStd 1)
    have hx : swap12LIE x0 = x0 := by
      dsimp [x0]; rw [map_smul]; congr 1
      rw [swap12LIE_eStd 0, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    have hv1 : swap12LIE (eStd 1) = eStd 2 := by simp [swap12LIE_eStd 1]
    rw [hx, hv1] at hs
    exact hs
  have h10 : h.inner x0 (φ (eStd 1)) (φ (eStd 0)) = 0 := (h.symm _ _ _).trans h01
  have h20 : h.inner x0 (φ (eStd 2)) (φ (eStd 0)) = 0 := (h.symm _ _ _).trans h02
  have h21 : h.inner x0 (φ (eStd 2)) (φ (eStd 1)) = 0 := (h.symm _ _ _).trans h12
  have hu := bryant_decompose_eStd u
  have hv := bryant_decompose_eStd v
  have hdot : ⟪u, v⟫_ℝ =
      ⟪eStd 0, u⟫_ℝ * ⟪eStd 0, v⟫_ℝ + ⟪eStd 1, u⟫_ℝ * ⟪eStd 1, v⟫_ℝ +
        ⟪eStd 2, u⟫_ℝ * ⟪eStd 2, v⟫_ℝ := by
    conv_lhs => rw [hu, hv]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, eStd_inner, Fin.isValue]
    norm_num
    ring
  have heq_lhs : h.inner (r • eStd 0) u v = h.inner x0 (φ u) (φ v) := rfl
  rw [heq_lhs]
  conv_lhs =>
    rw [hu, hv]
    simp only [map_add, map_smul]
  simp only [add_apply, smul_apply, smul_eq_mul]
  have h00 : h.inner x0 (φ (eStd 0)) (φ (eStd 0)) = radialAlpha h r := rfl
  have h11 : h.inner x0 (φ (eStd 1)) (φ (eStd 1)) = radialBeta h r := rfl
  rw [h00, h11, h01, h02, h10, h12, h20, h21, h22, hdot]
  ring

private lemma radial_inner_eq_zero {h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace}
    (hsym : IsRotationallySymmetric h) (u v : BryantSpace) :
    h.inner 0 u v = radialAlpha h 0 * ⟪u, v⟫_ℝ := by
  have h1 := radial_inner_axis hsym 0 u v
  rw [zero_smul] at h1
  rw [h1, radialAlpha_zero_eq_radialBeta_zero hsym, sub_self, zero_mul, zero_mul, zero_add]

private lemma radial_inner_eq_ne_zero {h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace}
    (hsym : IsRotationallySymmetric h) {x : BryantSpace} (hx : x ≠ 0) (u v : BryantSpace) :
    h.inner x u v =
      (radialAlpha h ‖x‖ - radialBeta h ‖x‖) *
        ⟪NormedSpace.normalize x, u⟫_ℝ * ⟪NormedSpace.normalize x, v⟫_ℝ +
        radialBeta h ‖x‖ * ⟪u, v⟫_ℝ := by
  obtain ⟨b, hb⟩ := exists_radial_orthonormalBasis hx
  let A : BryantSpace ≃ₗᵢ[ℝ] BryantSpace := b.repr.symm
  have hAe0 : A (eStd 0) = NormedSpace.normalize x := by
    change b.repr.symm (EuclideanSpace.single 0 1) = NormedSpace.normalize x
    rw [b.repr_symm_single, hb]
  have hAx : A (‖x‖ • eStd 0) = x := by
    rw [map_smul, hAe0, NormedSpace.norm_smul_normalize]
  have hs := hsym A (‖x‖ • eStd 0) (A.symm u) (A.symm v)
  rw [hAx, A.apply_symm_apply, A.apply_symm_apply] at hs
  have hax := radial_inner_axis hsym ‖x‖ (A.symm u) (A.symm v)
  have h1 : h.inner x u v = h.inner (‖x‖ • eStd 0) (A.symm u) (A.symm v) := hs
  rw [h1, hax]
  have hiu : ⟪eStd 0, A.symm u⟫_ℝ = ⟪NormedSpace.normalize x, u⟫_ℝ := by
    simpa [hAe0] using (A.inner_map_map (eStd 0) (A.symm u)).symm
  have hiv : ⟪eStd 0, A.symm v⟫_ℝ = ⟪NormedSpace.normalize x, v⟫_ℝ := by
    simpa [hAe0] using (A.inner_map_map (eStd 0) (A.symm v)).symm
  have huv : ⟪A.symm u, A.symm v⟫_ℝ = ⟪u, v⟫_ℝ := A.symm.inner_map_map u v
  rw [hiu, hiv, huv]

private lemma radialPot_eq {f : C^∞⟮𝓘(ℝ, BryantSpace), BryantSpace; ℝ⟯}
    (hfsym : IsRotationallySymmetricFunction f) (x : BryantSpace) :
    f x = radialPot f ‖x‖ := by
  by_cases hx : x = 0
  · subst hx; simp [radialPot]
  · obtain ⟨b, hb⟩ := exists_radial_orthonormalBasis hx
    let A : BryantSpace ≃ₗᵢ[ℝ] BryantSpace := b.repr.symm
    have hAe0 : A (eStd 0) = NormedSpace.normalize x := by
      change b.repr.symm (EuclideanSpace.single 0 1) = NormedSpace.normalize x
      rw [b.repr_symm_single, hb]
    have hAx : A (‖x‖ • eStd 0) = x := by
      rw [map_smul, hAe0, NormedSpace.norm_smul_normalize]
    have h1 := hfsym A (‖x‖ • eStd 0)
    rw [hAx] at h1
    exact h1

private def radialArclength (h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace)
    (r : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..r, Real.sqrt (radialAlpha h u)

private lemma radialArclength_contDiff (h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace) :
    ContDiff ℝ ∞ (radialArclength h) := by
  have hsq : ContDiff ℝ ∞ (fun u : ℝ => Real.sqrt (radialAlpha h u)) :=
    (radialAlpha_contDiff h).sqrt (fun u => (radialAlpha_pos h u).ne')
  exact contDiff_intervalIntegral_right hsq

private lemma radialArclength_zero (h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace) :
    radialArclength h 0 = 0 := by
  simp [radialArclength]

private lemma radialArclength_odd {h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace}
    (hsym : IsRotationallySymmetric h) (r : ℝ) :
    radialArclength h (-r) = -radialArclength h r := by
  unfold radialArclength
  have hc := intervalIntegral.integral_comp_neg (fun u => Real.sqrt (radialAlpha h u))
    (a := (0 : ℝ)) (b := r)
  simp only [radialAlpha_even hsym, neg_zero] at hc
  rw [intervalIntegral.integral_symm, ← hc]

private lemma radialArclength_hasDerivAt
    (h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace) (r : ℝ) :
    HasDerivAt (radialArclength h) (Real.sqrt (radialAlpha h r)) r := by
  have hcont : Continuous (fun u : ℝ => Real.sqrt (radialAlpha h u)) :=
    ((radialAlpha_contDiff h).continuous.sqrt)
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 r) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt

private lemma radialArclength_strictMono
    (h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace) :
    StrictMono (radialArclength h) :=
  strictMono_of_deriv_pos fun r => by
    rw [(radialArclength_hasDerivAt h r).deriv]
    exact Real.sqrt_pos.mpr (radialAlpha_pos h r)

private lemma radialArclength_tendsto_top
    {h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace}
    (hc : RiemannianMetricComplete h) :
    Tendsto (radialArclength h) atTop atTop := by
  by_contra hnt
  have hmono : Monotone (radialArclength h) := (radialArclength_strictMono h).monotone
  have hbd : ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℝ, 0 ≤ r → radialArclength h r ≤ B := by
    by_contra hnb
    push Not at hnb
    rw [tendsto_atTop_atTop] at hnt
    apply hnt
    intro B
    obtain ⟨r, _, hrB⟩ := hnb (max B 0) (le_max_right B 0)
    refine ⟨r, fun s hrs => ?_⟩
    exact ((le_max_left B 0).trans hrB.le).trans (hmono hrs)
  obtain ⟨B, _, hB⟩ := hbd
  have hcomp : IsCompact { y : BryantSpace | riemannianEDistOf h 0 y ≤ ENNReal.ofReal B } :=
    RiemannianMetricComplete.closedEBall_isCompact hc 0 B
  have hdist : ∀ n : ℕ, riemannianEDistOf h 0 ((n : ℝ) • eStd 0) ≤ ENNReal.ofReal B := by
    intro n
    have hle := riemannianEDistOf_le_of_speed_le_mul_deriv h (c := fun s : ℝ => s • eStd 0)
      (φ := radialArclength h) (a := (0 : ℝ)) (b := (n : ℝ)) (K := 1)
      zero_le_one (Nat.cast_nonneg n)
      (((contDiff_id.smul contDiff_const).contMDiff).contMDiffOn)
      ((radialArclength_contDiff h).contDiffOn.of_le (by decide))
      ((radialArclength_strictMono h).strictMonoOn _)
      (fun s _ => by
        rw [(radialArclength_hasDerivAt h s).deriv]
        exact Real.sqrt_pos.mpr (radialAlpha_pos h s))
      (fun s _ => by
        have hfd : HasFDerivAt (fun t : ℝ => t • eStd 0)
            (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (eStd 0)) s :=
          (hasFDerivAt_id s).smul_const (eStd 0)
        have happ : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, BryantSpace) (fun t : ℝ => t • eStd 0) s (1 : ℝ) =
            (eStd 0 : TangentSpace 𝓘(ℝ, BryantSpace) (s • eStd 0)) := by
          rw [mfderiv_eq_fderiv]
          change (fderiv ℝ (fun t : ℝ => t • eStd 0) s : ℝ →L[ℝ] BryantSpace) 1 = eStd 0
          rw [hfd.fderiv]
          simp
        change Real.sqrt (h.inner (s • eStd 0)
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, BryantSpace) (fun t : ℝ => t • eStd 0) s (1 : ℝ))
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, BryantSpace) (fun t : ℝ => t • eStd 0) s (1 : ℝ))) ≤
          1 * deriv (radialArclength h) s
        rw [happ, one_mul, (radialArclength_hasDerivAt h s).deriv]
        exact le_rfl)
    rw [zero_smul] at hle
    rw [one_mul, radialArclength_zero, sub_zero] at hle
    exact hle.trans (ENNReal.ofReal_le_ofReal (hB n (Nat.cast_nonneg n)))
  obtain ⟨C, hC⟩ := hcomp.isBounded.exists_norm_le
  obtain ⟨N, hN⟩ := exists_nat_gt C
  have hmem : (N : ℝ) • eStd 0 ∈
      { y : BryantSpace | riemannianEDistOf h 0 y ≤ ENNReal.ofReal B } := hdist N
  have hnorm := hC ((N : ℝ) • eStd 0) hmem
  rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg N), eStd_norm, mul_one] at hnorm
  linarith

private lemma radialArclength_tendsto_bot
    {h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace}
    (hsym : IsRotationallySymmetric h) (hc : RiemannianMetricComplete h) :
    Tendsto (radialArclength h) atBot atBot := by
  have ht := tendsto_neg_atTop_atBot.comp
    ((radialArclength_tendsto_top hc).comp tendsto_neg_atBot_atTop)
  refine ht.congr fun r => ?_
  change -(radialArclength h (-r)) = radialArclength h r
  rw [radialArclength_odd hsym r, neg_neg]

private lemma oddDivId_at_zero {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hw0 : w 0 = 0) :
    oddDivId w 0 = deriv w 0 := by
  have hmul : (fun r : ℝ => r * oddDivId w r) = w :=
    funext (mul_oddDivId_eq hw hw0)
  have h1 : HasDerivAt (fun r : ℝ => r * oddDivId w r)
      (1 * oddDivId w 0 + 0 * deriv (oddDivId w) 0) 0 :=
    (hasDerivAt_id 0).mul ((oddDivId_contDiff hw).differentiable (by simp) 0).hasDerivAt
  rw [hmul, one_mul, zero_mul, add_zero] at h1
  exact h1.deriv.symm

private def radialArclengthHomeo {h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace}
    (hsym : IsRotationallySymmetric h) (hc : RiemannianMetricComplete h) : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective (radialArclength h) (radialArclength_strictMono h)
    ((radialArclength_contDiff h).continuous.surjective
      (radialArclength_tendsto_top hc) (radialArclength_tendsto_bot hsym hc))).toHomeomorph

private lemma radialArclengthHomeo_apply
    {h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace}
    (hsym : IsRotationallySymmetric h) (hc : RiemannianMetricComplete h) (r : ℝ) :
    radialArclengthHomeo hsym hc r = radialArclength h r := rfl

private lemma radialArclengthHomeo_symm_contDiff
    {h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace}
    (hsym : IsRotationallySymmetric h) (hc : RiemannianMetricComplete h) :
    ContDiff ℝ ∞ (radialArclengthHomeo hsym hc).symm :=
  (radialArclengthHomeo hsym hc).contDiff_symm_deriv
    (fun r => (Real.sqrt_pos.mpr (radialAlpha_pos h r)).ne')
    (fun r => radialArclength_hasDerivAt h r)
    (radialArclength_contDiff h)

private lemma radialArclengthHomeo_symm_odd
    {h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace}
    (hsym : IsRotationallySymmetric h) (hc : RiemannianMetricComplete h) (s : ℝ) :
    (radialArclengthHomeo hsym hc).symm (-s) = -(radialArclengthHomeo hsym hc).symm s := by
  apply (radialArclengthHomeo hsym hc).injective
  rw [Homeomorph.apply_symm_apply, radialArclengthHomeo_apply, radialArclength_odd hsym,
    ← radialArclengthHomeo_apply hsym hc, Homeomorph.apply_symm_apply]

private lemma radialArclengthHomeo_symm_zero
    {h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace}
    (hsym : IsRotationallySymmetric h) (hc : RiemannianMetricComplete h) :
    (radialArclengthHomeo hsym hc).symm 0 = 0 := by
  apply (radialArclengthHomeo hsym hc).injective
  rw [Homeomorph.apply_symm_apply, radialArclengthHomeo_apply, radialArclength_zero]

private lemma radialArclengthHomeo_symm_pos
    {h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace}
    (hsym : IsRotationallySymmetric h) (hc : RiemannianMetricComplete h) {s : ℝ} (hs : 0 < s) :
    0 < (radialArclengthHomeo hsym hc).symm s := by
  by_contra hle
  push Not at hle
  have h1 := (radialArclength_strictMono h).monotone hle
  rw [radialArclength_zero, ← radialArclengthHomeo_apply hsym hc, Homeomorph.apply_symm_apply] at h1
  linarith

private lemma radialArclengthHomeo_symm_hasDerivAt
    {h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace}
    (hsym : IsRotationallySymmetric h) (hc : RiemannianMetricComplete h) (s : ℝ) :
    HasDerivAt (radialArclengthHomeo hsym hc).symm
      ((Real.sqrt (radialAlpha h ((radialArclengthHomeo hsym hc).symm s)))⁻¹) s := by
  have hf := radialArclength_hasDerivAt h ((radialArclengthHomeo hsym hc).symm s)
  have hg := (radialArclengthHomeo hsym hc).symm.continuous.continuousAt (x := s)
  have hinv : ∀ t : ℝ, radialArclength h ((radialArclengthHomeo hsym hc).symm t) = t :=
    fun t => (radialArclengthHomeo hsym hc).apply_symm_apply t
  exact HasDerivAt.of_local_left_inverse hg hf
    (Real.sqrt_pos.mpr (radialAlpha_pos h _)).ne' (Eventually.of_forall hinv)

private def radialOddMap (g : ℝ → ℝ) (y : BryantSpace) : BryantSpace :=
  oddDivId g ‖y‖ • y

private lemma radialOddMap_contDiff {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hodd : ∀ r, g (-r) = -g r) : ContDiff ℝ ∞ (radialOddMap g) :=
  (contDiff_norm_comp_of_even (oddDivId_contDiff hg) (oddDivId_even hg hodd)).smul contDiff_id

private lemma radialOddMap_zero (g : ℝ → ℝ) : radialOddMap g 0 = 0 := by
  simp [radialOddMap]

private lemma radialOddMap_ne_zero {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg0 : g 0 = 0)
    {y : BryantSpace} (hy : y ≠ 0) :
    radialOddMap g y = (g ‖y‖ / ‖y‖) • y := by
  dsimp only [radialOddMap]
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  congr 1
  have h := mul_oddDivId_eq hg hg0 ‖y‖
  field_simp [hn] at h ⊢
  linarith

private lemma radialOddMap_norm_pos {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg0 : g 0 = 0)
    (hpos : ∀ r, 0 < r → 0 < g r) {y : BryantSpace} (hy : y ≠ 0) :
    ‖radialOddMap g y‖ = g ‖y‖ := by
  have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hgpos : 0 < g ‖y‖ := hpos ‖y‖ hr
  rw [radialOddMap_ne_zero hg hg0 hy, norm_smul, Real.norm_of_nonneg (div_pos hgpos hr).le,
    div_mul_cancel₀ _ hr.ne']

private lemma radialOddMap_comp {g₁ g₂ : ℝ → ℝ} (hg₁ : ContDiff ℝ ∞ g₁) (hg₁0 : g₁ 0 = 0)
    (hpos₁ : ∀ r, 0 < r → 0 < g₁ r) (hg₂ : ContDiff ℝ ∞ g₂) (hg₂0 : g₂ 0 = 0)
    (hcomp : ∀ r, g₂ (g₁ r) = r) (y : BryantSpace) :
    radialOddMap g₂ (radialOddMap g₁ y) = y := by
  by_cases hy : y = 0
  · subst hy; simp [radialOddMap_zero]
  · have hy1 : radialOddMap g₁ y ≠ 0 := by
      rw [← norm_ne_zero_iff, radialOddMap_norm_pos hg₁ hg₁0 hpos₁ hy]
      exact (hpos₁ ‖y‖ (norm_pos_iff.mpr hy)).ne'
    have hnorm : ‖radialOddMap g₁ y‖ = g₁ ‖y‖ := radialOddMap_norm_pos hg₁ hg₁0 hpos₁ hy
    rw [radialOddMap_ne_zero hg₂ hg₂0 hy1, hnorm,
      radialOddMap_ne_zero hg₁ hg₁0 hy, hcomp, smul_smul]
    have hg1_ne : g₁ ‖y‖ ≠ 0 := (hpos₁ ‖y‖ (norm_pos_iff.mpr hy)).ne'
    have hy_ne : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    rw [div_mul_div_cancel₀ hg1_ne, div_self hy_ne, one_smul]

private def radialHomeoDiffeo (ρHomeo : ℝ ≃ₜ ℝ) (hρ_cd : ContDiff ℝ ∞ ρHomeo)
    (hρ_zero : ρHomeo 0 = 0) (hρ_odd : ∀ r, ρHomeo (-r) = -ρHomeo r)
    (hρ_pos : ∀ r, 0 < r → 0 < ρHomeo r)
    (hτ_cd : ContDiff ℝ ∞ ρHomeo.symm)
    (hτ_zero : ρHomeo.symm 0 = 0) (hτ_odd : ∀ s, ρHomeo.symm (-s) = -ρHomeo.symm s)
    (hτ_pos : ∀ s, 0 < s → 0 < ρHomeo.symm s) :
    Diffeomorph 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace) BryantSpace BryantSpace ∞ where
  toFun := radialOddMap ρHomeo.symm
  invFun := radialOddMap ρHomeo
  left_inv y := radialOddMap_comp hτ_cd hτ_zero hτ_pos hρ_cd hρ_zero
    (fun r => ρHomeo.apply_symm_apply r) y
  right_inv x := radialOddMap_comp hρ_cd hρ_zero hρ_pos hτ_cd hτ_zero
    (fun r => ρHomeo.symm_apply_apply r) x
  contMDiff_toFun := (radialOddMap_contDiff hτ_cd hτ_odd).contMDiff
  contMDiff_invFun := (radialOddMap_contDiff hρ_cd hρ_odd).contMDiff

private lemma hasFDerivAt_radialOddMap_zero {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hodd : ∀ r, g (-r) = -g r) (hg0 : g 0 = 0) :
    HasFDerivAt (radialOddMap g) (deriv g 0 • ContinuousLinearMap.id ℝ BryantSpace) 0 := by
  have hscalar : ContDiff ℝ ∞ (fun y : BryantSpace => oddDivId g ‖y‖) :=
    contDiff_norm_comp_of_even (oddDivId_contDiff hg) (oddDivId_even hg hodd)
  have h1 : HasFDerivAt (fun y : BryantSpace => oddDivId g ‖y‖)
      (fderiv ℝ (fun y : BryantSpace => oddDivId g ‖y‖) 0) 0 :=
    (hscalar.differentiable (by simp) 0).hasFDerivAt
  have hmul := h1.smul (hasFDerivAt_id (0 : BryantSpace))
  refine hmul.congr_fderiv ?_
  ext v
  simp [oddDivId_at_zero hg hg0]

private lemma hasFDerivAt_norm_ne_zero {y : BryantSpace} (hy : y ≠ 0) :
    HasFDerivAt (fun z : BryantSpace => ‖z‖) (‖y‖⁻¹ • innerSL ℝ y) y := by
  have h1 := (hasFDerivAt_id y).inner (𝕜 := ℝ) (hasFDerivAt_id y)
  have h2 : (fun t : BryantSpace => ⟪id t, id t⟫_ℝ) = fun z => ⟪z, z⟫_ℝ := rfl
  rw [h2] at h1
  have hpos : (0 : ℝ) < ⟪y, y⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hy)
  have hsq := h1.sqrt hpos.ne'
  have heq : (fun z : BryantSpace => Real.sqrt ⟪z, z⟫_ℝ) = fun z => ‖z‖ :=
    funext fun z => by rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg z)]
  rw [heq] at hsq
  refine hsq.congr_fderiv ?_
  ext v
  have hny : Real.sqrt ⟪y, y⟫_ℝ = ‖y‖ := by
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg y)]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
    innerSL_apply_apply, id_eq, real_inner_comm v y, smul_eq_mul, hny]
  have hne : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  field_simp [hne]
  ring

private lemma hasFDerivAt_radialOddMap_ne_zero {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg0 : g 0 = 0)
    {y : BryantSpace} (hy : y ≠ 0) :
    HasFDerivAt (radialOddMap g)
      ((((deriv g ‖y‖ * ‖y‖ - g ‖y‖) / ‖y‖ ^ 3) •
          (innerSL ℝ y).smulRight y) + (g ‖y‖ / ‖y‖) • ContinuousLinearMap.id ℝ BryantSpace) y := by
  have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hne : ‖y‖ ≠ 0 := hr.ne'
  have hdiv_g : HasDerivAt (fun s : ℝ => g s / s)
      ((deriv g ‖y‖ * ‖y‖ - g ‖y‖ * 1) / ‖y‖ ^ 2) ‖y‖ :=
    ((hg.differentiable (by simp) ‖y‖).hasDerivAt).div (hasDerivAt_id ‖y‖) hne
  rw [mul_one] at hdiv_g
  have hnorm := hasFDerivAt_norm_ne_zero hy
  have hscalar := hdiv_g.comp_hasFDerivAt y hnorm
  have hprod := hscalar.smul (hasFDerivAt_id y)
  have hev : (fun z : BryantSpace => (g ‖z‖ / ‖z‖) • z) =ᶠ[𝓝 y] radialOddMap g := by
    filter_upwards [isOpen_ne.mem_nhds hy] with z hz
    exact (radialOddMap_ne_zero hg hg0 hz).symm
  refine (hprod.congr_of_eventuallyEq hev.symm).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    Function.comp_apply, id_eq, smul_eq_mul]
  rw [add_comm]
  congr 1
  rw [smul_smul]
  congr 1
  field_simp [hne]

private noncomputable def radialGaugeDiffeo
    {h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace}
    (hsym : IsRotationallySymmetric h) (hc : RiemannianMetricComplete h) :
    Diffeomorph 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace) BryantSpace BryantSpace ∞ :=
  radialHomeoDiffeo (radialArclengthHomeo hsym hc) (radialArclength_contDiff h)
    (radialArclength_zero h) (radialArclength_odd hsym)
    (fun r hr => by rw [← radialArclength_zero h]; exact radialArclength_strictMono h hr)
    (radialArclengthHomeo_symm_contDiff hsym hc) (radialArclengthHomeo_symm_zero hsym hc)
    (radialArclengthHomeo_symm_odd hsym hc) (fun _ hs => radialArclengthHomeo_symm_pos hsym hc hs)

private lemma radialGaugeDiffeo_zero
    {h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace}
    (hsym : IsRotationallySymmetric h) (hc : RiemannianMetricComplete h) :
    radialGaugeDiffeo hsym hc 0 = 0 :=
  radialOddMap_zero _

private lemma radialGaugeDiffeo_inner_zero
    {h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace}
    (hsym : IsRotationallySymmetric h) (hc : RiemannianMetricComplete h) (u v : BryantSpace) :
    (Diffeomorph.pullbackMetric h (radialGaugeDiffeo hsym hc)).inner 0 u v = ⟪u, v⟫_ℝ := by
  let uT : TangentSpace 𝓘(ℝ, BryantSpace) (0 : BryantSpace) :=
    (tangentSpaceModelContinuousLinearEquiv (0 : BryantSpace)).symm u
  let vT : TangentSpace 𝓘(ℝ, BryantSpace) (0 : BryantSpace) :=
    (tangentSpaceModelContinuousLinearEquiv (0 : BryantSpace)).symm v
  change (Diffeomorph.pullbackMetric h (radialGaugeDiffeo hsym hc)).inner 0 uT vT = ⟪u, v⟫_ℝ
  rw [Diffeomorph.pullbackMetric_inner, radialGaugeDiffeo_zero hsym hc]
  let τ := (radialArclengthHomeo hsym hc).symm
  have hfd := hasFDerivAt_radialOddMap_zero (radialArclengthHomeo_symm_contDiff hsym hc)
    (radialArclengthHomeo_symm_odd hsym hc) (radialArclengthHomeo_symm_zero hsym hc)
  have hmf : mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace) (radialGaugeDiffeo hsym hc) 0 =
      deriv τ 0 • ContinuousLinearMap.id ℝ BryantSpace :=
    hfd.hasMFDerivAt.mfderiv
  rw [hmf]
  change h.inner 0 (deriv τ 0 • u) (deriv τ 0 • v) = ⟪u, v⟫_ℝ
  rw [radial_inner_eq_zero hsym (deriv τ 0 • u) (deriv τ 0 • v),
    inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  have hd : deriv τ 0 = (Real.sqrt (radialAlpha h 0))⁻¹ := by
    have h := (radialArclengthHomeo_symm_hasDerivAt hsym hc 0).deriv
    rwa [radialArclengthHomeo_symm_zero hsym hc] at h
  rw [hd]
  have hpos := radialAlpha_pos h 0
  have hsq : Real.sqrt (radialAlpha h 0) ^ 2 = radialAlpha h 0 := Real.sq_sqrt hpos.le
  calc radialAlpha h 0 * ((Real.sqrt (radialAlpha h 0))⁻¹ *
          ((Real.sqrt (radialAlpha h 0))⁻¹ * ⟪u, v⟫_ℝ))
      = radialAlpha h 0 / Real.sqrt (radialAlpha h 0) ^ 2 * ⟪u, v⟫_ℝ := by ring
    _ = ⟪u, v⟫_ℝ := by rw [hsq, div_self hpos.ne', one_mul]

private noncomputable def radialGaugeW
    (h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace)
    (hsym : IsRotationallySymmetric h) (hc : RiemannianMetricComplete h) (s : ℝ) : ℝ :=
  (radialArclengthHomeo hsym hc).symm s *
    Real.sqrt (radialBeta h ((radialArclengthHomeo hsym hc).symm s))

private noncomputable def radialGaugeF
    {h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace}
    (hsym : IsRotationallySymmetric h) (hc : RiemannianMetricComplete h)
    (f : C^∞⟮𝓘(ℝ, BryantSpace), BryantSpace; ℝ⟯) (s : ℝ) : ℝ :=
  radialPot f ((radialArclengthHomeo hsym hc).symm s)

private lemma radialGaugeW_contDiff
    {h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace}
    (hsym : IsRotationallySymmetric h) (hc : RiemannianMetricComplete h) :
    ContDiff ℝ ∞ (radialGaugeW h hsym hc) := by
  have hτ := radialArclengthHomeo_symm_contDiff hsym hc
  have hb : ContDiff ℝ ∞
      (fun s : ℝ => Real.sqrt (radialBeta h ((radialArclengthHomeo hsym hc).symm s))) :=
    ((radialBeta_contDiff h).comp hτ).sqrt (fun s => (radialBeta_pos h _).ne')
  exact hτ.mul hb

private lemma radialGaugeW_odd
    {h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace}
    (hsym : IsRotationallySymmetric h) (hc : RiemannianMetricComplete h) (s : ℝ) :
    radialGaugeW h hsym hc (-s) = -radialGaugeW h hsym hc s := by
  simp only [radialGaugeW, radialArclengthHomeo_symm_odd hsym hc, radialBeta_even hsym, neg_mul]

private lemma radialGaugeW_zero
    {h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace}
    (hsym : IsRotationallySymmetric h) (hc : RiemannianMetricComplete h) :
    radialGaugeW h hsym hc 0 = 0 := by
  simp [radialGaugeW, radialArclengthHomeo_symm_zero hsym hc]

private lemma radialGaugeW_pos
    {h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace}
    (hsym : IsRotationallySymmetric h) (hc : RiemannianMetricComplete h) {s : ℝ} (hs : 0 < s) :
    0 < radialGaugeW h hsym hc s :=
  mul_pos (radialArclengthHomeo_symm_pos hsym hc hs) (Real.sqrt_pos.mpr (radialBeta_pos h _))

private lemma radialGaugeW_deriv_zero
    {h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace}
    (hsym : IsRotationallySymmetric h) (hc : RiemannianMetricComplete h) :
    deriv (radialGaugeW h hsym hc) 0 = 1 := by
  let τ := (radialArclengthHomeo hsym hc).symm
  let g : ℝ → ℝ := fun s => Real.sqrt (radialBeta h (τ s))
  have hg_cd : ContDiff ℝ ∞ g :=
    ((radialBeta_contDiff h).comp (radialArclengthHomeo_symm_contDiff hsym hc)).sqrt
      (fun s => (radialBeta_pos h _).ne')
  have h1 : HasDerivAt (fun s => τ s * g s)
      ((Real.sqrt (radialAlpha h (τ 0)))⁻¹ * g 0 + τ 0 * deriv g 0) 0 :=
    (radialArclengthHomeo_symm_hasDerivAt hsym hc 0).mul
      ((hg_cd.differentiable (by simp) 0).hasDerivAt)
  rw [show radialGaugeW h hsym hc = fun s => τ s * g s from rfl, h1.deriv]
  change (Real.sqrt (radialAlpha h (τ 0)))⁻¹ * Real.sqrt (radialBeta h (τ 0)) + τ 0 * deriv g 0 = 1
  have hτ0 : τ 0 = 0 := radialArclengthHomeo_symm_zero hsym hc
  rw [hτ0, zero_mul, add_zero, ← radialAlpha_zero_eq_radialBeta_zero hsym,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (radialAlpha_pos h 0)).ne']

private lemma radialGaugeF_contDiff
    {h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace}
    (hsym : IsRotationallySymmetric h) (hc : RiemannianMetricComplete h)
    (f : C^∞⟮𝓘(ℝ, BryantSpace), BryantSpace; ℝ⟯) :
    ContDiff ℝ ∞ (radialGaugeF hsym hc f) :=
  (radialPot_contDiff f).comp (radialArclengthHomeo_symm_contDiff hsym hc)

private lemma radialGaugeF_even
    {h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace}
    (hsym : IsRotationallySymmetric h) (hc : RiemannianMetricComplete h)
    {f : C^∞⟮𝓘(ℝ, BryantSpace), BryantSpace; ℝ⟯} (hfsym : IsRotationallySymmetricFunction f)
    (s : ℝ) : radialGaugeF hsym hc f (-s) = radialGaugeF hsym hc f s := by
  simp only [radialGaugeF, radialArclengthHomeo_symm_odd hsym hc, radialPot_even hfsym]

private lemma radialGauge_potential_eq
    {h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace}
    (hsym : IsRotationallySymmetric h) (hc : RiemannianMetricComplete h)
    {f : C^∞⟮𝓘(ℝ, BryantSpace), BryantSpace; ℝ⟯} (hfsym : IsRotationallySymmetricFunction f)
    (y : BryantSpace) :
    (f.comp (radialGaugeDiffeo hsym hc).toContMDiffMap) y = radialGaugeF hsym hc f ‖y‖ := by
  change f (radialGaugeDiffeo hsym hc y) = _
  rw [radialPot_eq hfsym]
  by_cases hy : y = 0
  · subst hy
    simp [radialGaugeDiffeo_zero hsym hc, radialGaugeF, radialArclengthHomeo_symm_zero hsym hc]
  · have hnorm : ‖radialGaugeDiffeo hsym hc y‖ = (radialArclengthHomeo hsym hc).symm ‖y‖ :=
      radialOddMap_norm_pos (radialArclengthHomeo_symm_contDiff hsym hc)
        (radialArclengthHomeo_symm_zero hsym hc)
        (fun _ hs => radialArclengthHomeo_symm_pos hsym hc hs)
        hy
    rw [hnorm]
    rfl

private lemma radialGaugeDiffeo_inner_ne_zero
    {h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace}
    (hsym : IsRotationallySymmetric h) (hc : RiemannianMetricComplete h)
    {y : BryantSpace} (hy : y ≠ 0) (u v : BryantSpace) :
    (Diffeomorph.pullbackMetric h (radialGaugeDiffeo hsym hc)).inner y u v =
      radialBilinearField (radialGaugeW h hsym hc) y u v := by
  let uT : TangentSpace 𝓘(ℝ, BryantSpace) y :=
    (tangentSpaceModelContinuousLinearEquiv y).symm u
  let vT : TangentSpace 𝓘(ℝ, BryantSpace) y :=
    (tangentSpaceModelContinuousLinearEquiv y).symm v
  change (Diffeomorph.pullbackMetric h (radialGaugeDiffeo hsym hc)).inner y uT vT =
    radialBilinearField (radialGaugeW h hsym hc) y u v
  rw [Diffeomorph.pullbackMetric_inner]
  let τ := (radialArclengthHomeo hsym hc).symm
  have hτ_cd := radialArclengthHomeo_symm_contDiff hsym hc
  have hτ0 := radialArclengthHomeo_symm_zero hsym hc
  have hτ_pos : ∀ s, 0 < s → 0 < τ s := fun _ hs => radialArclengthHomeo_symm_pos hsym hc hs
  have hs_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hs_ne : ‖y‖ ≠ 0 := hs_pos.ne'
  have hr_pos : 0 < τ ‖y‖ := hτ_pos ‖y‖ hs_pos
  have hr_ne : τ ‖y‖ ≠ 0 := hr_pos.ne'
  have hΦy : radialGaugeDiffeo hsym hc y = (τ ‖y‖ / ‖y‖) • y :=
    radialOddMap_ne_zero hτ_cd hτ0 hy
  have hΦ_ne : radialGaugeDiffeo hsym hc y ≠ 0 :=
    hΦy ▸ smul_ne_zero (div_pos hr_pos hs_pos).ne' hy
  have hnormΦ : ‖radialGaugeDiffeo hsym hc y‖ = τ ‖y‖ :=
    radialOddMap_norm_pos hτ_cd hτ0 hτ_pos hy
  have hnormzΦ : NormedSpace.normalize (radialGaugeDiffeo hsym hc y) = NormedSpace.normalize y := by
    rw [NormedSpace.normalize, NormedSpace.normalize, hnormΦ, hΦy, smul_smul]
    congr 1
    field_simp [hr_ne, hs_ne]
  have hfd := hasFDerivAt_radialOddMap_ne_zero hτ_cd hτ0 hy
  have hmf_app : ∀ z : BryantSpace,
      fderiv ℝ (radialGaugeDiffeo hsym hc) y z =
        ((deriv τ ‖y‖ * ‖y‖ - τ ‖y‖) / ‖y‖ ^ 3 * ⟪y, z⟫_ℝ) • y + (τ ‖y‖ / ‖y‖) • z := by
    intro z
    change fderiv ℝ (radialOddMap τ) y z = _
    rw [hfd.fderiv]
    simp [τ, smul_smul]
  dsimp only [uT, vT]
  rw [mfderiv_eq_fderiv]
  change h.inner (radialGaugeDiffeo hsym hc y)
    (fderiv ℝ (radialGaugeDiffeo hsym hc) y u)
    (fderiv ℝ (radialGaugeDiffeo hsym hc) y v) = _
  rw [hmf_app u, hmf_app v]
  let nu := NormedSpace.normalize y
  have hnu_norm : ‖nu‖ = 1 := NormedSpace.norm_normalize hy
  have hy_eq : y = ‖y‖ • nu := (NormedSpace.norm_smul_normalize y).symm
  have hinner_eq := radial_inner_eq_ne_zero hsym hΦ_ne
    (((deriv τ ‖y‖ * ‖y‖ - τ ‖y‖) / ‖y‖ ^ 3 * ⟪y, u⟫_ℝ) • y + (τ ‖y‖ / ‖y‖) • u)
    (((deriv τ ‖y‖ * ‖y‖ - τ ‖y‖) / ‖y‖ ^ 3 * ⟪y, v⟫_ℝ) • y + (τ ‖y‖ / ‖y‖) • v)
  rw [hnormΦ, hnormzΦ] at hinner_eq
  change h.inner (radialGaugeDiffeo hsym hc y)
    ((((deriv τ ‖y‖ * ‖y‖ - τ ‖y‖) / ‖y‖ ^ 3 * ⟪y, u⟫_ℝ) • y + (τ ‖y‖ / ‖y‖) • u : BryantSpace))
    ((((deriv τ ‖y‖ * ‖y‖ - τ ‖y‖) / ‖y‖ ^ 3 * ⟪y, v⟫_ℝ) • y + (τ ‖y‖ / ‖y‖) • v : BryantSpace)) = _
  rw [hinner_eq]
  have hd : deriv τ ‖y‖ = (Real.sqrt (radialAlpha h (τ ‖y‖)))⁻¹ :=
    (radialArclengthHomeo_symm_hasDerivAt hsym hc ‖y‖).deriv
  have hα_pos := radialAlpha_pos h (τ ‖y‖)
  have hα_sq : radialAlpha h (τ ‖y‖) * deriv τ ‖y‖ ^ 2 = 1 := by
    rw [hd, inv_pow, Real.sq_sqrt hα_pos.le, mul_inv_cancel₀ hα_pos.ne']
  have hβ_sq : radialBeta h (τ ‖y‖) * (τ ‖y‖ / ‖y‖) ^ 2 =
      (radialGaugeW h hsym hc ‖y‖ / ‖y‖) ^ 2 := by
    simp only [radialGaugeW]
    rw [mul_div_right_comm, mul_pow, Real.sq_sqrt (radialBeta_pos h _).le]
    ring
  have hrad_u : ⟪nu, ((deriv τ ‖y‖ * ‖y‖ - τ ‖y‖) / ‖y‖ ^ 3 * ⟪y, u⟫_ℝ) • y +
      (τ ‖y‖ / ‖y‖) • u⟫_ℝ = deriv τ ‖y‖ * ⟪nu, u⟫_ℝ := by
    have hy_nu : ⟪y, u⟫_ℝ = ‖y‖ * ⟪nu, u⟫_ℝ := by
      nth_rw 1 [hy_eq]; rw [inner_smul_left, RCLike.conj_to_real]
    have hny : ⟪nu, y⟫_ℝ = ‖y‖ := by
      conv_lhs => rw [hy_eq]
      rw [inner_smul_right, real_inner_self_eq_norm_sq, hnu_norm]; ring
    rw [inner_add_right, inner_smul_right, inner_smul_right, hny, hy_nu]
    field_simp [hs_ne]
    ring
  have hrad_v : ⟪nu, ((deriv τ ‖y‖ * ‖y‖ - τ ‖y‖) / ‖y‖ ^ 3 * ⟪y, v⟫_ℝ) • y +
      (τ ‖y‖ / ‖y‖) • v⟫_ℝ = deriv τ ‖y‖ * ⟪nu, v⟫_ℝ := by
    have hy_nu : ⟪y, v⟫_ℝ = ‖y‖ * ⟪nu, v⟫_ℝ := by
      nth_rw 1 [hy_eq]; rw [inner_smul_left, RCLike.conj_to_real]
    have hny : ⟪nu, y⟫_ℝ = ‖y‖ := by
      conv_lhs => rw [hy_eq]
      rw [inner_smul_right, real_inner_self_eq_norm_sq, hnu_norm]; ring
    rw [inner_add_right, inner_smul_right, inner_smul_right, hny, hy_nu]
    field_simp [hs_ne]
    ring
  have huv_dot : ⟪((deriv τ ‖y‖ * ‖y‖ - τ ‖y‖) / ‖y‖ ^ 3 * ⟪y, u⟫_ℝ) • y + (τ ‖y‖ / ‖y‖) • u,
      ((deriv τ ‖y‖ * ‖y‖ - τ ‖y‖) / ‖y‖ ^ 3 * ⟪y, v⟫_ℝ) • y + (τ ‖y‖ / ‖y‖) • v⟫_ℝ =
      (deriv τ ‖y‖ ^ 2 - (τ ‖y‖ / ‖y‖) ^ 2) * ⟪nu, u⟫_ℝ * ⟪nu, v⟫_ℝ +
        (τ ‖y‖ / ‖y‖) ^ 2 * ⟪u, v⟫_ℝ := by
    have hy_u : ⟪y, u⟫_ℝ = ‖y‖ * ⟪nu, u⟫_ℝ := by
      nth_rw 1 [hy_eq]; rw [inner_smul_left, RCLike.conj_to_real]
    have hy_v : ⟪y, v⟫_ℝ = ‖y‖ * ⟪nu, v⟫_ℝ := by
      nth_rw 1 [hy_eq]; rw [inner_smul_left, RCLike.conj_to_real]
    have huv_y : ⟪y, u⟫_ℝ * ⟪y, v⟫_ℝ = ‖y‖ ^ 2 * ⟪nu, u⟫_ℝ * ⟪nu, v⟫_ℝ := by
      rw [hy_u, hy_v]; ring
    have huy : ⟪u, y⟫_ℝ = ‖y‖ * ⟪nu, u⟫_ℝ := (real_inner_comm y u).trans hy_u
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    rw [hy_u, hy_v, huy]
    field_simp [hs_ne]
    ring
  have h1 : (radialAlpha h (τ ‖y‖) - radialBeta h (τ ‖y‖)) *
        (deriv τ ‖y‖ * ⟪nu, u⟫_ℝ) * (deriv τ ‖y‖ * ⟪nu, v⟫_ℝ) +
        radialBeta h (τ ‖y‖) * ((deriv τ ‖y‖ ^ 2 - (τ ‖y‖ / ‖y‖) ^ 2) *
          ⟪nu, u⟫_ℝ * ⟪nu, v⟫_ℝ + (τ ‖y‖ / ‖y‖) ^ 2 * ⟪u, v⟫_ℝ) =
      (1 - (radialGaugeW h hsym hc ‖y‖ / ‖y‖) ^ 2) * ⟪nu, u⟫_ℝ * ⟪nu, v⟫_ℝ +
        (radialGaugeW h hsym hc ‖y‖ / ‖y‖) ^ 2 * ⟪u, v⟫_ℝ := by
    calc _ = (radialAlpha h (τ ‖y‖) * deriv τ ‖y‖ ^ 2 -
            radialBeta h (τ ‖y‖) * (τ ‖y‖ / ‖y‖) ^ 2) * ⟪nu, u⟫_ℝ * ⟪nu, v⟫_ℝ +
            (radialBeta h (τ ‖y‖) * (τ ‖y‖ / ‖y‖) ^ 2) * ⟪u, v⟫_ℝ := by ring
      _ = _ := by rw [hα_sq, hβ_sq]
  change (radialAlpha h (τ ‖y‖) - radialBeta h (τ ‖y‖)) *
        ⟪nu, _⟫_ℝ * ⟪nu, _⟫_ℝ + radialBeta h (τ ‖y‖) * ⟪_, _⟫_ℝ = _
  rw [hrad_u, hrad_v, huv_dot, h1]
  rw [radialBilinearField_apply]
  have hy_u : ⟪y, u⟫_ℝ = ‖y‖ * ⟪nu, u⟫_ℝ := by
    nth_rw 1 [hy_eq]; rw [inner_smul_left, RCLike.conj_to_real]
  have hy_v : ⟪y, v⟫_ℝ = ‖y‖ * ⟪nu, v⟫_ℝ := by
    nth_rw 1 [hy_eq]; rw [inner_smul_left, RCLike.conj_to_real]
  rw [hy_u, hy_v]
  field_simp [hs_ne]
  ring

private lemma radialMetric_ricci_hess_ode
    (g : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace)
    (φ : C^∞⟮𝓘(ℝ, BryantSpace), BryantSpace; ℝ⟯)
    (w f : ℝ → ℝ) (hw_cd : ContDiff ℝ ∞ w) (hw_pos : ∀ r, 0 < r → 0 < w r)
    (hf_cd : ContDiff ℝ ∞ f)
    (hg_ne : ∀ {x : BryantSpace}, x ≠ 0 → ∀ u v : BryantSpace,
      g.inner x u v = radialBilinearField w x u v)
    (hφ_eq : ∀ y : BryantSpace, φ y = f ‖y‖)
    (hsol : ∀ x v u, ricciTensor g x v u = hessFun g φ x v u) :
    ∀ r, 0 < r →
      deriv (deriv f) r = -2 * deriv (deriv w) r / w r ∧
      (deriv w r / w r) * deriv f r =
        -deriv (deriv w) r / w r + (1 - deriv w r ^ 2) / w r ^ 2 := by
  intro r hr_pos
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hw_p : 0 < w r := hw_pos r hr_pos
  have hw_ne : w r ≠ 0 := hw_p.ne'
  let x : BryantSpace := r • eStd 0
  have hx : x ≠ 0 := smul_ne_zero hr_ne (eStd_ne_zero 0)
  have hx_norm : ‖x‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr_pos.le, eStd_norm, mul_one]
  obtain ⟨b, hb⟩ := exists_radial_orthonormalBasis hx
  let B := radialMetricBasis w hx (by rw [hx_norm]; exact hw_ne) b
  have htan : (fun y : BryantSpace => tangentBilinearFormToModel y (g.inner y)) =ᶠ[𝓝 x]
      radialBilinearField w := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    ext u v
    rw [tangentBilinearFormToModel_apply]
    exact hg_ne hy u v
  have hB_orth : ∀ p q : Fin 3, g.inner x (B p) (B q) = if p = q then 1 else 0 := fun p q => by
    refine metric_inner_radialMetricBasis g ?_ hx (by rw [hx_norm]; exact hw_ne) b hb p q
    ext u v
    rw [tangentBilinearFormToModel_apply]
    exact hg_ne hx u v
  have hbb : ∀ p q : Fin 3, ⟪b p, b q⟫_ℝ = if p = q then 1 else 0 := fun p q => by
    by_cases hpq : p = q
    · subst hpq; simp [b.orthonormal.1 p]
    · simp [hpq, b.orthonormal.2 hpq]
  have hxb : ∀ p : Fin 3, ⟪x, b p⟫_ℝ = if p = 0 then r else 0 := by
    intro p
    by_cases hp : p = 0
    · subst hp
      simp only [ite_true, hb, NormedSpace.normalize, inner_smul_right,
        real_inner_self_eq_norm_sq, mul_comm, sq, hx_norm]
      exact mul_inv_cancel_right₀ hr_ne r
    · simp only [hp, ite_false]
      have h0 : ⟪b 0, b p⟫_ℝ = 0 := by rw [hbb 0 p]; simp [Ne.symm hp]
      rw [hb] at h0
      simp only [NormedSpace.normalize, inner_smul_left, RCLike.conj_to_real, hx_norm] at h0
      exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hr_ne)
  have hBi : ∀ p : Fin 3, B p = (tangentSpaceModelContinuousLinearEquiv x).symm
      ((if p = 0 then 1 else r / w r) • b p) := fun p => by
    simpa [hx_norm] using radialMetricBasis_apply w hx (by rw [hx_norm]; exact hw_ne) b p
  have hricci_diag : ∀ i : Fin 3, ricciTensor g x (B i) (B i) =
      if i = 0 then -2 * deriv (deriv w) r / w r
      else -deriv (deriv w) r / w r + (1 - deriv w r ^ 2) / w r ^ 2 := by
    intro i
    let eFin : Fin (Module.finrank ℝ BryantSpace) ≃ Fin 3 := finCongr finrank_euclideanSpace_fin
    let B' : Fin (Module.finrank ℝ BryantSpace) → TangentSpace 𝓘(ℝ, BryantSpace) x :=
      fun k => B (eFin k)
    have hB'_orth : ∀ p q : Fin (Module.finrank ℝ BryantSpace),
        g.inner x (B' p) (B' q) = if p = q then 1 else 0 := fun p q => by
      dsimp only [B']
      rw [hB_orth]
      simp [eFin.apply_eq_iff_eq]
    rw [ricciTensor_eq_orthonormal_trace g x (B i) (B i) B' hB'_orth]
    have hsum_eq : (∑ k : Fin (Module.finrank ℝ BryantSpace),
        g.inner x (riemannOp (leviCivitaConnection g) x (B' k) (B i) (B i)) (B' k)) =
        ∑ k : Fin 3, metricRm04StandardAt g x (B k) (B i) (B i) (B k) :=
      Fintype.sum_equiv eFin _ _ fun k => by dsimp only [B']; rw [g.symm, eq_inner_riem]
    rw [hsum_eq]
    have hrm_std := fun p : Fin 3 => metricRm04StdAt_radialBilinearField g htan hw_cd hx
      (by rw [hx_norm]; exact hw_ne)
      ((if p = 0 then 1 else r / w r) • b p)
      ((if i = 0 then 1 else r / w r) • b i)
      ((if i = 0 then 1 else r / w r) • b i)
      ((if p = 0 then 1 else r / w r) • b p)
    simp_rw [hBi, hrm_std, hx_norm]
    simp only [Fin.sum_univ_three, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hbb, hxb]
    fin_cases i <;> simp <;> field_simp [hw_ne, hr_ne] <;> ring
  let u : BryantSpace → ℝ := fun y => ‖y‖ ^ 2
  have hu_cd : ContDiff ℝ ∞ u := contDiff_id.norm_sq ℝ
  have hu_cmd : ContMDiff 𝓘(ℝ, BryantSpace) 𝓘(ℝ, ℝ) ∞ u := hu_cd.contMDiff
  have hu_der : ∀ y : BryantSpace, HasFDerivAt u ((2 : ℝ) • (innerSL ℝ y)) y := fun y => by
    have h1 := (hasFDerivAt_id y).inner (𝕜 := ℝ) (hasFDerivAt_id y)
    have h2 : (fun t : BryantSpace => ⟪id t, id t⟫_ℝ) = u :=
      funext fun z => real_inner_self_eq_norm_sq z
    rw [h2] at h1
    refine h1.congr_fderiv ?_
    ext z
    simp [two_smul, real_inner_comm]
  have hgrad_eq : ∀ y : BryantSpace,
      gradFun g u y = constantModelVectorField ((2 : ℝ) • y) y := by
    intro y
    have hinner : ∀ z : TangentSpace 𝓘(ℝ, BryantSpace) y,
        g.inner y (gradFun g u y) z = g.inner y (constantModelVectorField ((2 : ℝ) • y) y) z := by
      intro z
      let zE : BryantSpace := tangentSpaceModelContinuousLinearEquiv y z
      have hdv : mvfderiv 𝓘(ℝ, BryantSpace) u y z = fderiv ℝ u y zE :=
        mvfderiv_model_apply_eq_fderiv z
      have heq1 : g.inner y (gradFun g u y) z = mvfderiv 𝓘(ℝ, BryantSpace) u y z :=
        inner_gradFun g u y z
      rw [heq1, hdv, (hu_der y).fderiv]
      simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
      have hconst2 : constantModelVectorField ((2 : ℝ) • y) y =
          (2 : ℝ) • (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, BryantSpace)) y).symm y := by
        dsimp only [constantModelVectorField]
        exact map_smul ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, BryantSpace)) y).symm)
          (2 : ℝ) y
      have hz_eq : z = (tangentSpaceModelContinuousLinearEquiv y).symm zE :=
        ((tangentSpaceModelContinuousLinearEquiv y).symm_apply_apply z).symm
      rw [hconst2, hz_eq, map_smul, smul_apply, smul_eq_mul]
      by_cases hy : y = 0
      · subst hy
        simp only [inner_zero_left, map_zero, zero_apply, mul_zero]
      · have hmet : g.inner y ((tangentSpaceModelContinuousLinearEquiv y).symm y)
            ((tangentSpaceModelContinuousLinearEquiv y).symm zE) =
            radialBilinearField w y y zE := hg_ne hy y zE
        rw [hmet, radialBilinearField_radial]
    by_contra hne
    have hpos := g.pos y
      (gradFun g u y - constantModelVectorField ((2 : ℝ) • y) y) (sub_ne_zero.mpr hne)
    have hzero : g.inner y (gradFun g u y - constantModelVectorField ((2 : ℝ) • y) y)
        (gradFun g u y - constantModelVectorField ((2 : ℝ) • y) y) = 0 := by
      set d := gradFun g u y - constantModelVectorField ((2 : ℝ) • y) y
      have h1 : g.inner y d (gradFun g u y) =
          g.inner y d (constantModelVectorField ((2 : ℝ) • y) y) := by
        rw [g.symm, hinner d, g.symm]
      rw [map_sub, h1, sub_self]
    linarith
  let s : Fin 3 → (∀ y : BryantSpace, TangentSpace 𝓘(ℝ, BryantSpace) y) :=
    fun m => (fun y => 2 * ⟪y, b m⟫_ℝ) • constantModelVectorField (b m)
  have hgrad_sum : gradFun g u = s 0 + (s 1 + s 2) := by
    funext y
    rw [hgrad_eq y]
    change ((2 : ℝ) • y : BryantSpace) =
      (2 * ⟪y, b 0⟫_ℝ) • b 0 + ((2 * ⟪y, b 1⟫_ℝ) • b 1 + (2 * ⟪y, b 2⟫_ℝ) • b 2)
    have hrep := b.sum_repr' y
    simp only [Fin.sum_univ_three] at hrep
    conv_lhs => rw [← hrep]
    simp only [real_inner_comm]
    module
  have hcov_univ :=
    (leviCivitaConnection (I := 𝓘(ℝ, BryantSpace)) g).isCovariantDerivativeOnUniv
  have hc_cd : ∀ m : Fin 3, ContDiff ℝ ∞ (fun y : BryantSpace => 2 * ⟪y, b m⟫_ℝ) := fun m => by
    have h : (fun y : BryantSpace => 2 * (innerSL ℝ (b m)) y) =
        fun y => 2 * ⟪y, b m⟫_ℝ := funext fun y => by simp [real_inner_comm]
    rw [← h]
    exact contDiff_const.mul (innerSL ℝ (b m)).contDiff
  have hc_md : ∀ m : Fin 3, ContMDiff 𝓘(ℝ, BryantSpace) 𝓘(ℝ, ℝ) ∞
      (fun y : BryantSpace => 2 * ⟪y, b m⟫_ℝ) := fun m => (hc_cd m).contMDiff
  have hm_term : ∀ m : Fin 3, MDifferentiableAt 𝓘(ℝ, BryantSpace)
      (𝓘(ℝ, BryantSpace).prod 𝓘(ℝ, BryantSpace))
      (fun y => (⟨y, s m y⟩ : TangentBundle 𝓘(ℝ, BryantSpace) BryantSpace)) x := fun m => by
    have hcd : ContDiff ℝ ∞ (fun y : BryantSpace => (2 * ⟪y, b m⟫_ℝ) • b m) :=
      (hc_cd m).smul contDiff_const
    have hcmd : ContMDiff 𝓘(ℝ, BryantSpace) (𝓘(ℝ, BryantSpace).prod 𝓘(ℝ, BryantSpace)) ∞
        (fun y : BryantSpace => (⟨y, s m y⟩ : TangentBundle 𝓘(ℝ, BryantSpace) BryantSpace)) := by
      have heq : (fun y : BryantSpace => (⟨y, s m y⟩ :
            TangentBundle 𝓘(ℝ, BryantSpace) BryantSpace)) =
          fun y : BryantSpace => (⟨y, (show TangentSpace 𝓘(ℝ, BryantSpace) y from
            (2 * ⟪y, b m⟫_ℝ) • b m)⟩ : TangentBundle 𝓘(ℝ, BryantSpace) BryantSpace) :=
        funext fun _ => rfl
      rw [heq]
      exact contMDiff_vectorSpace_iff_contDiff.mpr hcd
    exact hcmd.mdifferentiableAt (by simp)
  have hm12 : MDifferentiableAt 𝓘(ℝ, BryantSpace)
      (𝓘(ℝ, BryantSpace).prod 𝓘(ℝ, BryantSpace))
      (fun y => (⟨y, (s 1 + s 2) y⟩ : TangentBundle 𝓘(ℝ, BryantSpace) BryantSpace)) x := by
    have hcd : ContDiff ℝ ∞ (fun y : BryantSpace =>
        (2 * ⟪y, b 1⟫_ℝ) • b 1 + (2 * ⟪y, b 2⟫_ℝ) • b 2) :=
      ((hc_cd 1).smul contDiff_const).add ((hc_cd 2).smul contDiff_const)
    have hcmd : ContMDiff 𝓘(ℝ, BryantSpace) (𝓘(ℝ, BryantSpace).prod 𝓘(ℝ, BryantSpace)) ∞
        (fun y : BryantSpace => (⟨y, (s 1 + s 2) y⟩ :
          TangentBundle 𝓘(ℝ, BryantSpace) BryantSpace)) := by
      have heq : (fun y : BryantSpace => (⟨y, (s 1 + s 2) y⟩ :
            TangentBundle 𝓘(ℝ, BryantSpace) BryantSpace)) =
          fun y : BryantSpace => (⟨y, (show TangentSpace 𝓘(ℝ, BryantSpace) y from
            (2 * ⟪y, b 1⟫_ℝ) • b 1 + (2 * ⟪y, b 2⟫_ℝ) • b 2)⟩ :
            TangentBundle 𝓘(ℝ, BryantSpace) BryantSpace) :=
        funext fun _ => rfl
      rw [heq]
      exact contMDiff_vectorSpace_iff_contDiff.mpr hcd
    exact hcmd.mdifferentiableAt (by simp)
  have hcov_grad : ∀ v, (leviCivitaConnection g (gradFun g u) x) v =
      ∑ m : Fin 3, (mvfderiv 𝓘(ℝ, BryantSpace) (fun y => 2 * ⟪y, b m⟫_ℝ) x v •
        constantModelVectorField (b m) x +
        (2 * ⟪x, b m⟫_ℝ) • (leviCivitaConnection g (constantModelVectorField (b m)) x) v) := by
    intro v
    rw [hgrad_sum, hcov_univ.add (hm_term 0) hm12, add_apply,
      hcov_univ.add (hm_term 1) (hm_term 2), add_apply]
    have hl : ∀ m : Fin 3, (leviCivitaConnection g (s m) x) v =
          mvfderiv 𝓘(ℝ, BryantSpace) (fun y => 2 * ⟪y, b m⟫_ℝ) x v •
            constantModelVectorField (b m) x +
            (2 * ⟪x, b m⟫_ℝ) • (leviCivitaConnection g
              (constantModelVectorField (b m)) x) v := fun m => by
      dsimp only [s]
      rw [hcov_univ.leibniz (mdifferentiableAt_constantModelVectorField (b m) x)
        ((hc_md m).mdifferentiableAt (by simp))]
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
      rw [add_comm]
    simp only [Fin.sum_univ_three, hl, add_assoc]
  have hhess_u : ∀ i : Fin 3, hessFun g u x (B i) (B i) =
      if i = 0 then 2 else 2 * r * (deriv w r / w r) := by
    intro i
    rw [hessFun_eq_cov_grad g hu_cmd x (B i) (B i), hcov_grad (B i)]
    have hder_c : ∀ m : Fin 3, mvfderiv 𝓘(ℝ, BryantSpace) (fun y => 2 * ⟪y, b m⟫_ℝ) x (B i) =
        2 * ⟪((if i = 0 then 1 else r / w r) • b i), b m⟫_ℝ := fun m => by
      rw [mvfderiv_model_apply_eq_fderiv]
      have hfd : HasFDerivAt (fun y : BryantSpace => 2 * ⟪y, b m⟫_ℝ)
          ((2 : ℝ) • (innerSL ℝ (b m))) x := by
        have h1 : HasFDerivAt (fun y : BryantSpace => ⟪y, b m⟫_ℝ) (innerSL ℝ (b m)) x := by
          simpa [real_inner_comm] using (innerSL ℝ (b m)).hasFDerivAt
        simpa using h1.const_mul 2
      rw [hfd.fderiv, hBi i, ContinuousLinearEquiv.apply_symm_apply]
      simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_comm]
    have hlc0 : (leviCivitaConnection g (constantModelVectorField (b 0)) x) (B i) =
        let a' := deriv w r
        let α := a' / (w r * r) - 1 / r ^ 2
        let β := (1 - w r * a' / r) / r ^ 2
        let γ := -(2 * α + β) / r ^ 2
        let u_e := (if i = 0 then 1 else r / w r) • b i
        (tangentSpaceModelContinuousLinearEquiv x).symm
          (α • (⟪x, u_e⟫_ℝ • b 0 + ⟪x, b 0⟫_ℝ • u_e) +
            (β * ⟪u_e, b 0⟫_ℝ + γ * ⟪x, u_e⟫_ℝ * ⟪x, b 0⟫_ℝ) • x) := by
      have hw_der : HasDerivAt w (deriv w r) r := (hw_cd.differentiable (by simp) r).hasDerivAt
      rw [← hx_norm] at hw_der
      have h := leviCivita_const_of_radialBilinearField g htan hw_der hx
        (by rw [hx_norm]; exact hw_ne) ((if i = 0 then 1 else r / w r) • b i) (b 0)
      rw [← hBi i] at h
      exact (tangentSpaceModelContinuousLinearEquiv
        (I := 𝓘(ℝ, BryantSpace)) x).injective (by simpa [hx_norm] using h)
    have hmet_symm : ∀ z z' : BryantSpace,
        g.inner x ((tangentSpaceModelContinuousLinearEquiv x).symm z)
          ((tangentSpaceModelContinuousLinearEquiv x).symm z') =
          radialBilinearField w x z z' := fun z z' => hg_ne hx z z'
    have hr_rad : ∀ z : BryantSpace, radialBilinearField w x x z = ⟪x, z⟫_ℝ := fun z =>
      radialBilinearField_radial w x z
    have hr_bb : ∀ p q : Fin 3, radialBilinearField w x (b p) (b q) =
        if p = q then (if p = 0 then 1 else (w r / r) ^ 2) else 0 := by
      intro p q
      have h0 := hB_orth p q
      rw [hBi p, hBi q, hmet_symm] at h0
      by_cases hp : p = 0
      · subst hp
        simp only [ite_true, one_smul] at h0
        by_cases hq : q = 0
        · subst hq; simpa using h0
        · simp only [hq, Ne.symm hq, ite_false, map_smul, smul_eq_mul] at h0 ⊢
          exact (mul_eq_zero.mp h0).resolve_left (div_ne_zero hr_ne hw_ne)
      · by_cases hq : q = 0
        · subst hq
          rw [radialBilinearField_symm] at h0 ⊢
          simp only [hp, ite_true, ite_false, one_smul, map_smul, smul_eq_mul] at h0
          simpa [Ne.symm hp, hp] using (mul_eq_zero.mp h0).resolve_left (div_ne_zero hr_ne hw_ne)
        · simp only [hp, hq, ite_false, map_smul, smul_apply, smul_eq_mul] at h0
          have hfac_ne : (r / w r) ≠ 0 := div_ne_zero hr_ne hw_ne
          by_cases hpq : p = q
          · subst hpq
            simp only [ite_true, hp, ite_false] at h0 ⊢
            have hsq : radialBilinearField w x (b p) (b p) = ((r / w r) * (r / w r))⁻¹ := by
              field_simp [hr_ne, hw_ne] at h0 ⊢; linarith
            rw [hsq]; field_simp [hr_ne, hw_ne]
          · simp only [hpq, ite_false] at h0 ⊢
            exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hfac_ne)).resolve_left hfac_ne
    have hxb1 : 2 * ⟪x, b 1⟫_ℝ = 0 := by rw [hxb 1]; norm_num
    have hxb2 : 2 * ⟪x, b 2⟫_ℝ = 0 := by rw [hxb 2]; norm_num
    rw [Fin.sum_univ_three, hxb1, hxb2, zero_smul, add_zero, zero_smul, add_zero,
      hder_c 0, hder_c 1, hder_c 2, hlc0]
    simp only [constantModelVectorField, ← map_smul, ← map_add]
    rw [hBi i, hmet_symm]
    simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    simp only [hr_rad, hr_bb, hxb, hbb]
    set w' := deriv w r
    set wr := w r
    clear_value w' wr
    fin_cases i <;>
      simp [-mul_eq_zero, -add_eq_right, -add_eq_left] <;>
      field_simp [hw_ne, hr_ne] <;>
      ring
  have hhess_φ : ∀ i : Fin 3, hessFun g φ x (B i) (B i) =
      if i = 0 then deriv (deriv f) r else (deriv w r / w r) * deriv f r := by
    intro i
    let F : ℝ → ℝ := fun t => f (Real.sqrt t)
    have hF_cd : ContDiffOn ℝ ∞ F (Ioi 0) :=
      hf_cd.contDiffOn.comp (contDiffOn_id.sqrt fun _ hs => hs.ne') (mapsTo_univ _ _)
    have heq_φ : (φ : BryantSpace → ℝ) =ᶠ[𝓝 x] fun y => F (u y) :=
      Eventually.of_forall fun y => by
        rw [hφ_eq y]
        dsimp only [F, u]
        rw [Real.sqrt_sq (norm_nonneg y)]
    rw [hessFun_congr g heq_φ]
    obtain ⟨G, hG, heqG⟩ := DifferentialGeometry.exists_smooth_germ (I := 𝓘(ℝ))
      isOpen_Ioi (show u x ∈ Ioi 0 by dsimp [u]; rw [hx_norm]; exact sq_pos_of_pos hr_pos)
      (contMDiffOn_iff_contDiffOn.mpr hF_cd)
    have hG' : ContDiff ℝ ∞ G := contMDiff_iff_contDiff.mp hG
    have hcG := heqG.comp_tendsto
      (show Tendsto u (𝓝 x) (𝓝 (u x)) from hu_cmd.continuous.continuousAt.tendsto)
    change (fun y => G (u y)) =ᶠ[𝓝 x] (fun y => F (u y)) at hcG
    rw [← hessFun_congr g hcG, hessFun_comp g hG' hu_cmd, heqG.deriv_eq, heqG.deriv.deriv_eq]
    change deriv (deriv F) (u x) * mvfderiv 𝓘(ℝ, BryantSpace) u x (B i) *
        mvfderiv 𝓘(ℝ, BryantSpace) u x (B i) +
        deriv F (u x) * hessFun g u x (B i) (B i) = _
    have hux : u x = r ^ 2 := by dsimp [u]; rw [hx_norm]
    rw [hux]
    have hder_F : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt F (deriv f (Real.sqrt t) / (2 * Real.sqrt t)) t :=
      fun t ht =>
        ((hf_cd.differentiable (by simp) _).hasDerivAt.comp t
          (by simpa [one_div] using Real.hasDerivAt_sqrt ht.ne')).congr_deriv (by ring)
    have hf1 : deriv F (r ^ 2) = deriv f r / (2 * r) := by
      simpa [Real.sqrt_sq hr_pos.le] using (hder_F (r ^ 2) (sq_pos_of_pos hr_pos)).deriv
    have hf2 : deriv (deriv F) (r ^ 2) =
        deriv (deriv f) r / (4 * r ^ 2) - deriv f r / (4 * r ^ 3) := by
      have heq_F' : deriv F =ᶠ[𝓝 (r ^ 2)] fun t => deriv f (Real.sqrt t) / (2 * Real.sqrt t) :=
        Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds (sq_pos_of_pos hr_pos))
          fun t ht => (hder_F t ht).deriv
      have hf'cd : DifferentiableAt ℝ (deriv f) r :=
        (contDiff_infty_iff_deriv.mp hf_cd).2.differentiable (by simp) r
      have hsq : HasDerivAt Real.sqrt (1 / (2 * r)) (r ^ 2) := by
        simpa [one_div, Real.sqrt_sq hr_pos.le] using
          Real.hasDerivAt_sqrt (sq_pos_of_pos hr_pos).ne'
      have hnum : HasDerivAt (fun t => deriv f (Real.sqrt t))
          (deriv (deriv f) r * (1 / (2 * r))) (r ^ 2) :=
        hf'cd.hasDerivAt.comp_of_eq (r ^ 2) hsq (Real.sqrt_sq hr_pos.le).symm
      have hdiv := hnum.div (hsq.const_mul 2) (by simp [Real.sqrt_sq hr_pos.le, hr_ne])
      have hdiv' : HasDerivAt (fun t => deriv f (Real.sqrt t) / (2 * Real.sqrt t))
          (deriv (deriv f) r / (4 * r ^ 2) - deriv f r / (4 * r ^ 3)) (r ^ 2) :=
        hdiv.congr_deriv (by
          rw [Real.sqrt_sq hr_pos.le]; field_simp [hr_ne]; ring)
      exact (hdiv'.congr_of_eventuallyEq heq_F').deriv
    have hdu : mvfderiv 𝓘(ℝ, BryantSpace) u x (B i) = if i = 0 then 2 * r else 0 := by
      rw [mvfderiv_model_apply_eq_fderiv, (hu_der x).fderiv, hBi i,
        ContinuousLinearEquiv.apply_symm_apply]
      simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
      by_cases hi : i = 0
      · subst hi; simp [hxb 0]
      · simp [hi, inner_smul_right, hxb i]
    rw [hf1, hf2, hdu, hhess_u i]
    fin_cases i <;> (simp; field_simp [hr_ne, hw_ne]; try ring)
  have h0 := hsol x (B 0) (B 0)
  have h1 := hsol x (B 1) (B 1)
  rw [hricci_diag 0, hhess_φ 0] at h0
  rw [hricci_diag 1, hhess_φ 1] at h1
  exact ⟨by simpa using h0.symm, by simpa using h1.symm⟩

private lemma evenDivSq_at_zero (h : ℝ → ℝ) :
    evenDivSq h 0 = (1 / 2 : ℝ) * deriv (deriv h) 0 := by
  have hhalf0 : evenHalfDeriv h 0 = (1 / 2 : ℝ) * deriv (deriv h) 0 := by
    simp only [evenHalfDeriv, radialIntegral, pow_zero, mul_zero, smul_eq_mul,
      intervalIntegral.integral_const, sub_zero]
    ring
  have hint_id : ∫ u in (0 : ℝ)..1, u = 1 / 2 := by
    have hftc : ∫ u in (0 : ℝ)..1, u = (1 : ℝ) ^ 2 / 2 - (0 : ℝ) ^ 2 / 2 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u : ℝ => u ^ 2 / 2)
        (fun u _ => by
          simpa using ((hasDerivAt_pow 2 u).div_const 2).congr_deriv (by ring))
        ((continuous_id : Continuous fun u : ℝ => u).intervalIntegrable 0 1)
    linarith [hftc]
  simp only [evenDivSq, radialIntegral, pow_one, mul_zero, smul_eq_mul,
    intervalIntegral.integral_mul_const, hhalf0, hint_id]
  ring

private lemma radial_ode_deriv3_w0 {w f : ℝ → ℝ}
    (hw_cd : ContDiff ℝ ∞ w) (hw_odd : ∀ r, w (-r) = -w r)
    (hw1 : deriv w 0 = 1) (hw_pos : ∀ r, 0 < r → 0 < w r) (hf_cd : ContDiff ℝ ∞ f)
    (hode : ∀ r, 0 < r →
      deriv (deriv f) r = -2 * deriv (deriv w) r / w r ∧
      (deriv w r / w r) * deriv f r =
        -deriv (deriv w) r / w r + (1 - deriv w r ^ 2) / w r ^ 2) :
    deriv (deriv (deriv w)) 0 = -(1 / 2 : ℝ) * deriv (deriv f) 0 := by
  have hw0 : w 0 = 0 := by have h0 := hw_odd 0; rw [neg_zero] at h0; linarith
  have hw'_cd : ContDiff ℝ ∞ (deriv w) := (contDiff_infty_iff_deriv.mp hw_cd).2
  have hw'_even : ∀ r, deriv w (-r) = deriv w r :=
    deriv_neg_of_odd (hw_cd.differentiable (by simp)) hw_odd
  have hw''_cd : ContDiff ℝ ∞ (deriv (deriv w)) := (contDiff_infty_iff_deriv.mp hw'_cd).2
  have hw''_odd : ∀ r, deriv (deriv w) (-r) = -deriv (deriv w) r :=
    deriv_neg_of_even (hw'_cd.differentiable (by simp)) hw'_even
  have hw''0 : deriv (deriv w) 0 = 0 := by
    have h0 := hw''_odd 0; rw [neg_zero] at h0; linarith
  have heq : (fun r => deriv (deriv f) r * oddDivId w r) =ᶠ[𝓝[>] 0]
      (fun r => -2 * oddDivId (deriv (deriv w)) r) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr_pos : 0 < r := hr
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hw_mul : r * oddDivId w r = w r := mul_oddDivId_eq hw_cd hw0 r
    have hw2_mul : r * oddDivId (deriv (deriv w)) r = deriv (deriv w) r :=
      mul_oddDivId_eq hw''_cd hw''0 r
    have h1 := (hode r hr_pos).1
    have hwp : 0 < w r := hw_pos r hr_pos
    have hq_ne : oddDivId w r ≠ 0 := by
      intro hq0
      rw [hq0, mul_zero] at hw_mul
      linarith
    rw [← hw_mul, ← hw2_mul] at h1
    rw [h1]
    field_simp [hq_ne, hr_ne]
  have hf''_cd : ContDiff ℝ ∞ (deriv (deriv f)) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf_cd).2).2
  have hlim1 : Tendsto (fun r => deriv (deriv f) r * oddDivId w r) (𝓝[>] 0)
      (𝓝 (deriv (deriv f) 0 * oddDivId w 0)) :=
    ((hf''_cd.continuous.mul (oddDivId_contDiff hw_cd).continuous).continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds
  have hlim2 : Tendsto (fun r => -2 * oddDivId (deriv (deriv w)) r) (𝓝[>] 0)
      (𝓝 (-2 * oddDivId (deriv (deriv w)) 0)) :=
    ((continuous_const.mul
      (oddDivId_contDiff hw''_cd).continuous).continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds
  have heq_lim := tendsto_nhds_unique (hlim1.congr' heq) hlim2
  simp only [oddDivId_zero, hw1, mul_one] at heq_lim
  linarith

private lemma radial_ode_local_asymptotics {w f : ℝ → ℝ}
    (hw_cd : ContDiff ℝ ∞ w) (hw_odd : ∀ r, w (-r) = -w r)
    (hw1 : deriv w 0 = 1) (hw_pos : ∀ r, 0 < r → 0 < w r)
    (hf_cd : ContDiff ℝ ∞ f) (hf_even : ∀ r, f (-r) = f r)
    (hode : ∀ r, 0 < r →
      deriv (deriv f) r = -2 * deriv (deriv w) r / w r ∧
      (deriv w r / w r) * deriv f r =
        -deriv (deriv w) r / w r + (1 - deriv w r ^ 2) / w r ^ 2) :
    ∃ Q1 Q2 Q3 : ℝ → ℝ,
      ContDiff ℝ ∞ Q1 ∧ ContDiff ℝ ∞ Q2 ∧ ContDiff ℝ ∞ Q3 ∧
      (∀ r, Q1 (-r) = Q1 r) ∧ (∀ r, Q2 (-r) = Q2 r) ∧ (∀ r, Q3 (-r) = Q3 r) ∧
      Q1 0 = deriv (deriv f) 0 / 4 ∧
      Q2 0 = deriv (deriv f) 0 / 2 ∧
      Q3 0 = -deriv (deriv f) 0 / 2 ∧
      (∀ r, 1 - deriv w r = r ^ 2 * Q1 r) ∧
      (∀ r, w r * deriv f r + 2 * deriv w r - 2 = r ^ 2 * Q2 r) ∧
      (∀ r, w r * deriv (deriv w) r = r ^ 2 * Q3 r) := by
  have hw0 : w 0 = 0 := by have h0 := hw_odd 0; rw [neg_zero] at h0; linarith
  have hw'_cd : ContDiff ℝ ∞ (deriv w) := (contDiff_infty_iff_deriv.mp hw_cd).2
  have hw'_even : ∀ r, deriv w (-r) = deriv w r :=
    deriv_neg_of_odd (hw_cd.differentiable (by simp)) hw_odd
  have hw''_cd : ContDiff ℝ ∞ (deriv (deriv w)) := (contDiff_infty_iff_deriv.mp hw'_cd).2
  have hw''_odd : ∀ r, deriv (deriv w) (-r) = -deriv (deriv w) r :=
    deriv_neg_of_even (hw'_cd.differentiable (by simp)) hw'_even
  have hw''0 : deriv (deriv w) 0 = 0 := by
    have h0 := hw''_odd 0; rw [neg_zero] at h0; linarith
  have hw3 : deriv (deriv (deriv w)) 0 = -(1 / 2 : ℝ) * deriv (deriv f) 0 :=
    radial_ode_deriv3_w0 hw_cd hw_odd hw1 hw_pos hf_cd hode
  let g1 : ℝ → ℝ := fun r => 1 - deriv w r
  have hg1_cd : ContDiff ℝ ∞ g1 := contDiff_const.sub hw'_cd
  have hg1_even : ∀ r, g1 (-r) = g1 r := fun r => by simp [g1, hw'_even r]
  have hg1_0 : g1 0 = 0 := by simp [g1, hw1]
  have hg1_d2 : deriv (deriv g1) 0 = -deriv (deriv (deriv w)) 0 := by
    have h1 : deriv g1 = fun r => -deriv (deriv w) r := by
      funext r
      exact ((hw'_cd.differentiable (by simp) r).hasDerivAt.const_sub 1).deriv
    have h2 : deriv (deriv g1) = fun r => -deriv (deriv (deriv w)) r := by
      funext r
      rw [h1]
      exact ((hw''_cd.differentiable (by simp) r).hasDerivAt.neg).deriv
    rw [h2]
  let Q1 := evenDivSq g1
  have hQ1_0 : Q1 0 = deriv (deriv f) 0 / 4 := by
    dsimp [Q1]
    rw [evenDivSq_at_zero g1, hg1_d2, hw3]
    ring
  have hf'_cd : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf_cd).2
  have hf'_odd : ∀ r, deriv f (-r) = -deriv f r :=
    deriv_neg_of_even (hf_cd.differentiable (by simp)) hf_even
  have hf'0 : deriv f 0 = 0 := by have h0 := hf'_odd 0; rw [neg_zero] at h0; linarith
  let Q2 : ℝ → ℝ := fun r => oddDivId w r * oddDivId (deriv f) r - 2 * Q1 r
  let Q3 : ℝ → ℝ := fun r => oddDivId w r * oddDivId (deriv (deriv w)) r
  refine ⟨Q1, Q2, Q3, evenDivSq_contDiff hg1_cd,
    ((oddDivId_contDiff hw_cd).mul (oddDivId_contDiff hf'_cd)).sub
      (contDiff_const.mul (evenDivSq_contDiff hg1_cd)),
    (oddDivId_contDiff hw_cd).mul (oddDivId_contDiff hw''_cd),
    evenDivSq_even hg1_cd hg1_even,
    fun r => by
      dsimp [Q1, Q2]
      rw [oddDivId_even hw_cd hw_odd r, oddDivId_even hf'_cd hf'_odd r,
        evenDivSq_even hg1_cd hg1_even r],
    fun r => by
      dsimp [Q3]
      rw [oddDivId_even hw_cd hw_odd r, oddDivId_even hw''_cd hw''_odd r],
    hQ1_0,
    by
      dsimp [Q2]
      rw [oddDivId_zero, oddDivId_zero, hw1, hQ1_0]
      ring,
    by
      dsimp [Q3]
      rw [oddDivId_zero, oddDivId_zero, hw1, hw3]
      ring,
    fun r => (sq_mul_evenDivSq_eq hg1_cd hg1_even hg1_0 r).symm,
    fun r => by
      dsimp [Q2]
      have h1 := sq_mul_evenDivSq_eq hg1_cd hg1_even hg1_0 r
      have h2 := mul_oddDivId_eq hw_cd hw0 r
      have h3 := mul_oddDivId_eq hf'_cd hf'0 r
      dsimp only [g1] at h1
      calc w r * deriv f r + 2 * deriv w r - 2
          = (r * oddDivId w r) * (r * oddDivId (deriv f) r) - 2 * (1 - deriv w r) := by
            rw [h2, h3]; ring
        _ = (r * oddDivId w r) * (r * oddDivId (deriv f) r) - 2 * (r ^ 2 * Q1 r) := by
            rw [h1]
        _ = r ^ 2 * (oddDivId w r * oddDivId (deriv f) r - 2 * Q1 r) := by ring,
    fun r => by
      dsimp [Q3]
      have h2 := mul_oddDivId_eq hw_cd hw0 r
      have h3 := mul_oddDivId_eq hw''_cd hw''0 r
      calc w r * deriv (deriv w) r
          = (r * oddDivId w r) * (r * oddDivId (deriv (deriv w)) r) := by rw [h2, h3]
        _ = r ^ 2 * (oddDivId w r * oddDivId (deriv (deriv w)) r) := by ring⟩

private lemma bryant_eq_one_two_of_fast_decay {γ : ℝ → BryantODE.State} {T₀ C : ℝ}
    (hC : 0 ≤ C)
    (hγ : ∀ t ≤ T₀, HasDerivAt γ (BryantODE.bryantVF (γ t)) t)
    (hbd : ∀ t ≤ T₀, |1 - (γ t).1| ≤ C * Real.exp (4 * t) ∧
      |(γ t).2 - 2| ≤ C * Real.exp (4 * t)) :
    ∀ t ≤ T₀, γ t = (1, 2) := by
  let u := fun t => 1 - (γ t).1
  let v := fun t => (γ t).2 - 2
  let wlin := fun t => v t - 2 * u t
  let D := fun t => |u t| + |wlin t|
  let K : ℝ := 4 * C * Real.exp (2 * T₀) + 1
  have hK : 0 < K := by positivity
  have hbd_uw : ∀ t ≤ T₀, |u t| ≤ C * Real.exp (4 * t) ∧ |v t| ≤ C * Real.exp (4 * t) ∧
      |wlin t| ≤ 3 * C * Real.exp (4 * t) := by
    intro t ht
    obtain ⟨hu, hv⟩ := hbd t ht
    refine ⟨hu, hv, ?_⟩
    calc |v t - 2 * u t| ≤ |v t| + |2 * u t| := abs_sub _ _
      _ = |v t| + 2 * |u t| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 3 * C * Real.exp (4 * t) := by linarith
  have hD_exp : ∀ t ≤ T₀, Real.exp (-2 * t) * D t ≤ 4 * C * Real.exp (2 * t) := by
    intro t ht
    obtain ⟨hu, _, hw⟩ := hbd_uw t ht
    have h1 : D t ≤ 4 * C * Real.exp (4 * t) := by dsimp [D]; linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-2 * t)).le
    have hexp : Real.exp (-2 * t) * (4 * C * Real.exp (4 * t)) = 4 * C * Real.exp (2 * t) := by
      rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    rwa [hexp] at hmul
  let S : ℝ → Set ℝ := fun t => { x | ∃ s ≤ t, x = Real.exp (-2 * s) * D s }
  have hS_bdd : ∀ t ≤ T₀, BddAbove (S t) := by
    intro t ht
    refine ⟨4 * C * Real.exp (2 * t), ?_⟩
    rintro x ⟨s, hs, rfl⟩
    calc Real.exp (-2 * s) * D s ≤ 4 * C * Real.exp (2 * s) := hD_exp s (hs.trans ht)
      _ ≤ 4 * C * Real.exp (2 * t) := by gcongr
  let M : ℝ → ℝ := fun t => sSup (S t)
  have hM_nonneg : ∀ t, 0 ≤ M t := fun t => by
    apply Real.sSup_nonneg
    rintro x ⟨s, _, rfl⟩
    exact mul_nonneg (Real.exp_pos _).le (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have hle_M : ∀ s t, s ≤ t → t ≤ T₀ → Real.exp (-2 * s) * D s ≤ M t := fun s t hs ht =>
    le_csSup (hS_bdd t ht) ⟨s, hs, rfl⟩
  let Cu : ℝ := C * Real.exp (2 * T₀)
  have hCu : 0 ≤ Cu := mul_nonneg hC (Real.exp_pos _).le
  have hcontraction : ∀ t ≤ T₀, M t ≤ 12 * Cu * Real.exp (2 * t) * M t := by
    intro t ht
    have hdu : ∀ r ≤ T₀, HasDerivAt u (wlin r - u r ^ 2 - u r * v r + 2 * u r) r := by
      intro r hr
      have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r (hγ r hr)
      have h2 := (hasDerivAt_const r (1 : ℝ)).sub h1
      refine h2.congr_deriv ?_
      change 0 - (BryantODE.bryantVF (γ r)).1 = _
      simp only [BryantODE.bryantVF, wlin, u, v]
      ring
    have hdw : ∀ r ≤ T₀, HasDerivAt wlin (-wlin r + u r * v r) r := by
      intro r hr
      have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r (hγ r hr)
      have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r (hγ r hr)
      have hdu' := (hasDerivAt_const r (1 : ℝ)).sub h1
      have hdv' := h2.sub (hasDerivAt_const r (2 : ℝ))
      refine (hdv'.sub (hdu'.const_mul 2)).congr_deriv ?_
      change (BryantODE.bryantVF (γ r)).2 - 0 - 2 * (0 - (BryantODE.bryantVF (γ r)).1) = _
      simp only [BryantODE.bryantVF, wlin, u, v]
      ring
    have hew_der : ∀ r ≤ T₀, HasDerivAt (fun s => Real.exp s * wlin s)
        (Real.exp r * (u r * v r)) r := fun r hr => by
      have h := (Real.hasDerivAt_exp r).mul (hdw r hr)
      refine h.congr_deriv ?_
      ring
    have heu_der : ∀ r ≤ T₀, HasDerivAt (fun s => Real.exp (-2 * s) * u s)
        (Real.exp (-2 * r) * (wlin r - u r ^ 2 - u r * v r)) r := fun r hr => by
      have hexp : HasDerivAt (fun s => Real.exp (-2 * s)) (Real.exp (-2 * r) * (-2)) r := by
        simpa [mul_comm] using ((hasDerivAt_id' r).const_mul (-2 : ℝ)).exp
      have h := hexp.mul (hdu r hr)
      refine h.congr_deriv ?_
      ring
    have hu_exp2 : ∀ r ≤ T₀, |u r| ≤ Cu * Real.exp (2 * r) := fun r hr => by
      have h1 := (hbd_uw r hr).1
      have hexp4 : Real.exp (4 * r) = Real.exp (2 * r) * Real.exp (2 * r) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (2 * r) ≤ Real.exp (2 * T₀) := Real.exp_le_exp.mpr (by linarith)
      rw [hexp4] at h1
      calc |u r| ≤ C * (Real.exp (2 * r) * Real.exp (2 * r)) := h1
        _ ≤ C * (Real.exp (2 * T₀) * Real.exp (2 * r)) := by gcongr
        _ = Cu * Real.exp (2 * r) := by dsimp [Cu]; ring
    have hv_exp2 : ∀ r ≤ T₀, |v r| ≤ Cu * Real.exp (2 * r) := fun r hr => by
      have h1 := (hbd_uw r hr).2.1
      have hexp4 : Real.exp (4 * r) = Real.exp (2 * r) * Real.exp (2 * r) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (2 * r) ≤ Real.exp (2 * T₀) := Real.exp_le_exp.mpr (by linarith)
      rw [hexp4] at h1
      calc |v r| ≤ C * (Real.exp (2 * r) * Real.exp (2 * r)) := h1
        _ ≤ C * (Real.exp (2 * T₀) * Real.exp (2 * r)) := by gcongr
        _ = Cu * Real.exp (2 * r) := by dsimp [Cu]; ring
    have hΔw_bd : ∀ s ≤ t, |wlin s| ≤ 3 * Cu * Real.exp (4 * s) * M t := by
      intro s hs
      have hst : s ≤ T₀ := hs.trans ht
      have hder_bd : ∀ r ≤ s, |Real.exp r * (u r * v r)| ≤ 15 * Cu * Real.exp (5 * r) * M t := by
        intro r hr
        have hrt : r ≤ T₀ := hr.trans hst
        have hDr : D r ≤ Real.exp (2 * r) * M t := by
          have := hle_M r t (hr.trans hs) ht
          have hmul := mul_le_mul_of_nonneg_left this (Real.exp_pos (2 * r)).le
          have he : Real.exp (2 * r) * (Real.exp (-2 * r) * D r) = D r := by
            rw [← mul_assoc, ← Real.exp_add]; simp
          rwa [he] at hmul
        have hu_le : |u r| ≤ D r := le_add_of_nonneg_right (abs_nonneg _)
        have hexp5 : Real.exp r * (Real.exp (2 * r) * Real.exp (2 * r)) = Real.exp (5 * r) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [abs_mul, abs_of_pos (Real.exp_pos r), abs_mul]
        calc Real.exp r * (|u r| * |v r|)
            ≤ Real.exp r * (D r * (Cu * Real.exp (2 * r))) := by
              gcongr; exact hv_exp2 r hrt
          _ ≤ Real.exp r * ((Real.exp (2 * r) * M t) * (Cu * Real.exp (2 * r))) := by
              gcongr
          _ = Cu * Real.exp (5 * r) * M t := by rw [← hexp5]; ring
          _ ≤ 15 * Cu * Real.exp (5 * r) * M t := by
            have h0 : 0 ≤ Cu * Real.exp (5 * r) * M t :=
              mul_nonneg (mul_nonneg hCu (Real.exp_pos _).le) (hM_nonneg t)
            linarith [h0]
      have hftc : ∀ a ≤ s, |Real.exp s * wlin s - Real.exp a * wlin a| ≤
          3 * Cu * Real.exp (5 * s) * M t := by
        intro a has
        have hcont : ContinuousOn (fun z => Real.exp z * wlin z) (Icc a s) :=
          fun z hz => (hew_der z (hz.2.trans hst)).continuousAt.continuousWithinAt
        have hint : IntervalIntegrable (fun z => Real.exp z * (u z * v z)) volume a s := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le has]
          refine IntegrableOn.mono_set (ContinuousOn.integrableOn_Icc ?_) Ioc_subset_Icc_self
          have hγc : ContinuousOn γ (Icc a s) :=
            fun z hz => (hγ z (hz.2.trans hst)).continuousAt.continuousWithinAt
          have huc : ContinuousOn u (Icc a s) :=
            continuousOn_const.sub (continuous_fst.continuousOn.comp hγc (mapsTo_univ _ _))
          have hvc : ContinuousOn v (Icc a s) :=
            (continuous_snd.continuousOn.comp hγc (mapsTo_univ _ _)).sub continuousOn_const
          exact Real.continuous_exp.continuousOn.mul (huc.mul hvc)
        have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le has hcont
          (fun z hz => hew_der z (hz.2.le.trans hst)) hint
        rw [← hi]
        have habs : |∫ z in a..s, Real.exp z * (u z * v z)| ≤
            ∫ z in a..s, |Real.exp z * (u z * v z)| :=
          intervalIntegral.abs_integral_le_integral_abs has
        have hmono : ∫ z in a..s, |Real.exp z * (u z * v z)| ≤
            ∫ z in a..s, 15 * Cu * Real.exp (5 * z) * M t := by
          refine intervalIntegral.integral_mono_on has hint.abs ?_ fun z hz => hder_bd z hz.2
          exact ((continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))).mul continuous_const).intervalIntegrable a s
        have hint_exp : ∫ z in a..s, 15 * Cu * Real.exp (5 * z) * M t =
            3 * Cu * M t * (Real.exp (5 * s) - Real.exp (5 * a)) := by
          have h1 : (fun z : ℝ => 15 * Cu * Real.exp (5 * z) * M t) =
              fun z => (3 * Cu * M t) * (5 * Real.exp (5 * z)) := by funext z; ring
          rw [h1, intervalIntegral.integral_const_mul]
          have hftc2 : ∫ z in a..s, (5 * Real.exp (5 * z)) =
              Real.exp (5 * s) - Real.exp (5 * a) :=
            intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z => Real.exp (5 * z))
              (fun z _ => by simpa [mul_comm] using ((hasDerivAt_id' z).const_mul (5 : ℝ)).exp)
              ((continuous_const.mul (Real.continuous_exp.comp
                (continuous_const.mul continuous_id))).intervalIntegrable a s)
          rw [hftc2]
        have hpos_a : 0 ≤ 3 * Cu * M t * Real.exp (5 * a) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCu) (hM_nonneg t)) (Real.exp_pos _).le
        linarith [habs, hmono, hint_exp, hpos_a]
      have hlim_ew : Tendsto (fun a => |Real.exp s * wlin s - Real.exp a * wlin a|) atBot
          (𝓝 |Real.exp s * wlin s|) := by
        have h0 : Tendsto (fun a => Real.exp a * wlin a) atBot (𝓝 0) := by
          have hw0 : Tendsto wlin atBot (𝓝 0) := by
            refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
              (by
                have h4 : Tendsto (fun r : ℝ => 4 * r) atBot atBot :=
                  tendsto_const_mul_atBot_of_pos (by norm_num) |>.mpr tendsto_id
                simpa using (Real.tendsto_exp_atBot.comp h4).const_mul (3 * C))
              (Eventually.of_forall fun _ => abs_nonneg _) ?_
            filter_upwards [eventually_le_atBot T₀] with a ha
            exact (hbd_uw a ha).2.2
          simpa using Real.tendsto_exp_atBot.mul hw0
        simpa [Function.comp_def] using (continuous_abs.tendsto (Real.exp s * wlin s - 0)).comp
          ((tendsto_const_nhds (x := Real.exp s * wlin s)).sub h0)
      have hew_s : Real.exp s * |wlin s| ≤ 3 * Cu * Real.exp (5 * s) * M t := by
        rw [← abs_of_pos (Real.exp_pos s), ← abs_mul]
        refine le_of_tendsto hlim_ew ?_
        filter_upwards [eventually_le_atBot s] with a ha
        exact hftc a ha
      have hexp5 : Real.exp (5 * s) = Real.exp s * Real.exp (4 * s) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp5] at hew_s
      nlinarith [Real.exp_pos s]
    have hstep : ∀ s ≤ t, Real.exp (-2 * s) * D s ≤ 12 * Cu * Real.exp (2 * t) * M t := by
      intro s hs
      have hst : s ≤ T₀ := hs.trans ht
      have hΔu_bd : Real.exp (-2 * s) * |u s| ≤ 5 * Cu * Real.exp (2 * s) * M t := by
        have hder_bd : ∀ r ≤ s, |Real.exp (-2 * r) * (wlin r - u r ^ 2 - u r * v r)| ≤
            10 * Cu * Real.exp (2 * r) * M t := by
          intro r hr
          have hrt : r ≤ T₀ := hr.trans hst
          have hΔw_r := hΔw_bd r (hr.trans hs)
          have hDr : D r ≤ Real.exp (2 * r) * M t := by
            have := hle_M r t (hr.trans hs) ht
            have hmul := mul_le_mul_of_nonneg_left this (Real.exp_pos (2 * r)).le
            have he : Real.exp (2 * r) * (Real.exp (-2 * r) * D r) = D r := by
              rw [← mul_assoc, ← Real.exp_add]; simp
            rwa [he] at hmul
          have hu_le : |u r| ≤ D r := le_add_of_nonneg_right (abs_nonneg _)
          have hsum_err : |wlin r - u r ^ 2 - u r * v r| ≤ 10 * Cu * Real.exp (4 * r) * M t := by
            have hexp4 : Real.exp (4 * r) = Real.exp (2 * r) * Real.exp (2 * r) := by
              rw [← Real.exp_add]; congr 1; ring
            have hu2 : |u r ^ 2| ≤ Cu * Real.exp (2 * r) * (Real.exp (2 * r) * M t) := by
              rw [sq, abs_mul]
              exact mul_le_mul (hu_exp2 r hrt) (hu_le.trans hDr) (abs_nonneg _) (by positivity)
            have huv : |u r * v r| ≤ Cu * Real.exp (2 * r) * (Real.exp (2 * r) * M t) := by
              rw [abs_mul, mul_comm |u r| |v r|]
              exact mul_le_mul (hv_exp2 r hrt) (hu_le.trans hDr) (abs_nonneg _) (by positivity)
            calc |wlin r - u r ^ 2 - u r * v r|
                ≤ |wlin r| + |u r ^ 2| + |u r * v r| := by
                  calc _ ≤ |wlin r - u r ^ 2| + |u r * v r| := abs_sub _ _
                    _ ≤ |wlin r| + |u r ^ 2| + |u r * v r| := by gcongr; exact abs_sub _ _
              _ ≤ 3 * Cu * Real.exp (4 * r) * M t +
                    Cu * Real.exp (2 * r) * (Real.exp (2 * r) * M t) +
                    Cu * Real.exp (2 * r) * (Real.exp (2 * r) * M t) := by
                  exact add_le_add (add_le_add hΔw_r hu2) huv
              _ = 5 * Cu * Real.exp (4 * r) * M t := by rw [hexp4]; ring
              _ ≤ 10 * Cu * Real.exp (4 * r) * M t := by
                  have h0 : 0 ≤ Cu * Real.exp (4 * r) * M t :=
                    mul_nonneg (mul_nonneg hCu (Real.exp_pos _).le) (hM_nonneg t)
                  linarith
          have hexp2 : Real.exp (-2 * r) * Real.exp (4 * r) = Real.exp (2 * r) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          calc Real.exp (-2 * r) * |wlin r - u r ^ 2 - u r * v r|
              ≤ Real.exp (-2 * r) * (10 * Cu * Real.exp (4 * r) * M t) := by gcongr
            _ = 10 * Cu * (Real.exp (-2 * r) * Real.exp (4 * r)) * M t := by ring
            _ = 10 * Cu * Real.exp (2 * r) * M t := by rw [hexp2]
        have hftc : ∀ a ≤ s, |Real.exp (-2 * s) * u s - Real.exp (-2 * a) * u a| ≤
            5 * Cu * Real.exp (2 * s) * M t := by
          intro a has
          have hcont : ContinuousOn (fun z => Real.exp (-2 * z) * u z) (Icc a s) :=
            fun z hz => (heu_der z (hz.2.trans hst)).continuousAt.continuousWithinAt
          have hint :
              IntervalIntegrable (fun z => Real.exp (-2 * z) * (wlin z - u z ^ 2 - u z * v z))
                volume a s := by
            rw [intervalIntegrable_iff_integrableOn_Ioc_of_le has]
            refine IntegrableOn.mono_set (ContinuousOn.integrableOn_Icc ?_) Ioc_subset_Icc_self
            have hγc : ContinuousOn γ (Icc a s) :=
              fun z hz => (hγ z (hz.2.trans hst)).continuousAt.continuousWithinAt
            have huc : ContinuousOn u (Icc a s) :=
              continuousOn_const.sub (continuous_fst.continuousOn.comp hγc (mapsTo_univ _ _))
            have hvc : ContinuousOn v (Icc a s) :=
              (continuous_snd.continuousOn.comp hγc (mapsTo_univ _ _)).sub continuousOn_const
            have hwc : ContinuousOn wlin (Icc a s) := hvc.sub (continuousOn_const.mul huc)
            exact (Real.continuous_exp.comp
              (continuous_const.mul continuous_id)).continuousOn.mul
              ((hwc.sub (huc.pow 2)).sub (huc.mul hvc))
          have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le has hcont
            (fun z hz => heu_der z (hz.2.le.trans hst)) hint
          rw [← hi]
          have habs : |∫ z in a..s, Real.exp (-2 * z) * (wlin z - u z ^ 2 - u z * v z)| ≤
              ∫ z in a..s, |Real.exp (-2 * z) * (wlin z - u z ^ 2 - u z * v z)| :=
            intervalIntegral.abs_integral_le_integral_abs has
          have hmono : ∫ z in a..s, |Real.exp (-2 * z) * (wlin z - u z ^ 2 - u z * v z)| ≤
              ∫ z in a..s, 10 * Cu * Real.exp (2 * z) * M t := by
            refine intervalIntegral.integral_mono_on has hint.abs ?_ fun z hz => hder_bd z hz.2
            exact ((continuous_const.mul (Real.continuous_exp.comp
              (continuous_const.mul continuous_id))).mul continuous_const).intervalIntegrable a s
          have hint_exp : ∫ z in a..s, 10 * Cu * Real.exp (2 * z) * M t =
              5 * Cu * M t * (Real.exp (2 * s) - Real.exp (2 * a)) := by
            have h1 : (fun z : ℝ => 10 * Cu * Real.exp (2 * z) * M t) =
                fun z => (5 * Cu * M t) * (2 * Real.exp (2 * z)) := by funext z; ring
            rw [h1, intervalIntegral.integral_const_mul]
            have hftc2 : ∫ z in a..s, (2 * Real.exp (2 * z)) =
                Real.exp (2 * s) - Real.exp (2 * a) :=
              intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z => Real.exp (2 * z))
                (fun z _ => by simpa [mul_comm] using ((hasDerivAt_id' z).const_mul (2 : ℝ)).exp)
                ((continuous_const.mul (Real.continuous_exp.comp
                  (continuous_const.mul continuous_id))).intervalIntegrable a s)
            rw [hftc2]
          have hpos_a : 0 ≤ 5 * Cu * M t * Real.exp (2 * a) :=
            mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCu) (hM_nonneg t))
              (Real.exp_pos _).le
          linarith [habs, hmono, hint_exp, hpos_a]
        have hlim_eu : Tendsto (fun a => |Real.exp (-2 * s) * u s - Real.exp (-2 * a) * u a|)
            atBot (𝓝 |Real.exp (-2 * s) * u s|) := by
          have h0 : Tendsto (fun a => Real.exp (-2 * a) * u a) atBot (𝓝 0) := by
            refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
              (by
                have h2 : Tendsto (fun r : ℝ => 2 * r) atBot atBot :=
                  tendsto_const_mul_atBot_of_pos (by norm_num) |>.mpr tendsto_id
                simpa using (Real.tendsto_exp_atBot.comp h2).const_mul C)
              (Eventually.of_forall fun _ => abs_nonneg _) ?_
            filter_upwards [eventually_le_atBot T₀] with a ha
            have hu1 := (hbd_uw a ha).1
            have hexp4 : Real.exp (4 * a) = Real.exp (2 * a) * Real.exp (2 * a) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            have he2 : Real.exp (-2 * a) * Real.exp (4 * a) = Real.exp (2 * a) := by
              rw [← Real.exp_add]; congr 1; ring
            calc Real.exp (-2 * a) * |u a|
                ≤ Real.exp (-2 * a) * (C * Real.exp (4 * a)) := by gcongr
              _ = C * (Real.exp (-2 * a) * Real.exp (4 * a)) := by ring
              _ = C * Real.exp (2 * a) := by rw [he2]
          simpa [Function.comp_def] using
            (continuous_abs.tendsto (Real.exp (-2 * s) * u s - 0)).comp
              ((tendsto_const_nhds (x := Real.exp (-2 * s) * u s)).sub h0)
        rw [← abs_of_pos (Real.exp_pos (-2 * s)), ← abs_mul]
        refine le_of_tendsto hlim_eu ?_
        filter_upwards [eventually_le_atBot s] with a ha
        exact hftc a ha
      have hΔw_s := hΔw_bd s hs
      have hΔw_e : Real.exp (-2 * s) * |wlin s| ≤ 3 * Cu * Real.exp (2 * s) * M t := by
        have hmul := mul_le_mul_of_nonneg_left hΔw_s (Real.exp_pos (-2 * s)).le
        have hexp_eq : Real.exp (-2 * s) * Real.exp (4 * s) = Real.exp (2 * s) := by
          rw [← Real.exp_add]; congr 1; ring
        calc Real.exp (-2 * s) * |wlin s|
            ≤ Real.exp (-2 * s) * (3 * Cu * Real.exp (4 * s) * M t) := hmul
          _ = 3 * Cu * (Real.exp (-2 * s) * Real.exp (4 * s)) * M t := by ring
          _ = 3 * Cu * Real.exp (2 * s) * M t := by rw [hexp_eq]
      have hexp_st : Real.exp (2 * s) ≤ Real.exp (2 * t) := Real.exp_le_exp.mpr (by linarith)
      have hsum_s : Real.exp (-2 * s) * D s ≤ 8 * Cu * Real.exp (2 * s) * M t := by
        dsimp only [D]
        rw [mul_add]
        linarith
      calc Real.exp (-2 * s) * D s ≤ 8 * Cu * Real.exp (2 * s) * M t := hsum_s
        _ ≤ 8 * Cu * Real.exp (2 * t) * M t := by gcongr; exact hM_nonneg t
        _ ≤ 12 * Cu * Real.exp (2 * t) * M t := by
            have h0 : 0 ≤ Cu * Real.exp (2 * t) * M t :=
              mul_nonneg (mul_nonneg hCu (Real.exp_pos _).le) (hM_nonneg t)
            linarith [h0]
    exact csSup_le ⟨_, ⟨t, le_rfl, rfl⟩⟩ (by rintro x ⟨s, hs, rfl⟩; exact hstep s hs)
  obtain ⟨t₀, ht₀_le, ht₀_small⟩ : ∃ t₀ ≤ T₀, 12 * Cu * Real.exp (2 * t₀) ≤ 1 / 2 := by
    have hlim : Tendsto (fun t : ℝ => 12 * Cu * Real.exp (2 * t)) atBot (𝓝 0) := by
      have h2 : Tendsto (fun t : ℝ => 2 * t) atBot atBot :=
        tendsto_const_mul_atBot_of_pos (by norm_num) |>.mpr tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp h2).const_mul (12 * Cu)
    obtain ⟨T', hT'⟩ :=
      eventually_atBot.mp (hlim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    exact ⟨min T' T₀, min_le_right _ _, hT' _ (min_le_left _ _)⟩
  have hM0 : M t₀ = 0 := by
    have h1 := hcontraction t₀ ht₀_le
    have h2 : 12 * Cu * Real.exp (2 * t₀) * M t₀ ≤ (1 / 2) * M t₀ :=
      mul_le_mul_of_nonneg_right ht₀_small (hM_nonneg t₀)
    linarith [hM_nonneg t₀]
  have h_eq_le : ∀ t ≤ t₀, γ t = (1, 2) := by
    intro t ht
    have h1 := hle_M t t₀ ht ht₀_le
    rw [hM0] at h1
    have hD0 : D t = 0 := by
      have hnonneg : 0 ≤ D t := add_nonneg (abs_nonneg _) (abs_nonneg _)
      nlinarith [Real.exp_pos (-2 * t)]
    have hu0 : u t = 0 := abs_nonpos_iff.mp (by dsimp [D] at hD0; linarith [abs_nonneg (wlin t)])
    have hw0 : wlin t = 0 := abs_nonpos_iff.mp (by dsimp [D] at hD0; linarith [abs_nonneg (u t)])
    ext
    · dsimp [u] at hu0; linarith
    · dsimp [wlin, v] at hw0; linarith [hu0]
  intro t ht
  by_cases hle : t ≤ t₀
  · exact h_eq_le t hle
  · have ht₀t : t₀ ≤ t := le_of_not_ge hle
    have ht₀_mem : t₀ ∈ Ioo (t₀ - 1) (T₀ + 1) := ⟨by linarith, by linarith⟩
    let Ymax : ℝ := max (C * Real.exp (4 * T₀)) 2 + 3
    let B : Set BryantODE.State := Icc (1 - Ymax) (1 + Ymax) ×ˢ Icc (2 - Ymax) (2 + Ymax)
    have hB_conv : Convex ℝ B := (convex_Icc _ _).prod (convex_Icc _ _)
    have hB_cpt : IsCompact B := isCompact_Icc.prod isCompact_Icc
    obtain ⟨Lip, hLip⟩ := ContDiffOn.exists_lipschitzOnWith BryantODE.contDiff_bryantVF.contDiffOn
      (by norm_num) hB_conv hB_cpt
    have hcont₁ : ContinuousOn γ (Icc (t₀ - 1) T₀) :=
      fun s hs => (hγ s hs.2).continuousAt.continuousWithinAt
    have hmem₁ : ∀ s ∈ Ioo (t₀ - 1) T₀, γ s ∈ B := by
      intro s hs
      obtain ⟨hu, hv, _⟩ := hbd_uw s hs.2.le
      have hexp : C * Real.exp (4 * s) ≤ C * Real.exp (4 * T₀) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hs.2])) hC
      have hY : C * Real.exp (4 * s) ≤ Ymax := by
        dsimp [Ymax]
        linarith [le_max_left (C * Real.exp (4 * T₀)) (2 : ℝ)]
      obtain ⟨hu1, hu2⟩ := abs_le.mp (hu.trans hY)
      obtain ⟨hv1, hv2⟩ := abs_le.mp (hv.trans hY)
      exact ⟨⟨by dsimp [u] at hu2; linarith, by dsimp [u] at hu1; linarith⟩,
        ⟨by dsimp [v] at hv1; linarith, by dsimp [v] at hv2; linarith⟩⟩
    have hmem₂ : ∀ s ∈ Ioo (t₀ - 1) T₀, (1, 2) ∈ B := by
      intro _ _
      have hY : 0 ≤ Ymax := by dsimp [Ymax]; linarith [le_max_right (C * Real.exp (4 * T₀)) (2 : ℝ)]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have heqOn := ODE_solution_unique_of_mem_Icc
      (v := fun _ p => BryantODE.bryantVF p) (s := fun _ => B) (K := Lip)
      (fun _ _ => hLip) ⟨by linarith, by linarith⟩ hcont₁
      (fun s hs => hγ s hs.2.le) hmem₁
      continuousOn_const (fun _ _ =>
        (hasDerivAt_const _ ((1 : ℝ), (2 : ℝ))).congr_deriv BryantODE.bryantVF_one_two.symm)
      hmem₂ (h_eq_le t₀ le_rfl)
    exact heqOn ⟨by linarith, ht⟩

private noncomputable def radialTime (w : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ u in (1 : ℝ)..r, (w u)⁻¹

private lemma radialTime_hasDerivAt {w : ℝ → ℝ} (hw_cd : ContDiff ℝ ∞ w)
    (hw_pos : ∀ r, 0 < r → 0 < w r) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (radialTime w) (w r)⁻¹ r := by
  have hcont : ContinuousOn (fun u => (w u)⁻¹) (Ioi 0) :=
    hw_cd.continuous.continuousOn.inv₀ fun u hu => (hw_pos u hu).ne'
  have hsub : uIcc 1 r ⊆ Ioi 0 := fun u hu => by
    rcases le_total 1 r with h | h
    · rw [uIcc_of_le h] at hu; exact lt_of_lt_of_le zero_lt_one hu.1
    · rw [uIcc_of_ge h] at hu; exact lt_of_lt_of_le hr hu.1
  exact intervalIntegral.integral_hasDerivAt_right (hcont.mono hsub).intervalIntegrable
    (hcont.stronglyMeasurableAtFilter isOpen_Ioi r hr)
    (hcont.continuousAt (isOpen_Ioi.mem_nhds hr))

private lemma radialTime_contDiffOn {w : ℝ → ℝ} (hw_cd : ContDiff ℝ ∞ w)
    (hw_pos : ∀ r, 0 < r → 0 < w r) :
    ContDiffOn ℝ ∞ (radialTime w) (Ioi 0) := by
  have hinv_cd : ContDiffOn ℝ ∞ (fun r => (w r)⁻¹) (Ioi 0) :=
    hw_cd.contDiffOn.inv fun r hr => (hw_pos r hr).ne'
  rw [contDiffOn_infty]
  intro k
  induction k with
  | zero =>
    exact contDiffOn_zero.mpr (fun r hr =>
      (radialTime_hasDerivAt hw_cd hw_pos hr).continuousAt.continuousWithinAt)
  | succ k ih =>
    exact contDiffOn_succ_of_hasDerivAt isOpen_Ioi
      (fun r hr => radialTime_hasDerivAt hw_cd hw_pos hr) (hinv_cd.of_le (by simp))

private lemma radialTime_bound_near_zero {w : ℝ → ℝ}
    (hw_cd : ContDiff ℝ ∞ w) (hw_odd : ∀ r, w (-r) = -w r)
    (hw1 : deriv w 0 = 1) (hw_pos : ∀ r, 0 < r → 0 < w r) :
    ∃ δ C : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < C ∧
      (∀ r ∈ Ioc 0 δ, r ≤ C * Real.exp (radialTime w r)) ∧
      Tendsto (radialTime w) (𝓝[>] 0) atBot := by
  have hw0 : w 0 = 0 := by have h0 := hw_odd 0; rw [neg_zero] at h0; linarith
  have hq_cont : Continuous (oddDivId w) := (oddDivId_contDiff hw_cd).continuous
  have hq0 : oddDivId w 0 = 1 := by simp [hw1]
  obtain ⟨δ', hδ', hδ'_mem⟩ := Metric.continuousAt_iff.mp (hq_cont.continuousAt (x := 0))
    (1 / 2) (by norm_num)
  let δ := min (δ' / 2) 1
  have hδ_pos : 0 < δ := lt_min (by positivity) zero_lt_one
  have hδ_le : δ ≤ 1 := min_le_right _ _
  have hq_ge : ∀ u ∈ Icc 0 δ, (1 / 2 : ℝ) ≤ oddDivId w u := by
    intro u hu
    have hdist : dist u 0 < δ' := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
      linarith [hu.2, min_le_left (δ' / 2) 1]
    have h1 := hδ'_mem hdist
    rw [Real.dist_eq, hq0, abs_lt] at h1
    linarith [h1.1]
  let g : ℝ → ℝ := fun r => oddDivId w r - 1
  have hg_cd : ContDiff ℝ ∞ g := (oddDivId_contDiff hw_cd).sub contDiff_const
  have hg_even : ∀ r, g (-r) = g r := fun r => by simp [g, oddDivId_even hw_cd hw_odd r]
  have hg0 : g 0 = 0 := by simp [g, hq0]
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) δ)).exists_bound_of_continuousOn
    (evenDivSq_contDiff hg_cd).continuous.continuousOn
  let M' := max M 0
  have hM' : 0 ≤ M' := le_max_right _ _
  have hdiff_le : ∀ u ∈ Icc 0 δ, u ≠ 0 → u⁻¹ - (w u)⁻¹ ≤ 2 * M' * δ := by
    intro u hu hu0
    have hu_pos : 0 < u := lt_of_le_of_ne hu.1 hu0.symm
    have hq_u := hq_ge u hu
    have hw_mul : u * oddDivId w u = w u := mul_oddDivId_eq hw_cd hw0 u
    have hg_sq : u ^ 2 * evenDivSq g u = oddDivId w u - 1 :=
      sq_mul_evenDivSq_eq hg_cd hg_even hg0 u
    have hbd_e : evenDivSq g u ≤ M' := by
      have := hM u hu
      rw [Real.norm_eq_abs] at this
      exact (le_abs_self _).trans (this.trans (le_max_left _ _))
    have hwu_ge : u / 2 ≤ w u := by rw [← hw_mul]; nlinarith
    have hnum : w u - u ≤ M' * u ^ 3 := by
      calc w u - u = u * (oddDivId w u - 1) := by rw [← hw_mul]; ring
        _ = u * (u ^ 2 * evenDivSq g u) := by rw [hg_sq]
        _ = u ^ 3 * evenDivSq g u := by ring
        _ ≤ u ^ 3 * M' := mul_le_mul_of_nonneg_left hbd_e (pow_nonneg hu_pos.le 3)
        _ = M' * u ^ 3 := by ring
    have hden : u ^ 2 / 2 ≤ u * w u := by nlinarith
    have hinv_eq : u⁻¹ - (w u)⁻¹ = (w u - u) / (u * w u) := by
      field_simp [hu_pos.ne', (hw_pos u hu_pos).ne']
    rw [hinv_eq]
    calc (w u - u) / (u * w u)
        ≤ (M' * u ^ 3) / (u ^ 2 / 2) := by
          refine div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 2 * M' * u := by field_simp [hu_pos.ne']
      _ ≤ 2 * M' * δ := by gcongr; exact hu.2
  have hdiff_ge : ∀ u ∈ Icc 0 δ, u ≠ 0 → (w u)⁻¹ - u⁻¹ ≤ 2 * M' * δ := by
    intro u hu hu0
    have hu_pos : 0 < u := lt_of_le_of_ne hu.1 hu0.symm
    have hq_u := hq_ge u hu
    have hw_mul : u * oddDivId w u = w u := mul_oddDivId_eq hw_cd hw0 u
    have hg_sq : u ^ 2 * evenDivSq g u = oddDivId w u - 1 :=
      sq_mul_evenDivSq_eq hg_cd hg_even hg0 u
    have hbd_e : -evenDivSq g u ≤ M' := by
      have := hM u hu
      rw [Real.norm_eq_abs] at this
      exact (neg_le_abs _).trans (this.trans (le_max_left _ _))
    have hwu_ge : u / 2 ≤ w u := by rw [← hw_mul]; nlinarith
    have hnum : u - w u ≤ M' * u ^ 3 := by
      have hg_sq' : 1 - oddDivId w u = u ^ 2 * (-evenDivSq g u) := by linarith [hg_sq]
      calc u - w u = u * (1 - oddDivId w u) := by rw [← hw_mul]; ring
        _ = u * (u ^ 2 * (-evenDivSq g u)) := by rw [hg_sq']
        _ = u ^ 3 * (-evenDivSq g u) := by ring
        _ ≤ u ^ 3 * M' := mul_le_mul_of_nonneg_left hbd_e (pow_nonneg hu_pos.le 3)
        _ = M' * u ^ 3 := by ring
    have hden : u ^ 2 / 2 ≤ u * w u := by nlinarith
    have hinv_eq : (w u)⁻¹ - u⁻¹ = (u - w u) / (u * w u) := by
      field_simp [hu_pos.ne', (hw_pos u hu_pos).ne']
    rw [hinv_eq]
    calc (u - w u) / (u * w u)
        ≤ (M' * u ^ 3) / (u ^ 2 / 2) := by
          refine div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 2 * M' * u := by field_simp [hu_pos.ne']
      _ ≤ 2 * M' * δ := by gcongr; exact hu.2
  let C0 : ℝ := Real.exp (Real.log δ - radialTime w δ + 2 * M' * δ ^ 2)
  have hC0 : 0 < C0 := Real.exp_pos _
  let C_up : ℝ := Real.exp (radialTime w δ - Real.log δ + 2 * M' * δ ^ 2)
  have hC_up : 0 < C_up := Real.exp_pos _
  have hbd_r_both : ∀ r ∈ Ioc 0 δ,
      r ≤ C0 * Real.exp (radialTime w r) ∧ Real.exp (radialTime w r) ≤ C_up * r := by
    intro r hr
    have hcont_inv : ContinuousOn (fun u : ℝ => u⁻¹) (Icc r δ) :=
      continuousOn_id.inv₀ fun u hu => (lt_of_lt_of_le hr.1 hu.1).ne'
    have hcont_w : ContinuousOn (fun u : ℝ => (w u)⁻¹) (Icc r δ) :=
      hw_cd.continuous.continuousOn.inv₀ fun u hu => (hw_pos u (lt_of_lt_of_le hr.1 hu.1)).ne'
    have hint1 : IntervalIntegrable (fun u : ℝ => u⁻¹) volume r δ :=
      (uIcc_of_le hr.2 ▸ hcont_inv).intervalIntegrable
    have hint2 : IntervalIntegrable (fun u : ℝ => (w u)⁻¹) volume r δ :=
      (uIcc_of_le hr.2 ▸ hcont_w).intervalIntegrable
    have hmono1 : ∫ u in r..δ, (u⁻¹ - (w u)⁻¹) ≤ ∫ _ in r..δ, 2 * M' * δ := by
      refine intervalIntegral.integral_mono_on hr.2 (hint1.sub hint2) intervalIntegrable_const ?_
      intro u hu
      exact hdiff_le u ⟨hr.1.le.trans hu.1, hu.2⟩ (lt_of_lt_of_le hr.1 hu.1).ne'
    have hmono2 : ∫ u in r..δ, ((w u)⁻¹ - u⁻¹) ≤ ∫ _ in r..δ, 2 * M' * δ := by
      refine intervalIntegral.integral_mono_on hr.2 (hint2.sub hint1) intervalIntegrable_const ?_
      intro u hu
      exact hdiff_ge u ⟨hr.1.le.trans hu.1, hu.2⟩ (lt_of_lt_of_le hr.1 hu.1).ne'
    have hlog : ∫ u in r..δ, u⁻¹ = Real.log δ - Real.log r :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu => by
          have hu_pos : 0 < u := by
            rw [uIcc_of_le hr.2] at hu
            exact lt_of_lt_of_le hr.1 hu.1
          exact Real.hasDerivAt_log hu_pos.ne')
        hint1
    have hw_int : ∫ u in r..δ, (w u)⁻¹ = radialTime w δ - radialTime w r := by
      have h1_inv : IntervalIntegrable (fun u => (w u)⁻¹) volume 1 r := by
        refine (hw_cd.continuous.continuousOn.inv₀ fun u hu => ?_).intervalIntegrable
        rcases le_total 1 r with h | h
        · rw [uIcc_of_le h] at hu; exact (hw_pos u (by linarith [hu.1])).ne'
        · rw [uIcc_of_ge h] at hu; exact (hw_pos u (lt_of_lt_of_le hr.1 hu.1)).ne'
      have h1_δ : IntervalIntegrable (fun u => (w u)⁻¹) volume 1 δ := by
        refine (hw_cd.continuous.continuousOn.inv₀ fun u hu => ?_).intervalIntegrable
        rcases le_total 1 δ with h | h
        · rw [uIcc_of_le h] at hu; exact (hw_pos u (by linarith [hu.1])).ne'
        · rw [uIcc_of_ge h] at hu; exact (hw_pos u (lt_of_lt_of_le hδ_pos hu.1)).ne'
      have hsplit := intervalIntegral.integral_add_adjacent_intervals h1_inv hint2
      dsimp only [radialTime]
      linarith [h1_δ]
    have hconst : ∫ _ in r..δ, (2 * M' * δ) = 2 * M' * δ * (δ - r) := by
      simp [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [intervalIntegral.integral_sub hint1 hint2, hlog, hw_int, hconst] at hmono1
    rw [intervalIntegral.integral_sub hint2 hint1, hlog, hw_int, hconst] at hmono2
    have hprod_le : 2 * M' * δ * (δ - r) ≤ 2 * M' * δ ^ 2 := by
      have h0 : 0 ≤ 2 * M' * δ * r :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM') hδ_pos.le) hr.1.le
      linarith [show 2 * M' * δ * (δ - r) = 2 * M' * δ ^ 2 - 2 * M' * δ * r by ring]
    constructor
    · have hle_exp :
          Real.log r - radialTime w r ≤ Real.log δ - radialTime w δ + 2 * M' * δ ^ 2 := by
        linarith [hmono2, hprod_le]
      have h1 := Real.exp_le_exp.mpr hle_exp
      rw [Real.exp_sub, Real.exp_log hr.1] at h1
      exact (div_le_iff₀ (Real.exp_pos _)).mp h1
    · have hle_exp :
          radialTime w r - Real.log r ≤ radialTime w δ - Real.log δ + 2 * M' * δ ^ 2 := by
        linarith [hmono1, hprod_le]
      have h1 := Real.exp_le_exp.mpr hle_exp
      rw [Real.exp_sub, Real.exp_log hr.1] at h1
      exact (div_le_iff₀ hr.1).mp h1
  refine ⟨δ, C0, hδ_pos, hδ_le, hC0, fun r hr => (hbd_r_both r hr).1, ?_⟩
  rw [tendsto_atBot]
  intro B
  have h1 : Tendsto (fun r : ℝ => Real.log (C_up * r)) (𝓝[>] 0) atBot := by
    refine Real.tendsto_log_nhdsNE_zero.comp ?_
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun r : ℝ => C_up * r) 0 :=
        (continuous_const.mul continuous_id).continuousAt
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact (mul_pos hC_up hr).ne'
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hδ_pos), self_mem_nhdsWithin,
    h1.eventually (eventually_le_atBot B)] with r hr_lt hr_pos hlogB
  have hr_pos' : 0 < r := hr_pos
  have hr_lt' : r < δ := hr_lt
  have hle := (hbd_r_both r ⟨hr_pos', hr_lt'.le⟩).2
  have hlog : radialTime w r ≤ Real.log (C_up * r) := by
    rw [← Real.log_exp (radialTime w r)]
    exact Real.log_le_log (Real.exp_pos _) hle
  exact hlog.trans hlogB

private lemma radialTime_inv_exists {w : ℝ → ℝ}
    (hw_cd : ContDiff ℝ ∞ w) (hw_odd : ∀ r, w (-r) = -w r)
    (hw1 : deriv w 0 = 1) (hw_pos : ∀ r, 0 < r → 0 < w r) :
    ∃ (I : Set ℝ) (rOfT : ℝ → ℝ),
      I = radialTime w '' Ioi 0 ∧
      IsOpen I ∧ (0 : ℝ) ∈ I ∧
      (∀ t ∈ I, ∀ s ≤ t, s ∈ I) ∧
      ContDiffOn ℝ ∞ rOfT I ∧
      (∀ t ∈ I, 0 < rOfT t ∧ radialTime w (rOfT t) = t) ∧
      (∀ r, 0 < r → rOfT (radialTime w r) = r) ∧
      (∀ t ∈ I, HasDerivAt rOfT (w (rOfT t)) t) ∧
      StrictMonoOn rOfT I ∧
      Tendsto rOfT atBot (𝓝 0) := by
  obtain ⟨rOfT, hI_open, hr_cd, hrf, hr_mem, hr_der⟩ :=
    contDiffOn_strictMono_inv isOpen_Ioi (convex_Ioi (0 : ℝ))
      (radialTime_contDiffOn hw_cd hw_pos)
      (fun r hr => by
        rw [(radialTime_hasDerivAt hw_cd hw_pos hr).deriv]
        exact inv_pos.mpr (hw_pos r hr))
  obtain ⟨δ, C0, hδ_pos, _, hC0, hbd_r, hlim_bot⟩ :=
    radialTime_bound_near_zero hw_cd hw_odd hw1 hw_pos
  let I := radialTime w '' Ioi 0
  have h0_mem : (0 : ℝ) ∈ I := ⟨1, zero_lt_one, by simp [radialTime]⟩
  have hI_down : ∀ t ∈ I, ∀ s ≤ t, s ∈ I := by
    intro t ⟨r₂, hr₂, ht⟩ s hst
    subst ht
    rcases eq_or_lt_of_le hst with rfl | hlt
    · exact ⟨r₂, hr₂, rfl⟩
    · have hIoo : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 r₂ :=
        inter_mem_nhdsWithin _ (Iio_mem_nhds hr₂)
      obtain ⟨r₁, hr₁_mem, hr₁_lt⟩ :=
        (hIoo.and (hlim_bot.eventually (eventually_lt_atBot s))).exists
      have hsub : Icc r₁ r₂ ⊆ Ioi 0 := fun u hu => lt_of_lt_of_le hr₁_mem.1 hu.1
      have hcont : ContinuousOn (radialTime w) (Icc r₁ r₂) :=
        (radialTime_contDiffOn hw_cd hw_pos).continuousOn.mono hsub
      obtain ⟨r, hr_icc, hr_eq⟩ := intermediate_value_Icc hr₁_mem.2.le hcont
        ⟨hr₁_lt.le, hst⟩
      exact ⟨r, hsub hr_icc, hr_eq⟩
  have hr_deriv : ∀ t ∈ I, HasDerivAt rOfT (w (rOfT t)) t := by
    intro t ht
    have h := hr_der t ht
    have hrp : 0 < rOfT t := (hr_mem t ht).1
    rw [(radialTime_hasDerivAt hw_cd hw_pos hrp).deriv, inv_inv] at h
    exact h
  have hr_mono : StrictMonoOn rOfT I := by
    intro t₁ ht₁ t₂ ht₂ hlt
    by_contra hle
    have hge : rOfT t₂ ≤ rOfT t₁ := le_of_not_gt hle
    have hmono_t : StrictMonoOn (radialTime w) (Ioi 0) :=
      strictMonoOn_of_deriv_pos (convex_Ioi 0) (radialTime_contDiffOn hw_cd hw_pos).continuousOn
        (fun r hr => by
          rw [interior_Ioi] at hr
          rw [(radialTime_hasDerivAt hw_cd hw_pos hr).deriv]
          exact inv_pos.mpr (hw_pos r hr))
    rcases lt_or_eq_of_le hge with hlt' | heq
    · have := hmono_t (hr_mem t₂ ht₂).1 (hr_mem t₁ ht₁).1 hlt'
      rw [(hr_mem t₁ ht₁).2, (hr_mem t₂ ht₂).2] at this
      linarith
    · have : t₂ = t₁ := by rw [← (hr_mem t₂ ht₂).2, heq, (hr_mem t₁ ht₁).2]
      linarith
  have hr_bot : Tendsto rOfT atBot (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let r_lim := min (min δ (ε / 2)) 1
    have hr_lim_pos : 0 < r_lim := by positivity
    let T_lim := min 0 (radialTime w r_lim)
    rw [eventually_atBot]
    refine ⟨T_lim, fun t ht => ?_⟩
    have ht_mem : t ∈ I := hI_down 0 h0_mem t (ht.trans (min_le_left _ _))
    have ht_lt : radialTime w (rOfT t) ≤ radialTime w r_lim := by
      rw [(hr_mem t ht_mem).2]
      exact ht.trans (min_le_right _ _)
    have hr_le : rOfT t ≤ r_lim := by
      by_contra hgt
      have hmono_t : StrictMonoOn (radialTime w) (Ioi 0) :=
        strictMonoOn_of_deriv_pos (convex_Ioi 0) (radialTime_contDiffOn hw_cd hw_pos).continuousOn
          (fun r hr => by
            rw [interior_Ioi] at hr
            rw [(radialTime_hasDerivAt hw_cd hw_pos hr).deriv]
            exact inv_pos.mpr (hw_pos r hr))
      have := hmono_t hr_lim_pos (hr_mem t ht_mem).1 (lt_of_not_ge hgt)
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_pos (hr_mem t ht_mem).1]
    exact hr_le.trans_lt (lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith))
  exact ⟨I, rOfT, rfl, hI_open, h0_mem, hI_down, hr_cd, hr_mem, fun r hr => hrf r hr,
    hr_deriv, hr_mono, hr_bot⟩

private lemma radial_soliton_c_neg_blowup_false
    {w : ℝ → ℝ} (hw_cd : ContDiff ℝ ∞ w) (hw_pos : ∀ r, 0 < r → 0 < w r)
    {I : Set ℝ} {rOfT : ℝ → ℝ} {γ : ℝ → BryantODE.State} {T₀ Tmax : ℝ}
    (hI_eq : I = radialTime w '' Ioi 0) (hI_eq_Iio : I = Iio Tmax)
    (hr_cd : ContDiffOn ℝ ∞ rOfT I)
    (hr_mem : ∀ t ∈ I, 0 < rOfT t ∧ radialTime w (rOfT t) = t)
    (hr_inv : ∀ r, 0 < r → rOfT (radialTime w r) = r)
    (hr_deriv : ∀ t ∈ I, HasDerivAt rOfT (w (rOfT t)) t)
    (hr_mono : StrictMonoOn rOfT I)
    (hγ_der : ∀ t ∈ I, HasDerivAt γ (BryantODE.bryantVF (γ t)) t)
    (hγ_cont : ContinuousOn γ I)
    (hγ_fst : ∀ t, (γ t).1 = deriv w (rOfT t))
    (hx_ne_I : ∀ s ∈ I, (γ s).1 ≠ 0)
    (hright_I : ∀ t ∈ I, T₀ ≤ t → 1 < (γ t).1 ∧ (γ t).2 < 2)
    (hx_unbdd : ∀ M : ℝ, ∃ t ∈ Ico T₀ Tmax, M < (γ t).1) : False := by
  obtain ⟨t₁, ht₁_mem, ht₁_ge2⟩ := hx_unbdd 2
  have hx_ge2 : ∀ t ∈ Ico t₁ Tmax, 2 ≤ (γ t).1 := by
    intro t ht
    have hIcc_I : Icc t₁ t ⊆ I := fun s hs => hI_eq_Iio ▸ (hs.2.trans_lt ht.2)
    have hx_mono : MonotoneOn (fun s => (γ s).1) (Icc t₁ t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc t₁ t)
        (continuous_fst.continuousOn.comp (hγ_cont.mono hIcc_I) (mapsTo_univ _ _))
        (fun s hs => ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
          (hγ_der s (hIcc_I (interior_subset hs)))).differentiableAt.differentiableWithinAt)
        (fun s hs => ?_)
      have hs' : s ∈ Ioo t₁ t := by rw [interior_Icc] at hs; exact hs
      have hds : HasDerivAt (fun s => (γ s).1) (BryantODE.bryantVF (γ s)).1 s :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
          (hγ_der s (hIcc_I (interior_subset hs)))
      rw [hds.deriv, BryantODE.bryantVF_fst]
      have hbg := hright_I s (hI_eq_Iio ▸ (hs'.2.trans ht.2)) (ht₁_mem.1.trans hs'.1.le)
      have hform : (γ s).1 * ((γ s).1 - (γ s).2) + 1 =
          ((γ s).1 - 1) ^ 2 + (γ s).1 * (2 - (γ s).2) := by ring
      rw [hform]
      nlinarith only [hbg.1, hbg.2]
    exact ht₁_ge2.le.trans (hx_mono ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1)
  have hy_nonpos_ex : ∃ t₂ ∈ Ico t₁ Tmax, (γ t₂).2 ≤ 0 := by
    by_contra hpos_y
    push Not at hpos_y
    let phi := fun s => (γ s).2 + (1 / 2 : ℝ) * (γ s).1
    have hanti : ∀ t ∈ Ico t₁ Tmax, phi t ≤ phi t₁ := by
      intro t ht
      have hIcc_I : Icc t₁ t ⊆ I := fun s hs => hI_eq_Iio ▸ (hs.2.trans_lt ht.2)
      have hphi_anti : AntitoneOn phi (Icc t₁ t) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc t₁ t)
          ((continuous_snd.continuousOn.comp (hγ_cont.mono hIcc_I) (mapsTo_univ _ _)).add
            (continuousOn_const.mul (continuous_fst.continuousOn.comp
              (hγ_cont.mono hIcc_I) (mapsTo_univ _ _))))
          (fun s hs => (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
            (hγ_der s (hIcc_I (interior_subset hs)))).add
            (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
              (hγ_der s (hIcc_I (interior_subset hs)))).const_mul (1 / 2))).differentiableAt
              |>.differentiableWithinAt)
          (fun s hs => ?_)
        have hs' : s ∈ Ioo t₁ t := by rw [interior_Icc] at hs; exact hs
        have hs_mem : s ∈ Ico t₁ Tmax := ⟨hs'.1.le, hs'.2.trans ht.2⟩
        have hs_r := hright_I s (hI_eq_Iio ▸ hs_mem.2) (ht₁_mem.1.trans hs_mem.1)
        have hx2 := hx_ge2 s hs_mem
        have hy0 := hpos_y s hs_mem
        have hds : HasDerivAt phi
            ((BryantODE.bryantVF (γ s)).2 + (1 / 2 : ℝ) * (BryantODE.bryantVF (γ s)).1) s :=
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
            (hγ_der s (hIcc_I (interior_subset hs)))).add
            (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
              (hγ_der s (hIcc_I (interior_subset hs)))).const_mul (1 / 2))
        rw [hds.deriv, BryantODE.bryantVF_fst, BryantODE.bryantVF_snd]
        nlinarith only [hx2, hy0, hs_r.2]
      exact hphi_anti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
    obtain ⟨t_big, ht_big_mem, ht_big_x⟩ := hx_unbdd (2 * (phi t₁ + 1))
    by_cases hle_t : t₁ ≤ t_big
    · have := hanti t_big ⟨hle_t, ht_big_mem.2⟩
      have hy0 := hpos_y t_big ⟨hle_t, ht_big_mem.2⟩
      dsimp [phi] at this ht_big_x
      linarith only [this, hy0, ht_big_x]
    · have hx_mono : MonotoneOn (fun s => (γ s).1) (Icc t_big t₁) := by
        have hIcc_I : Icc t_big t₁ ⊆ I := fun s hs => hI_eq_Iio ▸ (hs.2.trans_lt ht₁_mem.2)
        refine monotoneOn_of_deriv_nonneg (convex_Icc t_big t₁)
          (continuous_fst.continuousOn.comp (hγ_cont.mono hIcc_I) (mapsTo_univ _ _))
          (fun s hs => ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
            (hγ_der s (hIcc_I (interior_subset hs)))).differentiableAt.differentiableWithinAt)
          (fun s hs => ?_)
        have hs' : s ∈ Ioo t_big t₁ := by rw [interior_Icc] at hs; exact hs
        have hds : HasDerivAt (fun s => (γ s).1) (BryantODE.bryantVF (γ s)).1 s :=
          (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
            (hγ_der s (hIcc_I (interior_subset hs)))
        rw [hds.deriv, BryantODE.bryantVF_fst]
        have hbg := hright_I s (hI_eq_Iio ▸ (hs'.2.trans ht₁_mem.2))
          (ht_big_mem.1.trans hs'.1.le)
        have hform : (γ s).1 * ((γ s).1 - (γ s).2) + 1 =
            ((γ s).1 - 1) ^ 2 + (γ s).1 * (2 - (γ s).2) := by ring
        rw [hform]
        nlinarith only [hbg.1, hbg.2]
      have hlt := le_of_not_ge hle_t
      have hx_t1 : (γ t_big).1 ≤ (γ t₁).1 := hx_mono ⟨le_rfl, hlt⟩ ⟨hlt, le_rfl⟩ hlt
      have := hanti t₁ ⟨le_rfl, ht₁_mem.2⟩
      have hy0 := hpos_y t₁ ⟨le_rfl, ht₁_mem.2⟩
      dsimp [phi] at this ht_big_x
      linarith only [this, hy0, ht_big_x, hx_t1]
  obtain ⟨t₂, ht₂_mem, ht₂_y⟩ := hy_nonpos_ex
  have hx_ge2_t₂ : ∀ t ∈ Ico t₂ Tmax, 2 ≤ (γ t).1 := fun t ht =>
    hx_ge2 t ⟨ht₂_mem.1.trans ht.1, ht.2⟩
  have hy_nonpos : ∀ t ∈ Ico t₂ Tmax, (γ t).2 ≤ 0 := by
    intro t ht
    have hIcc_I : Icc t₂ t ⊆ I := fun s hs => hI_eq_Iio ▸ (hs.2.trans_lt ht.2)
    have hy_anti : AntitoneOn (fun s => (γ s).2) (Icc t₂ t) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc t₂ t)
        (continuous_snd.continuousOn.comp (hγ_cont.mono hIcc_I) (mapsTo_univ _ _))
        (fun s hs => ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
          (hγ_der s (hIcc_I (interior_subset hs)))).differentiableAt.differentiableWithinAt)
        (fun s hs => ?_)
      have hs' : s ∈ Ioo t₂ t := by rw [interior_Icc] at hs; exact hs
      have hds : HasDerivAt (fun s => (γ s).2) (BryantODE.bryantVF (γ s)).2 s :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
          (hγ_der s (hIcc_I (interior_subset hs)))
      rw [hds.deriv, BryantODE.bryantVF_snd]
      have hbg := hright_I s (hI_eq_Iio ▸ (hs'.2.trans ht.2))
        ((ht₁_mem.1.trans ht₂_mem.1).trans hs'.1.le)
      nlinarith only [hbg.1, hbg.2]
    exact (hy_anti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1).trans ht₂_y
  let q : ℝ → ℝ := fun s => -(γ s).2 / (γ s).1
  have hq_der : ∀ s ∈ I,
      HasDerivAt q ((γ s).1 * (2 - q s ^ 2) - q s / (γ s).1) s := by
    intro s hs
    have hx_ne : (γ s).1 ≠ 0 := hx_ne_I s hs
    have hx_d : HasDerivAt (fun s => (γ s).1) (BryantODE.bryantVF (γ s)).1 s :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hγ_der s hs)
    have hy_d : HasDerivAt (fun s => (γ s).2) (BryantODE.bryantVF (γ s)).2 s :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hγ_der s hs)
    have hdiv := hy_d.neg.div hx_d hx_ne
    refine hdiv.congr_deriv ?_
    change (-(BryantODE.bryantVF (γ s)).2 * (γ s).1 -
      (-(γ s).2) * (BryantODE.bryantVF (γ s)).1) / (γ s).1 ^ 2 = _
    simp only [BryantODE.bryantVF_fst, BryantODE.bryantVF_snd, q]
    field_simp [hx_ne]
    ring
  have hq_ge_half_ex : ∃ t₃ ∈ Ico t₂ Tmax, 1 / 2 ≤ q t₃ := by
    by_contra hlt_half
    push Not at hlt_half
    let psi : ℝ → ℝ := fun s => q s - (1 / 2 : ℝ) * Real.log (γ s).1
    have hmono_psi : ∀ t ∈ Ico t₂ Tmax, psi t₂ ≤ psi t := by
      intro t ht
      have hIcc_I : Icc t₂ t ⊆ I := fun s hs => hI_eq_Iio ▸ (hs.2.trans_lt ht.2)
      have hpsi_mono : MonotoneOn psi (Icc t₂ t) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc t₂ t) ?_ ?_ ?_
        · have hx_cont : ContinuousOn (fun s => (γ s).1) (Icc t₂ t) :=
            continuous_fst.continuousOn.comp (hγ_cont.mono hIcc_I) (mapsTo_univ _ _)
          have hy_cont : ContinuousOn (fun s => (γ s).2) (Icc t₂ t) :=
            continuous_snd.continuousOn.comp (hγ_cont.mono hIcc_I) (mapsTo_univ _ _)
          have hq_c : ContinuousOn q (Icc t₂ t) :=
            hy_cont.neg.div hx_cont fun s hs =>
              by linarith only [hx_ge2_t₂ s ⟨hs.1, hs.2.trans_lt ht.2⟩]
          have hlog_c : ContinuousOn (fun s => (1 / 2 : ℝ) * Real.log (γ s).1) (Icc t₂ t) :=
            continuousOn_const.mul (hx_cont.log fun s hs =>
              by linarith only [hx_ge2_t₂ s ⟨hs.1, hs.2.trans_lt ht.2⟩])
          exact hq_c.sub hlog_c
        · intro s hs
          have hs' : s ∈ Ioo t₂ t := by rw [interior_Icc] at hs; exact hs
          have hs_mem : s ∈ Ico t₂ Tmax := ⟨hs'.1.le, hs'.2.trans ht.2⟩
          have hx_pos : 0 < (γ s).1 := by linarith only [hx_ge2_t₂ s hs_mem]
          have hq_d := hq_der s (hIcc_I (interior_subset hs))
          have hx_d := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
            (hγ_der s (hIcc_I (interior_subset hs)))
          have hl_d := (Real.hasDerivAt_log hx_pos.ne').comp s hx_d
          exact (hq_d.sub (hl_d.const_mul (1 / 2))).differentiableAt.differentiableWithinAt
        · intro s hs
          have hs' : s ∈ Ioo t₂ t := by rw [interior_Icc] at hs; exact hs
          have hs_mem : s ∈ Ico t₂ Tmax := ⟨hs'.1.le, hs'.2.trans ht.2⟩
          have hx_2 := hx_ge2_t₂ s hs_mem
          have hy_0 := hy_nonpos s hs_mem
          have hq_nn : 0 ≤ q s := div_nonneg (neg_nonneg.mpr hy_0) (by linarith only [hx_2])
          have hq_lt := hlt_half s hs_mem
          have hq_d := hq_der s (hIcc_I (interior_subset hs))
          have hx_d : HasDerivAt (fun s => (γ s).1) (BryantODE.bryantVF (γ s)).1 s :=
            (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
              (hγ_der s (hIcc_I (interior_subset hs)))
          have hl_d := (Real.hasDerivAt_log (by linarith only [hx_2] : (γ s).1 ≠ 0)).comp s hx_d
          have hpsi_d : HasDerivAt psi
              (((γ s).1 * (2 - q s ^ 2) - q s / (γ s).1) -
                (1 / 2 : ℝ) * ((γ s).1⁻¹ * (BryantODE.bryantVF (γ s)).1)) s :=
            hq_d.sub (hl_d.const_mul (1 / 2))
          rw [hpsi_d.deriv, BryantODE.bryantVF_fst]
          have h1 : (γ s).1 * ((γ s).1 - (γ s).2) + 1 =
              (γ s).1 ^ 2 * (1 + q s) + 1 := by
            dsimp [q]; field_simp [(by linarith only [hx_2] : (γ s).1 ≠ 0)]; ring
          rw [h1]
          have hq_sq : q s ^ 2 ≤ 1 / 4 := by nlinarith only [hq_nn, hq_lt]
          have hq_div : q s / (γ s).1 ≤ 1 / 4 := by
            rw [div_le_iff₀ (by linarith only [hx_2])]; linarith only [hq_lt, hx_2]
          have hinv_le : (1 : ℝ) / (2 * (γ s).1) ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by linarith only [hx_2]) (by norm_num)]; linarith only [hx_2]
          have h_x_term : (1 / 2 : ℝ) * (((γ s).1 ^ 2 * (1 + q s) + 1) * (γ s).1⁻¹) ≤
              (3 / 4 : ℝ) * (γ s).1 + 1 / 4 := by
            have heq : (1 / 2 : ℝ) * (((γ s).1 ^ 2 * (1 + q s) + 1) * (γ s).1⁻¹) =
                (1 / 2) * (1 + q s) * (γ s).1 + 1 / (2 * (γ s).1) := by
              field_simp [(by linarith only [hx_2] : (γ s).1 ≠ 0)]
            rw [heq]
            nlinarith only [hq_lt, hx_2, hinv_le]
          nlinarith only [hx_2, hq_sq, hq_div, h_x_term]
      exact hpsi_mono ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
    obtain ⟨t_big, ht_big_mem, ht_big_x⟩ :=
      hx_unbdd (Real.exp (2 * (1 / 2 - psi t₂ + 1)))
    have hx_t2_big : (γ t_big).1 ≤ (γ t₂).1 ∨ t₂ ≤ t_big := by
      by_cases hle : t₂ ≤ t_big
      · exact Or.inr hle
      · left
        have hlt := le_of_not_ge hle
        have hIcc_I : Icc t_big t₂ ⊆ I := fun s hs => hI_eq_Iio ▸ (hs.2.trans_lt ht₂_mem.2)
        have hx_mono : MonotoneOn (fun s => (γ s).1) (Icc t_big t₂) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc t_big t₂)
            (continuous_fst.continuousOn.comp (hγ_cont.mono hIcc_I) (mapsTo_univ _ _))
            (fun s hs => ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
              (hγ_der s (hIcc_I (interior_subset hs)))).differentiableAt.differentiableWithinAt)
            (fun s hs => ?_)
          have hs' : s ∈ Ioo t_big t₂ := by rw [interior_Icc] at hs; exact hs
          have hds : HasDerivAt (fun s => (γ s).1) (BryantODE.bryantVF (γ s)).1 s :=
            (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
              (hγ_der s (hIcc_I (interior_subset hs)))
          rw [hds.deriv, BryantODE.bryantVF_fst]
          have hbg := hright_I s (hI_eq_Iio ▸ (hs'.2.trans ht₂_mem.2))
            (ht_big_mem.1.trans hs'.1.le)
          have hform : (γ s).1 * ((γ s).1 - (γ s).2) + 1 =
              ((γ s).1 - 1) ^ 2 + (γ s).1 * (2 - (γ s).2) := by ring
          rw [hform]
          nlinarith only [hbg.1, hbg.2]
        exact hx_mono ⟨le_rfl, hlt⟩ ⟨hlt, le_rfl⟩ hlt
    rcases hx_t2_big with hle_x | hge_t
    · have hle_m := hmono_psi t₂ ⟨le_rfl, ht₂_mem.2⟩
      have hlog_ge' : 2 * (1 / 2 - psi t₂ + 1) < Real.log (γ t₂).1 := by
        rw [← Real.log_exp (2 * (1 / 2 - psi t₂ + 1))]
        exact Real.log_lt_log (Real.exp_pos _) (ht_big_x.trans_le hle_x)
      have hq_lt := hlt_half t₂ ⟨le_rfl, ht₂_mem.2⟩
      dsimp [psi] at hle_m hlog_ge'
      linarith only [hle_m, hlog_ge', hq_lt]
    · have hle_m := hmono_psi t_big ⟨hge_t, ht_big_mem.2⟩
      have hlog_ge' : 2 * (1 / 2 - psi t₂ + 1) < Real.log (γ t_big).1 := by
        rw [← Real.log_exp (2 * (1 / 2 - psi t₂ + 1))]
        exact Real.log_lt_log (Real.exp_pos _) ht_big_x
      have hq_lt := hlt_half t_big ⟨hge_t, ht_big_mem.2⟩
      dsimp [psi] at hle_m hlog_ge'
      linarith only [hle_m, hlog_ge', hq_lt]
  obtain ⟨t₃, ht₃_mem, ht₃_q⟩ := hq_ge_half_ex
  have hq_ge_half : ∀ t ∈ Ico t₃ Tmax, 1 / 2 ≤ q t := by
    intro t ht
    by_contra hlt_q
    let S' : Set ℝ := { s ∈ Icc t₃ t | 1 / 2 ≤ q s }
    let τ := sSup S'
    have hτ_bdd : BddAbove S' := ⟨t, fun _ hs => hs.1.2⟩
    have hτ_ne : S'.Nonempty := ⟨t₃, ⟨le_rfl, ht.1⟩, ht₃_q⟩
    have hτ_ge : t₃ ≤ τ := le_csSup hτ_bdd ⟨⟨le_rfl, ht.1⟩, ht₃_q⟩
    have hτ_le : τ ≤ t := csSup_le hτ_ne fun _ hs => hs.1.2
    have hτ_mem : τ ∈ I := hI_eq_Iio ▸ (hτ_le.trans_lt ht.2)
    have hq_τ_ge : 1 / 2 ≤ q τ := by
      by_contra hlt'
      have hq_cont : ContinuousAt q τ := (hq_der τ hτ_mem).continuousAt
      have hopen : { s : ℝ | q s < 1 / 2 } ∈ 𝓝 τ :=
        hq_cont.preimage_mem_nhds (Iio_mem_nhds (lt_of_not_ge hlt'))
      obtain ⟨ε, hε, hε_mem⟩ := Metric.mem_nhds_iff.mp hopen
      obtain ⟨s, hs_S, hs_gt⟩ := exists_lt_of_lt_csSup hτ_ne (by linarith only [hε] : τ - ε < τ)
      have hdist : dist s τ < ε := by
        rw [Real.dist_eq, abs_lt]
        have hle_sup := le_csSup hτ_bdd hs_S
        constructor <;> linarith only [hs_gt, hle_sup]
      have hqs : q s < 1 / 2 := hε_mem hdist
      linarith only [hs_S.2, hqs]
    have hτ_lt : τ < t := by
      rcases eq_or_lt_of_le hτ_le with hτ_eq | hlt
      · rw [hτ_eq] at hq_τ_ge; exact False.elim (hlt_q hq_τ_ge)
      · exact hlt
    have hq_τ_le : q τ ≤ 1 / 2 := by
      by_contra hgt'
      have hq_cont : ContinuousAt q τ := (hq_der τ hτ_mem).continuousAt
      have hopen : { s : ℝ | 1 / 2 < q s } ∈ 𝓝 τ :=
        hq_cont.preimage_mem_nhds (Ioi_mem_nhds (lt_of_not_ge hgt'))
      obtain ⟨ε, hε, hε_mem⟩ := Metric.mem_nhds_iff.mp hopen
      let τ' := min t (τ + ε / 2)
      have hτ'_S : τ' ∈ S' := by
        refine ⟨⟨hτ_ge.trans (le_min hτ_lt.le (by linarith only [hε])), min_le_left _ _⟩, ?_⟩
        have hdist : dist τ' τ < ε := by
          rw [Real.dist_eq, abs_of_nonneg
            (sub_nonneg.mpr (le_min hτ_lt.le (by linarith only [hε])))]
          linarith only [min_le_right t (τ + ε / 2), hε]
        exact (hε_mem hdist).le
      have hle_sup := le_csSup hτ_bdd hτ'_S
      have hlt_m := lt_min hτ_lt (by linarith only [hε] : τ < τ + ε / 2)
      linarith only [hle_sup, hlt_m]
    have hq_τ_eq : q τ = 1 / 2 := le_antisymm hq_τ_le hq_τ_ge
    have hder_pos : 0 < (γ τ).1 * (2 - q τ ^ 2) - q τ / (γ τ).1 := by
      have hx_τ : 2 ≤ (γ τ).1 := hx_ge2_t₂ τ ⟨ht₃_mem.1.trans hτ_ge, hτ_lt.trans ht.2⟩
      rw [hq_τ_eq]
      have h1 : (1 / 2 : ℝ) / (γ τ).1 ≤ 1 / 4 := by
        rw [div_le_iff₀ (by linarith only [hx_τ])]; linarith only [hx_τ]
      nlinarith only [hx_τ, h1]
    have hslope := hasDerivAt_iff_tendsto_slope.mp (hq_der τ hτ_mem)
    obtain ⟨δs, hδs_pos, hδs⟩ := Metric.tendsto_nhdsWithin_nhds.mp hslope
      (((γ τ).1 * (2 - q τ ^ 2) - q τ / (γ τ).1) / 2) (by linarith only [hder_pos])
    let s := min t (τ + δs / 2)
    have hs_gt : τ < s := lt_min hτ_lt (by linarith only [hδs_pos])
    have hs_ne : s ≠ τ := hs_gt.ne'
    have hs_dist : dist s τ < δs := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_gt)]
      linarith only [min_le_right t (τ + δs / 2), hδs_pos]
    have hs_sl := hδs hs_ne hs_dist
    rw [Real.dist_eq, slope_def_field, abs_lt] at hs_sl
    have hq_s_gt : 1 / 2 < q s := by
      have h1 : 0 < (q s - q τ) / (s - τ) := by linarith only [hs_sl.1, hder_pos]
      have h2 : 0 < q s - q τ := (div_pos_iff_of_pos_right (sub_pos.mpr hs_gt)).mp h1
      linarith only [h2, hq_τ_eq]
    have hs_S : s ∈ S' := ⟨⟨hτ_ge.trans hs_gt.le, min_le_left _ _⟩, hq_s_gt.le⟩
    have hs_le_τ := le_csSup hτ_bdd hs_S
    linarith only [hs_gt, hs_le_τ]
  have hx_blow : ∀ t ∈ Ico t₃ Tmax, (γ t).1 ≤ (2 / 3 : ℝ) / (Tmax - t) := by
    intro t ht
    have hx_pos_t : 0 < (γ t).1 := by
      have h2 := hx_ge2_t₂ t ⟨ht₃_mem.1.trans ht.1, ht.2⟩
      linarith only [h2]
    have hle_s : ∀ s ∈ Ico t Tmax, (3 / 2 : ℝ) * (s - t) ≤ ((γ t).1)⁻¹ := by
      intro s hs
      have hIcc_I : Icc t s ⊆ I := fun u hu => hI_eq_Iio ▸ (hu.2.trans_lt hs.2)
      have hx_cont : ContinuousOn (fun u => (γ u).1) (Icc t s) :=
        continuous_fst.continuousOn.comp (hγ_cont.mono hIcc_I) (mapsTo_univ _ _)
      have hinv_cont : ContinuousOn (fun u => -((γ u).1)⁻¹ - (3 / 2 : ℝ) * u) (Icc t s) :=
        (hx_cont.inv₀ (fun u hu => by
          have h2 := hx_ge2_t₂ u ⟨ht₃_mem.1.trans (ht.1.trans hu.1), hu.2.trans_lt hs.2⟩
          linarith only [h2])).neg.sub (continuousOn_const.mul continuousOn_id)
      have hinv_mono :
          MonotoneOn (fun u => -((γ u).1)⁻¹ - (3 / 2 : ℝ) * u) (Icc t s) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc t s) hinv_cont ?_ ?_
        · intro u hu
          have hu' : u ∈ Ioo t s := by rw [interior_Icc] at hu; exact hu
          have hu_mem : u ∈ Ico t₃ Tmax := ⟨ht.1.trans hu'.1.le, hu'.2.trans hs.2⟩
          have hx_u : 0 < (γ u).1 := by
            have h2 := hx_ge2_t₂ u ⟨ht₃_mem.1.trans hu_mem.1, hu_mem.2⟩
            linarith only [h2]
          have hx_d := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u
            (hγ_der u (hIcc_I (interior_subset hu)))
          exact ((hx_d.inv hx_u.ne').neg.sub
            ((hasDerivAt_id u).const_mul (3 / 2))).differentiableAt.differentiableWithinAt
        · intro u hu
          have hu' : u ∈ Ioo t s := by rw [interior_Icc] at hu; exact hu
          have hu_mem : u ∈ Ico t₃ Tmax := ⟨ht.1.trans hu'.1.le, hu'.2.trans hs.2⟩
          have hx_u : 0 < (γ u).1 := by
            have h2 := hx_ge2_t₂ u ⟨ht₃_mem.1.trans hu_mem.1, hu_mem.2⟩
            linarith only [h2]
          have hq_u := hq_ge_half u hu_mem
          have hx_d : HasDerivAt (fun u => (γ u).1) (BryantODE.bryantVF (γ u)).1 u :=
            (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u
              (hγ_der u (hIcc_I (interior_subset hu)))
          have h_inv_d : HasDerivAt (fun u => -((γ u).1)⁻¹ - (3 / 2 : ℝ) * u)
              (((γ u).1 ^ 2 * (1 + q u) + 1) / (γ u).1 ^ 2 - 3 / 2) u := by
            refine ((hx_d.inv hx_u.ne').neg.sub
              ((hasDerivAt_id u).const_mul (3 / 2))).congr_deriv ?_
            simp only [BryantODE.bryantVF_fst, q]
            field_simp [hx_u.ne']
            ring
          rw [h_inv_d.deriv]
          have hderiv_ge : (3 / 2 : ℝ) * (γ u).1 ^ 2 ≤ (γ u).1 ^ 2 * (1 + q u) + 1 := by
            nlinarith only [sq_nonneg (γ u).1, hq_u]
          have hdiv : 3 / 2 ≤ ((γ u).1 ^ 2 * (1 + q u) + 1) / (γ u).1 ^ 2 :=
            (le_div_iff₀ (sq_pos_of_pos hx_u)).mpr hderiv_ge
          linarith only [hdiv]
      have hval := hinv_mono ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
      have hx_s : 0 < (γ s).1 := by
        have h2 := hx_ge2_t₂ s ⟨ht₃_mem.1.trans (ht.1.trans hs.1), hs.2⟩
        linarith only [h2]
      have hinv_s : 0 < ((γ s).1)⁻¹ := inv_pos.mpr hx_s
      linarith only [hval, hinv_s]
    have hlim_bd : (3 / 2 : ℝ) * (Tmax - t) ≤ ((γ t).1)⁻¹ := by
      have hlim_s : Tendsto (fun s => (3 / 2 : ℝ) * (s - t)) (𝓝[<] Tmax)
          (𝓝 ((3 / 2 : ℝ) * (Tmax - t))) :=
        ((continuous_const.mul (continuous_id.sub continuous_const)).continuousAt.tendsto)
          |>.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto hlim_s ?_
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht.2), self_mem_nhdsWithin] with
        s hs_gt hs_lt
      exact hle_s s ⟨hs_gt.le, hs_lt⟩
    exact (le_div_iff₀ (sub_pos.mpr ht.2)).mpr (by
      have h1 := mul_le_mul_of_nonneg_left hlim_bd hx_pos_t.le
      rw [mul_inv_cancel₀ hx_pos_t.ne'] at h1
      linarith only [h1])
  let hlogw : ℝ → ℝ := fun t => Real.log (w (rOfT t)) + (2 / 3 : ℝ) * Real.log (Tmax - t)
  have hlogw_anti : AntitoneOn hlogw (Ico t₃ Tmax) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico t₃ Tmax) ?_ ?_ ?_
    · have hw_c : ContinuousOn (fun t => w (rOfT t)) (Ico t₃ Tmax) :=
        hw_cd.continuous.continuousOn.comp
          (hr_cd.continuousOn.mono fun t ht => hI_eq_Iio ▸ ht.2) (mapsTo_univ _ _)
      have hl1 : ContinuousOn (fun t => Real.log (w (rOfT t))) (Ico t₃ Tmax) :=
        hw_c.log fun t ht => (hw_pos _ (hr_mem t (hI_eq_Iio ▸ ht.2)).1).ne'
      have hl2 : ContinuousOn (fun t => (2 / 3 : ℝ) * Real.log (Tmax - t)) (Ico t₃ Tmax) :=
        continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).log
          fun t ht => (sub_pos.mpr ht.2).ne')
      exact hl1.add hl2
    · intro t ht
      have ht' : t ∈ Ioo t₃ Tmax := by rw [interior_Ico] at ht; exact ht
      have ht_I : t ∈ I := hI_eq_Iio ▸ ht'.2
      have hr_p : 0 < rOfT t := (hr_mem t ht_I).1
      have hw_p : 0 < w (rOfT t) := hw_pos _ hr_p
      have hw_d := (hw_cd.differentiable (by simp) _).hasDerivAt.comp t (hr_deriv t ht_I)
      have h1 := (Real.hasDerivAt_log hw_p.ne').comp t hw_d
      have h2 := ((Real.hasDerivAt_log (sub_pos.mpr ht'.2).ne').comp t
        ((hasDerivAt_id t).const_sub Tmax)).const_mul (2 / 3 : ℝ)
      exact (h1.add h2).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Ioo t₃ Tmax := by rw [interior_Ico] at ht; exact ht
      have ht_I : t ∈ I := hI_eq_Iio ▸ ht'.2
      have hr_p : 0 < rOfT t := (hr_mem t ht_I).1
      have hw_p : 0 < w (rOfT t) := hw_pos _ hr_p
      have hw_d := (hw_cd.differentiable (by simp) _).hasDerivAt.comp t (hr_deriv t ht_I)
      have h1 := (Real.hasDerivAt_log hw_p.ne').comp t hw_d
      have h2 := ((Real.hasDerivAt_log (sub_pos.mpr ht'.2).ne').comp t
        ((hasDerivAt_id t).const_sub Tmax)).const_mul (2 / 3 : ℝ)
      have hxb := hx_blow t ⟨ht'.1.le, ht'.2⟩
      have hlogw_d : HasDerivAt hlogw ((γ t).1 - (2 / 3 : ℝ) / (Tmax - t)) t := by
        refine (h1.add h2).congr_deriv ?_
        rw [hγ_fst t]
        field_simp [hw_p.ne', (sub_pos.mpr ht'.2).ne']
        ring
      rw [hlogw_d.deriv]
      linarith only [hxb]
  let C2 : ℝ := Real.exp (hlogw t₃)
  have hC2_pos : 0 < C2 := Real.exp_pos _
  have hw_rpow : ∀ t ∈ Ico t₃ Tmax, w (rOfT t) ≤ C2 * (Tmax - t) ^ (-2 / 3 : ℝ) := by
    intro t ht
    have hle := hlogw_anti ⟨le_rfl, ht₃_mem.2⟩ ht ht.1
    have hexp := Real.exp_le_exp.mpr hle
    have hsub_pos : 0 < Tmax - t := sub_pos.mpr ht.2
    have hr_p : 0 < rOfT t := (hr_mem t (hI_eq_Iio ▸ ht.2)).1
    have hw_p : 0 < w (rOfT t) := hw_pos _ hr_p
    have hlhs : Real.exp (hlogw t) = w (rOfT t) * (Tmax - t) ^ (2 / 3 : ℝ) := by
      dsimp only [hlogw]
      rw [Real.exp_add, Real.exp_log hw_p, mul_comm (2 / 3 : ℝ),
        Real.exp_mul, Real.exp_log hsub_pos, Real.rpow_def_of_pos hsub_pos]
    rw [hlhs] at hexp
    have hrpow_pos : 0 < (Tmax - t) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hsub_pos _
    have hdiv := (le_div_iff₀ hrpow_pos).mpr hexp
    have hneg_rpow : ((Tmax - t) ^ (2 / 3 : ℝ))⁻¹ = (Tmax - t) ^ (-2 / 3 : ℝ) := by
      rw [show (-2 / 3 : ℝ) = -(2 / 3 : ℝ) by ring, Real.rpow_neg hsub_pos.le]
    rwa [div_eq_mul_inv, hneg_rpow] at hdiv
  let G : ℝ → ℝ := fun t => rOfT t + 3 * C2 * (Tmax - t) ^ (1 / 3 : ℝ)
  have hG_anti : AntitoneOn G (Ico t₃ Tmax) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico t₃ Tmax) ?_ ?_ ?_
    · have hr_c : ContinuousOn rOfT (Ico t₃ Tmax) :=
        hr_cd.continuousOn.mono fun t ht => hI_eq_Iio ▸ ht.2
      have hp_c : ContinuousOn (fun t => 3 * C2 * (Tmax - t) ^ (1 / 3 : ℝ)) (Ico t₃ Tmax) :=
        continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
          fun t ht => Or.inl (sub_pos.mpr ht.2).ne')
      exact hr_c.add hp_c
    · intro t ht
      have ht' : t ∈ Ioo t₃ Tmax := by rw [interior_Ico] at ht; exact ht
      have ht_I : t ∈ I := hI_eq_Iio ▸ ht'.2
      have hsub_pos : 0 < Tmax - t := sub_pos.mpr ht'.2
      have hr_d := hr_deriv t ht_I
      have hp_d : HasDerivAt (fun s => 3 * C2 * (Tmax - s) ^ (1 / 3 : ℝ))
          (3 * C2 * ((1 / 3 : ℝ) * (Tmax - t) ^ (1 / 3 - 1 : ℝ) * (-1))) t := by
        have hlin := (hasDerivAt_id t).const_sub Tmax
        have hrpow := (Real.hasDerivAt_rpow_const (p := (1 / 3 : ℝ))
          (Or.inl hsub_pos.ne')).comp t hlin
        exact (hrpow.const_mul (3 * C2)).congr_deriv (by simp)
      exact (hr_d.add hp_d).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Ioo t₃ Tmax := by rw [interior_Ico] at ht; exact ht
      have ht_I : t ∈ I := hI_eq_Iio ▸ ht'.2
      have hsub_pos : 0 < Tmax - t := sub_pos.mpr ht'.2
      have hr_d := hr_deriv t ht_I
      have hp_d : HasDerivAt (fun s => 3 * C2 * (Tmax - s) ^ (1 / 3 : ℝ))
          (-C2 * (Tmax - t) ^ (-2 / 3 : ℝ)) t := by
        have hlin := (hasDerivAt_id t).const_sub Tmax
        have hrpow := (Real.hasDerivAt_rpow_const (p := (1 / 3 : ℝ))
          (Or.inl hsub_pos.ne')).comp t hlin
        refine (hrpow.const_mul (3 * C2)).congr_deriv ?_
        rw [show (1 / 3 - 1 : ℝ) = -2 / 3 by ring]
        simp; ring
      have hG_d : HasDerivAt G (w (rOfT t) + -C2 * (Tmax - t) ^ (-2 / 3 : ℝ)) t :=
        hr_d.add hp_d
      rw [hG_d.deriv]
      linarith only [hw_rpow t ⟨ht'.1.le, ht'.2⟩]
  let R := G t₃ + 1
  have hG_gt_r : rOfT t₃ ≤ G t₃ := by
    dsimp only [G]
    have h1 : 0 ≤ 3 * C2 * (Tmax - t₃) ^ (1 / 3 : ℝ) :=
      mul_nonneg (mul_nonneg (by norm_num) hC2_pos.le)
        (Real.rpow_nonneg (sub_pos.mpr ht₃_mem.2).le _)
    linarith only [h1]
  have hR_pos : 0 < R := by
    have hr3 := (hr_mem t₃ (hI_eq_Iio ▸ ht₃_mem.2)).1
    linarith only [hr3, hG_gt_r]
  let tR := radialTime w R
  have htR_mem : tR ∈ I := hI_eq ▸ ⟨R, hR_pos, rfl⟩
  have htR_lt : tR < Tmax := show tR < Tmax by rwa [← mem_Iio, ← hI_eq_Iio]
  have htR_r : rOfT tR = R := hr_inv R hR_pos
  have ht₃_lt_tR : t₃ < tR := by
    by_contra hle
    have hle' : tR ≤ t₃ := le_of_not_gt hle
    rcases eq_or_lt_of_le hle' with h_eq | hlt
    · rw [h_eq] at htR_r; linarith only [htR_r, hG_gt_r]
    · have hmono_r := hr_mono htR_mem (hI_eq_Iio ▸ ht₃_mem.2) hlt
      linarith only [hmono_r, htR_r, hG_gt_r]
  have hG_le := hG_anti ⟨le_rfl, ht₃_mem.2⟩ ⟨ht₃_lt_tR.le, htR_lt⟩ ht₃_lt_tR.le
  have h1 : 0 ≤ 3 * C2 * (Tmax - tR) ^ (1 / 3 : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) hC2_pos.le)
      (Real.rpow_nonneg (sub_pos.mpr htR_lt).le _)
  dsimp only [G] at hG_le
  linarith only [hG_le, h1, htR_r]

private lemma radial_soliton_eq_bryantW_scale
    (g : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace)
    (w f : ℝ → ℝ)
    (hw_cd : ContDiff ℝ ∞ w) (hw_odd : ∀ r, w (-r) = -w r)
    (hw1 : deriv w 0 = 1) (hw_pos : ∀ r, 0 < r → 0 < w r)
    (hf_cd : ContDiff ℝ ∞ f) (hf_even : ∀ r, f (-r) = f r)
    (hg_zero : ∀ u v : BryantSpace, g.inner 0 u v = ⟪u, v⟫_ℝ)
    (hg_ne : ∀ {y : BryantSpace}, y ≠ 0 → ∀ u v : BryantSpace,
      g.inner y u v = radialBilinearField w y u v)
    (hode : ∀ r, 0 < r →
      deriv (deriv f) r = -2 * deriv (deriv w) r / w r ∧
      (deriv w r / w r) * deriv f r =
        -deriv (deriv w) r / w r + (1 - deriv w r ^ 2) / w r ^ 2)
    (hnotflat : ¬ IsFlatMetric g) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ r : ℝ, w r = lam * bryantW (r / lam) := by
  have hw0 : w 0 = 0 := by have h0 := hw_odd 0; rw [neg_zero] at h0; linarith
  obtain ⟨I, rOfT, hI_eq, hI_open, h0_mem, hI_down, hr_cd, hr_mem, hr_inv, hr_deriv,
    hr_mono, hr_bot⟩ := radialTime_inv_exists hw_cd hw_odd hw1 hw_pos
  let γ : ℝ → BryantODE.State := fun t =>
    (deriv w (rOfT t), w (rOfT t) * deriv f (rOfT t) + 2 * deriv w (rOfT t))
  have hγ_der : ∀ t ∈ I, HasDerivAt γ (BryantODE.bryantVF (γ t)) t := by
    intro t ht
    have hr_pos : 0 < rOfT t := (hr_mem t ht).1
    have hwp : 0 < w (rOfT t) := hw_pos _ hr_pos
    have hr_d := hr_deriv t ht
    have hw_d : HasDerivAt w (deriv w (rOfT t)) (rOfT t) :=
      (hw_cd.differentiable (by simp) _).hasDerivAt
    have hw'_cd : ContDiff ℝ ∞ (deriv w) := (contDiff_infty_iff_deriv.mp hw_cd).2
    have hw'_d : HasDerivAt (deriv w) (deriv (deriv w) (rOfT t)) (rOfT t) :=
      (hw'_cd.differentiable (by simp) _).hasDerivAt
    have hf'_cd : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf_cd).2
    have hf'_d : HasDerivAt (deriv f) (deriv (deriv f) (rOfT t)) (rOfT t) :=
      (hf'_cd.differentiable (by simp) _).hasDerivAt
    have hode_t := hode (rOfT t) hr_pos
    have h1 : HasDerivAt (fun s => deriv w (rOfT s)) (BryantODE.bryantVF (γ t)).1 t := by
      refine (hw'_d.comp t hr_d).congr_deriv ?_
      have h2 := hode_t.2
      simp only [BryantODE.bryantVF_fst, γ]
      field_simp [hwp.ne'] at h2 ⊢
      linarith
    have h2 : HasDerivAt (fun s => w (rOfT s) * deriv f (rOfT s) + 2 * deriv w (rOfT s))
        (BryantODE.bryantVF (γ t)).2 t := by
      have hm := ((hw_d.comp t hr_d).mul (hf'_d.comp t hr_d)).add
        ((hw'_d.comp t hr_d).const_mul 2)
      refine hm.congr_deriv ?_
      have h1_ode := hode_t.1
      have h1' : deriv (deriv f) (rOfT t) * w (rOfT t) = -2 * deriv (deriv w) (rOfT t) := by
        field_simp [hwp.ne'] at h1_ode ⊢
        linarith
      simp only [BryantODE.bryantVF_snd, γ]
      calc (deriv w (rOfT t) * w (rOfT t)) * deriv f (rOfT t) +
            w (rOfT t) * (deriv (deriv f) (rOfT t) * w (rOfT t)) +
            2 * (deriv (deriv w) (rOfT t) * w (rOfT t))
          = (deriv w (rOfT t) * w (rOfT t)) * deriv f (rOfT t) +
            w (rOfT t) * (deriv (deriv f) (rOfT t) * w (rOfT t) +
              2 * deriv (deriv w) (rOfT t)) := by ring
        _ = deriv w (rOfT t) * (w (rOfT t) * deriv f (rOfT t)) := by rw [h1']; ring
        _ = deriv w (rOfT t) * (w (rOfT t) * deriv f (rOfT t) + 2 * deriv w (rOfT t) -
              2 * deriv w (rOfT t)) := by ring
    exact h1.prodMk h2
  have hγ_cont : ContinuousOn γ I := fun t ht => (hγ_der t ht).continuousAt.continuousWithinAt
  obtain ⟨Q1, Q2, Q3, hQ1_cd, hQ2_cd, hQ3_cd, _, _, _, hQ1_0, hQ2_0, hQ3_0,
    hw_exp, hy_exp, hk_exp⟩ :=
    radial_ode_local_asymptotics hw_cd hw_odd hw1 hw_pos hf_cd hf_even hode
  rcases lt_trichotomy (deriv (deriv f) 0) 0 with hc_neg | hc_zero | hc_pos
  · exfalso
    have hQ1_neg0 : Q1 0 < 0 := by linarith [hQ1_0]
    have hQ2_neg0 : Q2 0 < 0 := by linarith [hQ2_0]
    obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.continuousAt_iff.mp
      ((hQ1_cd.continuous.prodMk hQ2_cd.continuous).continuousAt (x := 0))
      (min (-Q1 0 / 2) (-Q2 0 / 2)) (lt_min (by linarith) (by linarith))
    obtain ⟨T', hT'⟩ := eventually_atBot.mp
      ((Metric.tendsto_nhds.mp hr_bot) δ₁ hδ₁)
    let T₀ := min 0 T'
    have hT₀_mem : T₀ ∈ I := hI_down 0 h0_mem T₀ (min_le_left _ _)
    have h_init : ∀ t ≤ T₀, 1 < (γ t).1 ∧ (γ t).2 < 2 := by
      intro t ht
      have ht_mem : t ∈ I := hI_down T₀ hT₀_mem t ht
      have hr_pos : 0 < rOfT t := (hr_mem t ht_mem).1
      have hr_dist : dist (rOfT t) 0 < δ₁ := by
        simpa [Real.dist_eq] using hT' t (ht.trans (min_le_right _ _))
      have hbd := hδ₁_spec hr_dist
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hbd
      have hq1_lt : |Q1 (rOfT t) - Q1 0| < -Q1 0 / 2 :=
        (le_max_left _ _).trans_lt (hbd.trans_le (min_le_left _ _))
      have hq2_lt : |Q2 (rOfT t) - Q2 0| < -Q2 0 / 2 :=
        (le_max_right _ _).trans_lt (hbd.trans_le (min_le_right _ _))
      have hq1_neg : Q1 (rOfT t) < 0 := by linarith [(abs_lt.mp hq1_lt).2]
      have hq2_neg : Q2 (rOfT t) < 0 := by linarith [(abs_lt.mp hq2_lt).2]
      have hw_r := hw_exp (rOfT t)
      have hy_r := hy_exp (rOfT t)
      have hr2 : 0 < rOfT t ^ 2 := sq_pos_of_pos hr_pos
      constructor
      · have : rOfT t ^ 2 * Q1 (rOfT t) < 0 := mul_neg_of_pos_of_neg hr2 hq1_neg
        change 1 < deriv w (rOfT t)
        linarith
      · have : rOfT t ^ 2 * Q2 (rOfT t) < 0 := mul_neg_of_pos_of_neg hr2 hq2_neg
        change w (rOfT t) * deriv f (rOfT t) + 2 * deriv w (rOfT t) < 2
        linarith
    have hright_I : ∀ t ∈ I, T₀ ≤ t → 1 < (γ t).1 ∧ (γ t).2 < 2 := by
      intro t ht hTt
      by_contra hnot
      let S : Set ℝ := { s ∈ Icc T₀ t | (γ s).1 ≤ 1 ∨ 2 ≤ (γ s).2 }
      have ht_S : t ∈ S := by
        refine ⟨⟨hTt, le_rfl⟩, ?_⟩
        by_contra hok
        push Not at hok
        exact hnot hok
      let τ := sInf S
      have hτ_ge : T₀ ≤ τ := le_csInf ⟨t, ht_S⟩ fun s hs => hs.1.1
      have hτ_le : τ ≤ t := csInf_le ⟨T₀, fun s hs => hs.1.1⟩ ht_S
      have hτ_mem : τ ∈ I := hI_down t ht τ hτ_le
      have hτ_S : τ ∈ S := by
        refine ⟨⟨hτ_ge, hτ_le⟩, ?_⟩
        by_contra hok
        push Not at hok
        have hcont_at : ContinuousAt γ τ := (hγ_der τ hτ_mem).continuousAt
        have hopen_good : { p : BryantODE.State | 1 < p.1 ∧ p.2 < 2 } ∈ 𝓝 (γ τ) :=
          ((isOpen_Ioi.preimage continuous_fst).inter
            (isOpen_Iio.preimage continuous_snd)).mem_nhds hok
        obtain ⟨ε, hε, hε_mem⟩ := Metric.mem_nhds_iff.mp (hcont_at.preimage_mem_nhds hopen_good)
        have hτ_lt : τ < t := by
          rcases eq_or_lt_of_le hτ_le with hτ_eq | hlt
          · rw [hτ_eq] at hok; exact False.elim (hnot hok)
          · exact hlt
        let τ' := min t (τ + ε / 2)
        have hτ'_gt : τ < τ' := lt_min hτ_lt (by linarith)
        have hlb : τ' ≤ τ := by
          refine le_csInf ⟨t, ht_S⟩ fun s hs => ?_
          by_contra hslt
          have h1 : τ ≤ s := csInf_le ⟨T₀, fun u hu => hu.1.1⟩ hs
          have h2 : s < τ + ε / 2 := (lt_of_not_ge hslt).trans_le (min_le_right _ _)
          have hdist : dist s τ < ε := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h1)]
            linarith
          have hs_good := hε_mem hdist
          rcases hs.2 with h1' | h2' <;> linarith [hs_good.1, hs_good.2]
        linarith
      have hτ_gt : T₀ < τ := by
        rcases eq_or_lt_of_le hτ_ge with hτ_eq | hlt
        · rw [← hτ_eq] at hτ_S
          have h0 := h_init T₀ le_rfl
          rcases hτ_S.2 with h1 | h2 <;> linarith [h0.1, h0.2]
        · exact hlt
      have hbefore : ∀ s ∈ Ico T₀ τ, 1 < (γ s).1 ∧ (γ s).2 < 2 := by
        intro s hs
        by_contra hnot_s
        have hs_S : s ∈ S := by
          refine ⟨⟨hs.1, hs.2.le.trans hτ_le⟩, ?_⟩
          by_contra hok; push Not at hok; exact hnot_s hok
        have := csInf_le ⟨T₀, fun u hu => hu.1.1⟩ hs_S
        linarith [hs.2]
      have hIcc_I : Icc T₀ τ ⊆ I := fun s hs => hI_down τ hτ_mem s hs.2
      have hx_mono : MonotoneOn (fun s => (γ s).1) (Icc T₀ τ) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc T₀ τ)
          ((continuous_fst.continuousOn.comp (hγ_cont.mono hIcc_I) (mapsTo_univ _ _)))
          (fun s hs => ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
            (hγ_der s (hIcc_I (interior_subset hs)))).differentiableAt.differentiableWithinAt)
          (fun s hs => ?_)
        have hs' : s ∈ Ioo T₀ τ := by simpa [interior_Icc] using hs
        have hds : HasDerivAt (fun s => (γ s).1) (BryantODE.bryantVF (γ s)).1 s :=
          (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
            (hγ_der s (hIcc_I (interior_subset hs)))
        rw [hds.deriv, BryantODE.bryantVF_fst]
        have hbg := hbefore s ⟨hs'.1.le, hs'.2⟩
        have hform : (γ s).1 * ((γ s).1 - (γ s).2) + 1 =
            ((γ s).1 - 1) ^ 2 + (γ s).1 * (2 - (γ s).2) := by ring
        rw [hform]
        nlinarith [hbg.1, hbg.2]
      have hy_anti : AntitoneOn (fun s => (γ s).2) (Icc T₀ τ) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc T₀ τ)
          ((continuous_snd.continuousOn.comp (hγ_cont.mono hIcc_I) (mapsTo_univ _ _)))
          (fun s hs => ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
            (hγ_der s (hIcc_I (interior_subset hs)))).differentiableAt.differentiableWithinAt)
          (fun s hs => ?_)
        have hs' : s ∈ Ioo T₀ τ := by simpa [interior_Icc] using hs
        have hds : HasDerivAt (fun s => (γ s).2) (BryantODE.bryantVF (γ s)).2 s :=
          (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
            (hγ_der s (hIcc_I (interior_subset hs)))
        rw [hds.deriv, BryantODE.bryantVF_snd]
        have hbg := hbefore s ⟨hs'.1.le, hs'.2⟩
        nlinarith [hbg.1, hbg.2]
      have hx_τ : 1 < (γ τ).1 :=
        (h_init T₀ le_rfl).1.trans_le (hx_mono ⟨le_rfl, hτ_gt.le⟩ ⟨hτ_gt.le, le_rfl⟩ hτ_gt.le)
      have hy_τ : (γ τ).2 < 2 :=
        (hy_anti ⟨le_rfl, hτ_gt.le⟩ ⟨hτ_gt.le, le_rfl⟩ hτ_gt.le).trans_lt (h_init T₀ le_rfl).2
      rcases hτ_S.2 with h1 | h2 <;> linarith
    by_cases hI_univ : I = univ
    · have hγ_all :
          IsIntegralCurve (fun s => γ (T₀ + s)) (fun _ => BryantODE.bryantVF) := by
        intro s
        have hlin : HasDerivAt (fun x : ℝ => T₀ + x) 1 s := by
          simpa using (hasDerivAt_id s).const_add T₀
        have h := (hγ_der (T₀ + s) (hI_univ ▸ mem_univ _)).hasFDerivAt.comp_hasDerivAt s hlin
        have h' : HasDerivAt (fun x : ℝ => γ (T₀ + x)) (BryantODE.bryantVF (γ (T₀ + s))) s := by
          simpa [Function.comp_def] using h
        exact h'
      exact BryantODE.bryantRightBranchNoGlobal (fun s => γ (T₀ + s)) hγ_all fun s hs =>
        hright_I (T₀ + s) (hI_univ ▸ mem_univ _) (by linarith)
    · obtain ⟨T_out, hT_out⟩ := ne_univ_iff_exists_notMem I |>.mp hI_univ
      have hI_bdd : BddAbove I := ⟨T_out, fun t ht => by
        by_contra hgt
        exact hT_out (hI_down t ht T_out (le_of_not_ge hgt))⟩
      let Tmax := sSup I
      have hI_eq_Iio : I = Iio Tmax := by
        apply Subset.antisymm
        · intro t ht
          obtain ⟨ε, hε, hε_mem⟩ := Metric.isOpen_iff.mp hI_open t ht
          have ht1 : t + ε / 2 ∈ I := hε_mem (by
            rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left,
              abs_of_pos (by linarith : 0 < ε / 2)]
            linarith)
          exact lt_of_lt_of_le (by linarith) (le_csSup hI_bdd ht1)
        · intro t ht
          obtain ⟨u, hu, htu⟩ := exists_lt_of_lt_csSup ⟨0, h0_mem⟩ ht
          exact hI_down u hu t htu.le
      have hT₀_lt : T₀ < Tmax := show T₀ < Tmax by rwa [← mem_Iio, ← hI_eq_Iio]
      have hx_unbdd : ∀ M : ℝ, ∃ t ∈ Ico T₀ Tmax, M < (γ t).1 := by
        intro M
        by_contra hbdd
        push Not at hbdd
        let M' := max M 1
        have hw_deriv_le : ∀ r, rOfT T₀ ≤ r → deriv w r ≤ M' := by
          intro r hr
          have hr_pos : 0 < r := lt_of_lt_of_le (hr_mem T₀ hT₀_mem).1 hr
          have htr : radialTime w r ∈ I := hI_eq ▸ ⟨r, hr_pos, rfl⟩
          have htr_ge : T₀ ≤ radialTime w r := by
            rcases eq_or_lt_of_le hr with rfl | hlt
            · rw [(hr_mem T₀ hT₀_mem).2]
            · have hmono_t : StrictMonoOn (radialTime w) (Ioi 0) :=
                strictMonoOn_of_deriv_pos (convex_Ioi 0)
                  (radialTime_contDiffOn hw_cd hw_pos).continuousOn
                  (fun u hu => by
                    rw [interior_Ioi] at hu
                    rw [(radialTime_hasDerivAt hw_cd hw_pos hu).deriv]
                    exact inv_pos.mpr (hw_pos u hu))
              have := hmono_t (hr_mem T₀ hT₀_mem).1 hr_pos hlt
              rw [← (hr_mem T₀ hT₀_mem).2]
              exact this.le
          have htr_lt : radialTime w r < Tmax :=
            show radialTime w r < Tmax by rwa [← mem_Iio, ← hI_eq_Iio]
          have hγ_le := hbdd (radialTime w r) ⟨htr_ge, htr_lt⟩
          have hr_eq : rOfT (radialTime w r) = r := hr_inv r hr_pos
          dsimp only [γ] at hγ_le
          rw [hr_eq] at hγ_le
          exact hγ_le.trans (le_max_left _ _)
        let r₀ := max (rOfT T₀) 1
        have hr₀_pos : 0 < r₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        have hw_lin : ∀ r, r₀ ≤ r → w r ≤ w r₀ + M' * (r - r₀) := by
          intro r hr
          have hcont : ContinuousOn w (Icc r₀ r) := hw_cd.continuous.continuousOn
          have hder : ∀ u ∈ Ioo r₀ r, HasDerivAt w (deriv w u) u :=
            fun u _ => (hw_cd.differentiable (by simp) u).hasDerivAt
          have hint1 : IntervalIntegrable (deriv w) volume r₀ r :=
            (contDiff_infty_iff_deriv.mp hw_cd).2.continuous.intervalIntegrable r₀ r
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr hcont hder hint1
          have hmono : ∫ u in r₀..r, deriv w u ≤ ∫ _ in r₀..r, M' :=
            intervalIntegral.integral_mono_on hr hint1 intervalIntegrable_const fun u hu =>
              hw_deriv_le u ((le_max_left _ _).trans hu.1)
          have hconst : ∫ _ in r₀..r, M' = M' * (r - r₀) := by
            simp [intervalIntegral.integral_const, smul_eq_mul]; ring
          linarith [hftc, hmono, hconst]
        let R_big := r₀ + (w r₀ + 1) * Real.exp (M' * (Tmax - radialTime w r₀ + 1))
        have hR_ge : r₀ ≤ R_big := by
          dsimp only [R_big]
          have h1 : 0 ≤ (w r₀ + 1) * Real.exp (M' * (Tmax - radialTime w r₀ + 1)) :=
            mul_nonneg (by linarith [hw_pos r₀ hr₀_pos]) (Real.exp_pos _).le
          linarith
        have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        have hlog_ge : ∀ r, r₀ ≤ r →
            Real.log ((w r₀ + M' * (r - r₀)) / w r₀) / M' ≤ radialTime w r - radialTime w r₀ := by
          intro r hr
          have hr_pos : 0 < r := lt_of_lt_of_le hr₀_pos hr
          have hcont_l : ContinuousOn (fun u => (w r₀ + M' * (u - r₀))⁻¹) (Icc r₀ r) :=
            (continuousOn_const.add (continuousOn_const.mul
              (continuousOn_id.sub continuousOn_const))).inv₀ fun u hu hzero => by
              have : 0 ≤ M' * (u - r₀) := mul_nonneg hM'_pos.le (sub_nonneg.mpr hu.1)
              simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, id_eq] at hzero
              linarith [hw_pos r₀ hr₀_pos]
          have hcont_w : ContinuousOn (fun u => (w u)⁻¹) (Icc r₀ r) :=
            hw_cd.continuous.continuousOn.inv₀ fun u hu =>
              (hw_pos u (lt_of_lt_of_le hr₀_pos hu.1)).ne'
          have hint_l : IntervalIntegrable (fun u => (w r₀ + M' * (u - r₀))⁻¹) volume r₀ r :=
            (uIcc_of_le hr ▸ hcont_l).intervalIntegrable
          have hint_w : IntervalIntegrable (fun u => (w u)⁻¹) volume r₀ r :=
            (uIcc_of_le hr ▸ hcont_w).intervalIntegrable
          have hmono : ∫ u in r₀..r, (w r₀ + M' * (u - r₀))⁻¹ ≤ ∫ u in r₀..r, (w u)⁻¹ := by
            refine intervalIntegral.integral_mono_on hr hint_l hint_w fun u hu => ?_
            exact inv_anti₀ (hw_pos u (lt_of_lt_of_le hr₀_pos hu.1)) (hw_lin u hu.1)
          have hftc_l : ∫ u in r₀..r, (w r₀ + M' * (u - r₀))⁻¹ =
              (Real.log (w r₀ + M' * (r - r₀)) - Real.log (w r₀)) / M' := by
            have hder : ∀ u ∈ uIcc r₀ r, HasDerivAt
                (fun z => Real.log (w r₀ + M' * (z - r₀)) / M')
                ((w r₀ + M' * (u - r₀))⁻¹) u := by
              intro u hu
              rw [uIcc_of_le hr] at hu
              have hpos_u : 0 < w r₀ + M' * (u - r₀) := by
                have : 0 ≤ M' * (u - r₀) := mul_nonneg hM'_pos.le (sub_nonneg.mpr hu.1)
                linarith [hw_pos r₀ hr₀_pos]
              have hlin_d : HasDerivAt (fun z => w r₀ + M' * (z - r₀)) M' u := by
                have := ((hasDerivAt_id u).sub_const r₀).const_mul M' |>.const_add (w r₀)
                simpa using this
              have hlog_d := (Real.hasDerivAt_log hpos_u.ne').comp u hlin_d
              refine (hlog_d.div_const M').congr_deriv ?_
              field_simp [hM'_pos.ne', hpos_u.ne']
            have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint_l
            simp only [sub_self, mul_zero, add_zero] at h1
            rw [h1]
            ring
          have hftc_w : ∫ u in r₀..r, (w u)⁻¹ = radialTime w r - radialTime w r₀ := by
            have h1_r₀ : IntervalIntegrable (fun u => (w u)⁻¹) volume 1 r₀ := by
              refine (hw_cd.continuous.continuousOn.inv₀ fun u hu => ?_).intervalIntegrable
              rcases le_total 1 r₀ with h | h
              · rw [uIcc_of_le h] at hu; exact (hw_pos u (by linarith [hu.1])).ne'
              · rw [uIcc_of_ge h] at hu; exact (hw_pos u (lt_of_lt_of_le hr₀_pos hu.1)).ne'
            have hsplit := intervalIntegral.integral_add_adjacent_intervals h1_r₀ hint_w
            dsimp only [radialTime]
            linarith
          rw [hftc_l, hftc_w, ← Real.log_div (by
            have : 0 ≤ M' * (r - r₀) := mul_nonneg hM'_pos.le (sub_nonneg.mpr hr)
            linarith [hw_pos r₀ hr₀_pos]) (hw_pos r₀ hr₀_pos).ne'] at hmono
          exact hmono
        have hlt_Tmax : radialTime w R_big < Tmax := by
          have : radialTime w R_big ∈ I := hI_eq ▸ ⟨R_big, lt_of_lt_of_le hr₀_pos hR_ge, rfl⟩
          rwa [hI_eq_Iio] at this
        have hge_big := hlog_ge R_big hR_ge
        have hval : Real.log ((w r₀ + M' * (R_big - r₀)) / w r₀) / M' ≥
            Tmax - radialTime w r₀ + 1 := by
          have hpos_wr₀ : 0 < w r₀ := hw_pos r₀ hr₀_pos
          have harg : Real.exp (M' * (Tmax - radialTime w r₀ + 1)) ≤
              (w r₀ + M' * (R_big - r₀)) / w r₀ := by
            rw [le_div_iff₀ hpos_wr₀]
            have hr_sub :
                R_big - r₀ = (w r₀ + 1) * Real.exp (M' * (Tmax - radialTime w r₀ + 1)) := by
              dsimp only [R_big]; ring
            rw [hr_sub]
            have h_exp_pos : 0 < Real.exp (M' * (Tmax - radialTime w r₀ + 1)) := Real.exp_pos _
            have hM'_ge1 : 1 ≤ M' := le_max_right M 1
            nlinarith [hM'_ge1, hpos_wr₀, h_exp_pos]
          have hlog_le : M' * (Tmax - radialTime w r₀ + 1) ≤
              Real.log ((w r₀ + M' * (R_big - r₀)) / w r₀) := by
            rw [← Real.log_exp (M' * (Tmax - radialTime w r₀ + 1))]
            exact Real.log_le_log (Real.exp_pos _) harg
          exact (le_div_iff₀ hM'_pos).mpr (by linarith)
        linarith
      exact radial_soliton_c_neg_blowup_false hw_cd hw_pos hI_eq hI_eq_Iio hr_cd hr_mem hr_inv
        hr_deriv hr_mono hγ_der hγ_cont (fun _ => rfl)
        (fun s hs => by
          by_cases hge : T₀ ≤ s
          · linarith [(hright_I s hs hge).1]
          · linarith [(h_init s (le_of_not_ge hge)).1])
        hright_I hx_unbdd
  · have hc_zero' : deriv (deriv f) 0 = 0 := hc_zero
    have hQ1_z : Q1 0 = 0 := by rw [hQ1_0, hc_zero']; norm_num
    have hQ2_z : Q2 0 = 0 := by rw [hQ2_0, hc_zero']; norm_num
    have hQ1_even : ∀ r, Q1 (-r) = Q1 r := by
      intro r
      have h1 := hw_exp (-r)
      have h2 := hw_exp r
      have hw'_even : deriv w (-r) = deriv w r :=
        deriv_neg_of_odd (hw_cd.differentiable (by simp)) hw_odd r
      rcases eq_or_ne r 0 with rfl | hr0
      · simp
      · rw [hw'_even, h2] at h1
        rw [neg_sq] at h1
        exact (mul_left_cancel₀ (pow_ne_zero 2 hr0) h1).symm
    have hQ2_even : ∀ r, Q2 (-r) = Q2 r := by
      intro r
      have h1 := hy_exp (-r)
      have h2 := hy_exp r
      have hw'_even : deriv w (-r) = deriv w r :=
        deriv_neg_of_odd (hw_cd.differentiable (by simp)) hw_odd r
      have hf'_odd : deriv f (-r) = -deriv f r :=
        deriv_neg_of_even (hf_cd.differentiable (by simp)) hf_even r
      rcases eq_or_ne r 0 with rfl | hr0
      · simp
      · rw [hw_odd r, hf'_odd, hw'_even] at h1
        have h1' : w r * deriv f r + 2 * deriv w r - 2 = r ^ 2 * Q2 (-r) := by
          linarith
        rw [h2] at h1'
        exact mul_left_cancel₀ (pow_ne_zero 2 hr0) h1'.symm
    obtain ⟨δ0, C0, hδ0, _, hC0, hbd_r0, _⟩ :=
      radialTime_bound_near_zero hw_cd hw_odd hw1 hw_pos
    obtain ⟨M1, hM1⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) δ0)).exists_bound_of_continuousOn
      (evenDivSq_contDiff hQ1_cd).continuous.continuousOn
    obtain ⟨M2, hM2⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) δ0)).exists_bound_of_continuousOn
      (evenDivSq_contDiff hQ2_cd).continuous.continuousOn
    let Mmax := max (max M1 M2) 0
    have hMmax : 0 ≤ Mmax := le_max_right _ _
    let Cfast := Mmax * C0 ^ 4
    have hCfast : 0 ≤ Cfast := by positivity
    obtain ⟨T', hT'⟩ := eventually_atBot.mp
      ((Metric.tendsto_nhds.mp hr_bot) δ0 hδ0)
    let T₀ := min 0 T'
    have hT₀_mem : T₀ ∈ I := hI_down 0 h0_mem T₀ (min_le_left _ _)
    have hfast : ∀ t ≤ T₀, |1 - (γ t).1| ≤ Cfast * Real.exp (4 * t) ∧
        |(γ t).2 - 2| ≤ Cfast * Real.exp (4 * t) := by
      intro t ht
      have ht_mem : t ∈ I := hI_down T₀ hT₀_mem t ht
      have hr_p : 0 < rOfT t := (hr_mem t ht_mem).1
      have hr_lt : rOfT t < δ0 := by
        simpa [Real.dist_eq, abs_of_pos hr_p] using hT' t (ht.trans (min_le_right _ _))
      have hr_bd := hbd_r0 (rOfT t) ⟨hr_p, hr_lt.le⟩
      rw [(hr_mem t ht_mem).2] at hr_bd
      have hr4 : rOfT t ^ 4 ≤ C0 ^ 4 * Real.exp (4 * t) := by
        have h1 : (rOfT t) ^ 4 ≤ (C0 * Real.exp t) ^ 4 :=
          pow_le_pow_left₀ hr_p.le hr_bd 4
        have h2 : (C0 * Real.exp t) ^ 4 = C0 ^ 4 * Real.exp (4 * t) := by
          rw [mul_pow, ← Real.exp_nat_mul]; ring
        rwa [h2] at h1
      have hq1_eq : 1 - (γ t).1 = rOfT t ^ 4 * evenDivSq Q1 (rOfT t) := by
        have h1 := hw_exp (rOfT t)
        have h2 := sq_mul_evenDivSq_eq hQ1_cd hQ1_even hQ1_z (rOfT t)
        dsimp only [γ]
        rw [h1, ← h2]
        ring
      have hq2_eq : (γ t).2 - 2 = rOfT t ^ 4 * evenDivSq Q2 (rOfT t) := by
        have h1 := hy_exp (rOfT t)
        have h2 := sq_mul_evenDivSq_eq hQ2_cd hQ2_even hQ2_z (rOfT t)
        dsimp only [γ]
        linarith [h1, show rOfT t ^ 2 * Q2 (rOfT t) = rOfT t ^ 4 * evenDivSq Q2 (rOfT t) by
          rw [← h2]; ring]
      have hm1 : |evenDivSq Q1 (rOfT t)| ≤ Mmax := by
        have := hM1 (rOfT t) ⟨hr_p.le, hr_lt.le⟩
        rw [Real.norm_eq_abs] at this
        exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
      have hm2 : |evenDivSq Q2 (rOfT t)| ≤ Mmax := by
        have := hM2 (rOfT t) ⟨hr_p.le, hr_lt.le⟩
        rw [Real.norm_eq_abs] at this
        exact this.trans ((le_max_right _ _).trans (le_max_left _ _))
      constructor
      · rw [hq1_eq, abs_mul, abs_of_nonneg (pow_nonneg hr_p.le 4)]
        calc rOfT t ^ 4 * |evenDivSq Q1 (rOfT t)|
            ≤ (C0 ^ 4 * Real.exp (4 * t)) * Mmax :=
              mul_le_mul hr4 hm1 (abs_nonneg _) (by positivity)
          _ = Cfast * Real.exp (4 * t) := by dsimp [Cfast]; ring
      · rw [hq2_eq, abs_mul, abs_of_nonneg (pow_nonneg hr_p.le 4)]
        calc rOfT t ^ 4 * |evenDivSq Q2 (rOfT t)|
            ≤ (C0 ^ 4 * Real.exp (4 * t)) * Mmax :=
              mul_le_mul hr4 hm2 (abs_nonneg _) (by positivity)
          _ = Cfast * Real.exp (4 * t) := by dsimp [Cfast]; ring
    have hγ_le_T0 : ∀ t ≤ T₀, γ t = (1, 2) :=
      bryant_eq_one_two_of_fast_decay hCfast (fun t ht => hγ_der t (hI_down T₀ hT₀_mem t ht)) hfast
    have hγ_all_I : ∀ t ∈ I, γ t = (1, 2) := by
      intro t ht
      by_cases hle : t ≤ T₀
      · exact hγ_le_T0 t hle
      · have hT0_lt_t : T₀ < t := lt_of_not_ge hle
        obtain ⟨ε, hε, hε_mem⟩ := Metric.isOpen_iff.mp hI_open t ht
        let t_hi := t + ε / 2
        have ht_hi_gt : t < t_hi := by dsimp [t_hi]; linarith
        have ht_hi_mem : t_hi ∈ I := hε_mem (by
          rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left,
            abs_of_pos (by linarith : 0 < ε / 2)]
          linarith)
        have hIcc_I : Icc (T₀ - 1) t_hi ⊆ I := fun s hs => hI_down t_hi ht_hi_mem s hs.2
        have hcont1 : ContinuousOn γ (Icc (T₀ - 1) t_hi) := hγ_cont.mono hIcc_I
        obtain ⟨M_box, hM_box⟩ :=
          (isCompact_Icc : IsCompact (Icc (T₀ - 1) t_hi)).exists_bound_of_continuousOn hcont1
        let Ybox := max M_box 2 + 1
        let B : Set BryantODE.State := Icc (-Ybox) Ybox ×ˢ Icc (-Ybox) Ybox
        have hB_conv : Convex ℝ B := (convex_Icc _ _).prod (convex_Icc _ _)
        have hB_cpt : IsCompact B := isCompact_Icc.prod isCompact_Icc
        obtain ⟨Lip, hLip⟩ := ContDiffOn.exists_lipschitzOnWith
          BryantODE.contDiff_bryantVF.contDiffOn (by norm_num) hB_conv hB_cpt
        have hmem1 : ∀ s ∈ Ioo (T₀ - 1) t_hi, γ s ∈ B := by
          intro s hs
          have hns := hM_box s ⟨hs.1.le, hs.2.le⟩
          rw [Prod.norm_def] at hns
          have h1 : |((γ s).1)| ≤ Ybox := by
            have := (le_max_left |(γ s).1| |(γ s).2|).trans hns
            dsimp [Ybox]
            linarith [le_max_left M_box 2]
          have h2 : |((γ s).2)| ≤ Ybox := by
            have := (le_max_right |(γ s).1| |(γ s).2|).trans hns
            dsimp [Ybox]
            linarith [le_max_left M_box 2]
          exact ⟨abs_le.mp h1, abs_le.mp h2⟩
        have hmem2 : ∀ s ∈ Ioo (T₀ - 1) t_hi, (1, 2) ∈ B := fun _ _ => by
          have hY : 2 ≤ Ybox := by dsimp [Ybox]; linarith [le_max_right M_box (2 : ℝ)]
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        have heqOn := ODE_solution_unique_of_mem_Icc
          (v := fun _ p => BryantODE.bryantVF p) (s := fun _ => B) (K := Lip)
          (fun _ _ => hLip) ⟨by linarith, by linarith [ht_hi_gt]⟩ hcont1
          (fun s hs => hγ_der s (hIcc_I ⟨hs.1.le, hs.2.le⟩)) hmem1
          continuousOn_const (fun _ _ =>
            (hasDerivAt_const _ ((1 : ℝ), (2 : ℝ))).congr_deriv BryantODE.bryantVF_one_two.symm)
          hmem2 (hγ_le_T0 T₀ le_rfl)
        exact heqOn ⟨by linarith, by linarith [ht_hi_gt]⟩
    have hw_deriv_one : ∀ r : ℝ, 0 < r → deriv w r = 1 := by
      intro r hr
      have h1 := congrArg Prod.fst (hγ_all_I (radialTime w r) (hI_eq ▸ ⟨r, hr, rfl⟩))
      dsimp only [γ] at h1
      rwa [hr_inv r hr] at h1
    have hw_id_pos : ∀ r : ℝ, 0 ≤ r → w r = r := by
      intro r hr
      have hw_deriv_nn : ∀ u : ℝ, 0 ≤ u → deriv w u = 1 := by
        intro u hu
        rcases eq_or_lt_of_le hu with rfl | hup
        · exact hw1
        · exact hw_deriv_one u hup
      have hmono : MonotoneOn (fun u => w u - u) (Icc 0 r) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
          (hw_cd.continuous.continuousOn.sub continuousOn_id)
          (fun u _ => ((hw_cd.differentiable (by simp) u).hasDerivAt.sub
            (hasDerivAt_id u)).differentiableAt.differentiableWithinAt)
          (fun u hu => ?_)
        have hu' : u ∈ Ioo 0 r := by simpa [interior_Icc] using hu
        have hd := ((hw_cd.differentiable (by simp) u).hasDerivAt.sub (hasDerivAt_id u)).deriv
        change 0 ≤ deriv (w - id) u
        rw [hd, hw_deriv_nn u hu'.1.le]
        norm_num
      have hanti : AntitoneOn (fun u => w u - u) (Icc 0 r) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 r)
          (hw_cd.continuous.continuousOn.sub continuousOn_id)
          (fun u _ => ((hw_cd.differentiable (by simp) u).hasDerivAt.sub
            (hasDerivAt_id u)).differentiableAt.differentiableWithinAt)
          (fun u hu => ?_)
        have hu' : u ∈ Ioo 0 r := by simpa [interior_Icc] using hu
        have hd := ((hw_cd.differentiable (by simp) u).hasDerivAt.sub (hasDerivAt_id u)).deriv
        change deriv (w - id) u ≤ 0
        rw [hd, hw_deriv_nn u hu'.1.le]
        norm_num
      have h1 := hmono ⟨le_rfl, hr⟩ ⟨hr, le_rfl⟩ hr
      have h2 := hanti ⟨le_rfl, hr⟩ ⟨hr, le_rfl⟩ hr
      linarith [hw0]
    have hw_id : ∀ r : ℝ, w r = r := by
      intro r
      rcases le_or_gt 0 r with hr | hr
      · exact hw_id_pos r hr
      · have h1 := hw_id_pos (-r) (neg_nonneg.mpr hr.le)
        linarith [hw_odd r]
    have hg_eucl : g = euclideanMetric (E := BryantSpace) := by
      apply SmoothRiemannianMetric.ext_inner
      intro y u v
      rw [euclideanMetric_inner]
      let uE : BryantSpace := tangentSpaceModelContinuousLinearEquiv y u
      let vE : BryantSpace := tangentSpaceModelContinuousLinearEquiv y v
      by_cases hy : y = 0
      · subst hy
        change g.inner 0 uE vE = ⟪uE, vE⟫_ℝ
        exact hg_zero uE vE
      · change g.inner y uE vE = ⟪uE, vE⟫_ℝ
        rw [hg_ne hy uE vE, radialBilinearField_apply, hw_id ‖y‖,
          div_self (norm_ne_zero_iff.mpr hy)]
        ring
    exfalso
    exact hnotflat (hg_eucl ▸ isFlatMetric_euclideanMetric)
  · have hQ1_pos0 : 0 < Q1 0 := by linarith [hQ1_0]
    have hQ2_pos0 : 0 < Q2 0 := by linarith [hQ2_0]
    have hQ3_neg0 : Q3 0 < 0 := by linarith [hQ3_0]
    have hw'_cd : ContDiff ℝ ∞ (deriv w) := (contDiff_infty_iff_deriv.mp hw_cd).2
    let eps0 := min (min (Q1 0 / 2) (Q2 0 / 2)) (min (-Q3 0 / 2) (1 / 2 : ℝ))
    have heps0 : 0 < eps0 :=
      lt_min (lt_min (half_pos hQ1_pos0) (half_pos hQ2_pos0))
        (lt_min (half_pos (neg_pos.mpr hQ3_neg0)) (by norm_num))
    obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.continuousAt_iff.mp
      ((hQ1_cd.continuous.prodMk hQ2_cd.continuous).continuousAt (x := 0)) eps0 heps0
    obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := Metric.continuousAt_iff.mp
      ((hQ3_cd.continuous.prodMk hw'_cd.continuous).continuousAt (x := 0)) eps0 heps0
    obtain ⟨T', hT'⟩ := eventually_atBot.mp
      ((Metric.tendsto_nhds.mp hr_bot) (min δ₁ δ₂) (lt_min hδ₁ hδ₂))
    let T₀ := min 0 T'
    have hT₀_mem : T₀ ∈ I := hI_down 0 h0_mem T₀ (min_le_left _ _)
    have h_init : ∀ t ≤ T₀, γ t ∈ BryantODE.bryantRegion := by
      intro t ht
      have ht_mem : t ∈ I := hI_down T₀ hT₀_mem t ht
      have hr_p : 0 < rOfT t := (hr_mem t ht_mem).1
      have hr_lt : dist (rOfT t) 0 < min δ₁ δ₂ := by
        simpa [Real.dist_eq] using hT' t (ht.trans (min_le_right _ _))
      have hbd1 := hδ₁_spec (lt_of_lt_of_le hr_lt (min_le_left _ _))
      have hbd2 := hδ₂_spec (lt_of_lt_of_le hr_lt (min_le_right _ _))
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hbd1 hbd2
      have hq1_pos : 0 < Q1 (rOfT t) := by
        have := (abs_lt.mp ((le_max_left _ _).trans_lt hbd1)).1
        linarith [min_le_left (Q1 0 / 2) (Q2 0 / 2),
          min_le_left (min (Q1 0 / 2) (Q2 0 / 2)) (min (-Q3 0 / 2) (1 / 2 : ℝ))]
      have hq2_pos : 0 < Q2 (rOfT t) := by
        have := (abs_lt.mp ((le_max_right _ _).trans_lt hbd1)).1
        linarith [min_le_right (Q1 0 / 2) (Q2 0 / 2),
          min_le_left (min (Q1 0 / 2) (Q2 0 / 2)) (min (-Q3 0 / 2) (1 / 2 : ℝ))]
      have hq3_neg : Q3 (rOfT t) < 0 := by
        have := (abs_lt.mp ((le_max_left _ _).trans_lt hbd2)).2
        linarith [min_le_left (-Q3 0 / 2) (1 / 2 : ℝ),
          min_le_right (min (Q1 0 / 2) (Q2 0 / 2)) (min (-Q3 0 / 2) (1 / 2 : ℝ))]
      have hw'_pos : 0 < deriv w (rOfT t) := by
        have := (abs_lt.mp ((le_max_right _ _).trans_lt hbd2)).1
        rw [hw1] at this
        linarith [min_le_right (-Q3 0 / 2) (1 / 2 : ℝ),
          min_le_right (min (Q1 0 / 2) (Q2 0 / 2)) (min (-Q3 0 / 2) (1 / 2 : ℝ))]
      have hr2 : 0 < rOfT t ^ 2 := sq_pos_of_pos hr_p
      have hx_lt1 : (γ t).1 < 1 := by
        have h1 := mul_pos hr2 hq1_pos
        rw [← hw_exp (rOfT t)] at h1
        dsimp only [γ]; linarith
      have hy_gt2 : 2 < (γ t).2 := by
        have h1 := mul_pos hr2 hq2_pos
        rw [← hy_exp (rOfT t)] at h1
        dsimp only [γ]; linarith
      have hk_neg : BryantODE.bryantKernel (γ t) < 0 := by
        have h1 := mul_neg_of_pos_of_neg hr2 hq3_neg
        rw [← hk_exp (rOfT t)] at h1
        have hode2 := (hode (rOfT t) hr_p).2
        have hwp : 0 < w (rOfT t) := hw_pos _ hr_p
        have heq_k : BryantODE.bryantKernel (γ t) = w (rOfT t) * deriv (deriv w) (rOfT t) := by
          dsimp only [BryantODE.bryantKernel, γ]
          field_simp [hwp.ne'] at hode2 ⊢
          linarith
        linarith
      exact BryantODE.mem_bryantRegion_of hw'_pos hx_lt1 hk_neg
    have h_all_I : ∀ t ∈ I, γ t ∈ BryantODE.bryantRegion := by
      intro t ht
      by_cases hle : t ≤ T₀
      · exact h_init t hle
      · have hT0_lt : T₀ < t := lt_of_not_ge hle
        have hIcc_I : Icc T₀ t ⊆ I := fun s hs => hI_down t ht s hs.2
        exact BryantODE.mapsTo_bryantRegion_of_hasDerivAt_on_Icc
          (fun s hs => hγ_der s (hIcc_I hs)) (hγ_cont.mono hIcc_I)
          (h_init T₀ le_rfl) ⟨hT0_lt.le, le_rfl⟩
    have hw'_lt_one : ∀ r : ℝ, 0 < r → 0 < deriv w r ∧ deriv w r < 1 := by
      intro r hr
      have hR := h_all_I (radialTime w r) (hI_eq ▸ ⟨r, hr, rfl⟩)
      dsimp only [γ] at hR
      rw [hr_inv r hr] at hR
      exact ⟨hR.1, hR.2.1⟩
    have hw_le_id : ∀ r : ℝ, 0 ≤ r → w r ≤ r := by
      intro r hr
      have hw_d_le : ∀ u : ℝ, 0 ≤ u → deriv w u ≤ 1 := fun u hu => by
        rcases eq_or_lt_of_le hu with rfl | hup
        · rw [hw1]
        · exact (hw'_lt_one u hup).2.le
      have hmono : MonotoneOn (fun u => u - w u) (Icc 0 r) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
          (continuousOn_id.sub hw_cd.continuous.continuousOn)
          (fun u _ => ((hasDerivAt_id u).sub
            (hw_cd.differentiable (by simp) u).hasDerivAt).differentiableAt.differentiableWithinAt)
          (fun u hu => ?_)
        have hu' : u ∈ Ioo 0 r := by simpa [interior_Icc] using hu
        have hd := ((hasDerivAt_id u).sub
          (hw_cd.differentiable (by simp) u).hasDerivAt).deriv
        change 0 ≤ deriv (id - w) u
        rw [hd]
        linarith [hw_d_le u hu'.1.le]
      have h1 := hmono ⟨le_rfl, hr⟩ ⟨hr, le_rfl⟩ hr
      linarith [hw0]
    have hI_univ : I = univ := by
      by_contra hnu
      obtain ⟨T_out, hT_out⟩ := ne_univ_iff_exists_notMem I |>.mp hnu
      have hlt_T : ∀ t ∈ I, t < T_out := by
        intro t ht
        by_contra hge
        exact hT_out (hI_down t ht T_out (le_of_not_gt hge))
      let R := Real.exp (max T_out 1)
      have hR_ge1 : 1 ≤ R := by
        dsimp only [R]
        calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
          _ ≤ Real.exp (max T_out 1) :=
            Real.exp_le_exp.mpr (le_trans zero_le_one (le_max_right T_out 1))
      have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
      have hlog_le : Real.log R ≤ radialTime w R := by
        have hcont_inv : ContinuousOn (fun u : ℝ => u⁻¹) (Icc 1 R) :=
          continuousOn_id.inv₀ fun u hu => (lt_of_lt_of_le zero_lt_one hu.1).ne'
        have hcont_w : ContinuousOn (fun u : ℝ => (w u)⁻¹) (Icc 1 R) :=
          hw_cd.continuous.continuousOn.inv₀ fun u hu =>
            (hw_pos u (lt_of_lt_of_le zero_lt_one hu.1)).ne'
        have hint1 : IntervalIntegrable (fun u : ℝ => u⁻¹) volume 1 R :=
          (uIcc_of_le hR_ge1 ▸ hcont_inv).intervalIntegrable
        have hint2 : IntervalIntegrable (fun u : ℝ => (w u)⁻¹) volume 1 R :=
          (uIcc_of_le hR_ge1 ▸ hcont_w).intervalIntegrable
        have hmono : ∫ u in (1 : ℝ)..R, u⁻¹ ≤ ∫ u in (1 : ℝ)..R, (w u)⁻¹ :=
          intervalIntegral.integral_mono_on hR_ge1 hint1 hint2 fun u hu =>
            inv_anti₀ (hw_pos u (lt_of_lt_of_le zero_lt_one hu.1))
              (hw_le_id u (zero_le_one.trans hu.1))
        have hlog : ∫ u in (1 : ℝ)..R, u⁻¹ = Real.log R := by
          have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun u hu => by
              rw [uIcc_of_le hR_ge1] at hu
              exact Real.hasDerivAt_log (lt_of_lt_of_le zero_lt_one hu.1).ne')
            hint1
          simpa [Real.log_one] using h1
        rwa [hlog] at hmono
      have hR_mem : radialTime w R ∈ I := hI_eq ▸ ⟨R, hR_pos, rfl⟩
      have hlt := hlt_T (radialTime w R) hR_mem
      have hlog_eq : Real.log R = max T_out 1 := Real.log_exp _
      linarith [le_max_left T_out 1]
    have hγ_all : IsIntegralCurve γ (fun _ => BryantODE.bryantVF) := fun t =>
      hγ_der t (hI_univ ▸ mem_univ t)
    have hγ_reg : ∀ t, γ t ∈ BryantODE.bryantRegion := fun t =>
      h_all_I t (hI_univ ▸ mem_univ t)
    obtain ⟨τ, hτ_eq⟩ := exists_shift_eq_of_mem_bryantRegion hγ_all hγ_reg
      bryantTraj_spec.1 bryantTraj_spec.2.1
    let lam : ℝ := w (rOfT 0) / bryantWT τ
    have hlam_pos : 0 < lam := div_pos (hw_pos _ (hr_mem 0 h0_mem).1) (bryantWT_pos τ)
    have hwt_eq : ∀ t : ℝ, w (rOfT t) = lam * bryantWT (t + τ) := by
      let q_w : ℝ → ℝ := fun t => w (rOfT t) / bryantWT (t + τ)
      have hq_der0 : ∀ t : ℝ, HasDerivAt q_w 0 t := by
        intro t
        have ht_I : t ∈ I := hI_univ ▸ mem_univ t
        have h1 : HasDerivAt (fun s => w (rOfT s)) (deriv w (rOfT t) * w (rOfT t)) t :=
          (hw_cd.differentiable (by simp) _).hasDerivAt.comp t (hr_deriv t ht_I)
        have h2 : HasDerivAt (fun s => bryantWT (s + τ))
            ((bryantTraj (t + τ)).1 * bryantWT (t + τ)) t := by
          have h := (bryantWT_hasDerivAt (t + τ)).comp_add_const t τ
          simpa [Function.comp_def] using h
        have hdiv := h1.div h2 (bryantWT_pos (t + τ)).ne'
        refine hdiv.congr_deriv ?_
        have hfst : deriv w (rOfT t) = (bryantTraj (t + τ)).1 := by
          simpa [γ] using congrArg Prod.fst (hτ_eq t)
        rw [hfst]
        field_simp [(bryantWT_pos (t + τ)).ne']
        ring
      have hq_const : ∀ t : ℝ, q_w t = q_w 0 := by
        intro t
        exact is_const_of_deriv_eq_zero (fun s => (hq_der0 s).differentiableAt)
          (fun s => (hq_der0 s).deriv) t 0
      intro t
      have h1 := hq_const t
      dsimp only [q_w] at h1
      rw [zero_add] at h1
      have hne := (bryantWT_pos (t + τ)).ne'
      calc w (rOfT t) = q_w t * bryantWT (t + τ) := by
            dsimp [q_w]; field_simp [hne]
        _ = lam * bryantWT (t + τ) := by dsimp only [q_w, lam]; rw [h1]
    have hrt_eq : ∀ t : ℝ, rOfT t = lam * bryantRT (t + τ) := by
      let d : ℝ → ℝ := fun t => rOfT t - lam * bryantRT (t + τ)
      have hd_der0 : ∀ t : ℝ, HasDerivAt d 0 t := by
        intro t
        have ht_I : t ∈ I := hI_univ ▸ mem_univ t
        have h1 := hr_deriv t ht_I
        have h2 := ((bryantRT_hasDerivAt (t + τ)).comp_add_const t τ).const_mul lam
        refine (h1.sub h2).congr_deriv ?_
        simp [hwt_eq t]
      have hd_const : ∀ t s : ℝ, d t = d s := fun t s =>
        is_const_of_deriv_eq_zero (fun u => (hd_der0 u).differentiableAt)
          (fun u => (hd_der0 u).deriv) t s
      have hd_lim : Tendsto d atBot (𝓝 0) := by
        have hrt_bot : Tendsto (fun t => bryantRT (t + τ)) atBot (𝓝 0) :=
          bryantRT_tendsto_atBot.comp (tendsto_id.atBot_add tendsto_const_nhds)
        simpa using hr_bot.sub (hrt_bot.const_mul lam)
      intro t
      have hc : Tendsto (fun _ : ℝ => d t) atBot (𝓝 (d t)) := tendsto_const_nhds
      have hc' : Tendsto d atBot (𝓝 (d t)) := hc.congr (hd_const t)
      have h0 : d t = 0 := tendsto_nhds_unique hc' hd_lim
      dsimp [d] at h0
      linarith
    refine ⟨lam, hlam_pos, fun r => ?_⟩
    have hw_pos_eq : ∀ r : ℝ, 0 < r → w r = lam * bryantW (r / lam) := by
      intro r hr
      let t := radialTime w r
      have hr_eq : rOfT t = r := hr_inv r hr
      have hrt : r = lam * bryantRT (t + τ) := hr_eq ▸ hrt_eq t
      have hdiv : r / lam = bryantRT (t + τ) := by
        rw [hrt, mul_div_cancel_left₀ _ hlam_pos.ne']
      have htr : bryantTOfR (r / lam) = t + τ := by
        rw [hdiv, bryantTOfR_spec.2.1]
      rw [bryantW_eq_wt (div_pos hr hlam_pos), htr, ← hwt_eq t, hr_eq]
    rcases lt_trichotomy r 0 with hrn | rfl | hrp
    · have h1 := hw_pos_eq (-r) (neg_pos.mpr hrn)
      rw [hw_odd r, neg_div, bryantW_odd (r / lam)] at h1
      linarith
    · simp [hw0, bryantW_zero]
    · exact hw_pos_eq r hrp

private def scaleDiffeo (lam : ℝ) (hlam : 0 < lam) :
    Diffeomorph 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace) BryantSpace BryantSpace ∞ where
  toFun x := lam • x
  invFun x := lam⁻¹ • x
  left_inv x := by simp [smul_smul, inv_mul_cancel₀ hlam.ne']
  right_inv x := by simp [smul_smul, mul_inv_cancel₀ hlam.ne']
  contMDiff_toFun := (contDiff_const_smul lam).contMDiff
  contMDiff_invFun := (contDiff_const_smul lam⁻¹).contMDiff

private lemma scaleDiffeo_zero (lam : ℝ) (hlam : 0 < lam) : scaleDiffeo lam hlam 0 = 0 := by
  change lam • (0 : BryantSpace) = 0
  simp

private lemma scaleDiffeo_mfderiv (lam : ℝ) (hlam : 0 < lam) (x : BryantSpace)
    (v : TangentSpace 𝓘(ℝ, BryantSpace) x) :
    mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace) (scaleDiffeo lam hlam) x v =
      (tangentSpaceModelContinuousLinearEquiv (scaleDiffeo lam hlam x)).symm
        (lam • tangentSpaceModelContinuousLinearEquiv x v) := by
  have hfd : HasFDerivAt (fun y : BryantSpace => lam • y)
      (lam • ContinuousLinearMap.id ℝ BryantSpace) x :=
    (hasFDerivAt_id x).const_smul lam
  rw [mfderiv_eq_fderiv]
  change fderiv ℝ (fun y : BryantSpace => lam • y) x v = _
  rw [hfd.fderiv]
  rfl

private lemma isBryantSoliton_isometric_to_bryantMetric
    {h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace}
    {f : C^∞⟮𝓘(ℝ, BryantSpace), BryantSpace; ℝ⟯}
    (hB : IsBryantSoliton h f) :
    ∃ c : ℝ, 0 < c ∧
      ∃ Φ : BryantSpace ≃ₘ⟮𝓘(ℝ, BryantSpace), 𝓘(ℝ, BryantSpace)⟯ BryantSpace,
        Φ 0 = 0 ∧
        ∀ (x : BryantSpace) (v w : TangentSpace 𝓘(ℝ, BryantSpace) x),
          h.inner (Φ x)
            (mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace) (Φ : BryantSpace → BryantSpace) x v)
            (mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace) (Φ : BryantSpace → BryantSpace) x w) =
            c * bryantMetric.inner x v w := by
  have hc := hB.1.1
  have hsol := hB.1.2
  have hsym := hB.2.1
  have hfsym := hB.2.2.1
  have hnotflat := hB.2.2.2
  let Φg := radialGaugeDiffeo hsym hc
  let g := Diffeomorph.pullbackMetric h Φg
  let φ : C^∞⟮𝓘(ℝ, BryantSpace), BryantSpace; ℝ⟯ := f.comp Φg.toContMDiffMap
  let w := radialGaugeW h hsym hc
  let f₀ := radialGaugeF hsym hc f
  have hg_sol : ∀ x v u, ricciTensor g x v u = hessFun g φ x v u := by
    intro x v u
    dsimp only [g, φ]
    rw [ricciTensor_pullback, ← Diffeomorph.pullbackMetricCross_eq_pullbackMetric,
      hessFun_pullbackCross]
    exact hsol (Φg x) _ _
  have hg_notflat : ¬ IsFlatMetric g := by
    intro hflat
    apply hnotflat
    intro x
    obtain ⟨y, rfl⟩ := Φg.surjective x
    ext slots
    let df_inv : TangentSpace 𝓘(ℝ, BryantSpace) (Φg y) →L[ℝ] TangentSpace 𝓘(ℝ, BryantSpace) y :=
      mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace) (Φg.symm : BryantSpace → BryantSpace) (Φg y)
    have hchain : ∀ v : TangentSpace 𝓘(ℝ, BryantSpace) (Φg y),
        mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace) (Φg : BryantSpace → BryantSpace) y
          (df_inv v) = v := by
      intro v
      have hid : (Φg : BryantSpace → BryantSpace) ∘ (Φg.symm : BryantSpace → BryantSpace) = id :=
        funext fun z => Φg.apply_symm_apply z
      have hd1 : MDifferentiableAt 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace)
          (Φg : BryantSpace → BryantSpace) y :=
        Φg.contMDiff.mdifferentiableAt (by simp)
      have hd2 : MDifferentiableAt 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace)
          (Φg.symm : BryantSpace → BryantSpace) (Φg y) :=
        Φg.symm.contMDiff.mdifferentiableAt (by simp)
      have hc := mfderiv_comp (Φg y) (show MDifferentiableAt _ _ (Φg : BryantSpace → BryantSpace)
          (Φg.symm (Φg y)) by simpa [Φg.symm_apply_apply] using hd1) hd2
      rw [hid, mfderiv_id, Φg.symm_apply_apply] at hc
      exact (congrArg (fun L => L v) hc).symm
    have hrm := metricRm04Standard_pullback h Φg y
      (df_inv (slots 0)) (df_inv (slots 1)) (df_inv (slots 2)) (df_inv (slots 3))
    rw [hchain (slots 0), hchain (slots 1), hchain (slots 2), hchain (slots 3)] at hrm
    have h0 : metricRm04StandardAt g y
        (df_inv (slots 0)) (df_inv (slots 1)) (df_inv (slots 2)) (df_inv (slots 3)) = 0 := by
      rw [metricRm04StandardAt_apply]
      rw [hflat y]
      simp
    have hslots : slots = vec4 (slots 0) (slots 1) (slots 2) (slots 3) := by
      funext i; fin_cases i <;> rfl
    change (metricRm04At h (Φg y)) slots = 0
    rw [hslots, ← metricRm04StandardAt_apply, ← hrm]
    exact h0
  have hode := radialMetric_ricci_hess_ode g φ w f₀ (radialGaugeW_contDiff hsym hc)
    (fun _ hr => radialGaugeW_pos hsym hc hr) (radialGaugeF_contDiff hsym hc f)
    (fun hy u v => radialGaugeDiffeo_inner_ne_zero hsym hc hy u v)
    (fun y => radialGauge_potential_eq hsym hc hfsym y) hg_sol
  obtain ⟨lam₁, hlam₁, hw_lam₁⟩ := radial_soliton_eq_bryantW_scale g w f₀
    (radialGaugeW_contDiff hsym hc) (radialGaugeW_odd hsym hc) (radialGaugeW_deriv_zero hsym hc)
    (fun _ hr => radialGaugeW_pos hsym hc hr) (radialGaugeF_contDiff hsym hc f)
    (radialGaugeF_even hsym hc hfsym) (fun u v => radialGaugeDiffeo_inner_zero hsym hc u v)
    (fun hy u v => radialGaugeDiffeo_inner_ne_zero hsym hc hy u v) hode hg_notflat
  have hb_ode := radialMetric_ricci_hess_ode bryantMetric bryantPotential
    bryantMetricW bryantMetricF bryantMetricWF_spec.1 bryantMetricWF_spec.2.2.2.1
    bryantMetricWF_spec.2.2.2.2.2.1 (fun hy u v => bryantMetric_inner_ne_zero hy u v)
    (fun _ => rfl) (fun x v u => bryantMetric_isSteadySoliton.2 x v u)
  obtain ⟨lam₀, hlam₀, hw_lam₀⟩ := radial_soliton_eq_bryantW_scale bryantMetric
    bryantMetricW bryantMetricF bryantMetricWF_spec.1 bryantMetricWF_spec.2.1
    bryantMetricWF_spec.2.2.1 bryantMetricWF_spec.2.2.2.1
    bryantMetricWF_spec.2.2.2.2.2.1 bryantMetricWF_spec.2.2.2.2.2.2.1
    bryantMetric_inner_zero (fun hy u v => bryantMetric_inner_ne_zero hy u v)
    hb_ode bryantMetric_not_flat
  let lam := lam₁ / lam₀
  have hlam : 0 < lam := div_pos hlam₁ hlam₀
  have hw_eq : ∀ r : ℝ, w r = lam * bryantMetricW (r / lam) := by
    intro r
    rw [hw_lam₁ r, hw_lam₀ (r / lam)]
    have harg : (r / lam) / lam₀ = r / lam₁ := by
      dsimp only [lam]; field_simp [hlam₀.ne', hlam₁.ne']
    rw [harg]
    dsimp only [lam]
    field_simp [hlam₀.ne', hlam₁.ne']
  let S := scaleDiffeo lam hlam
  let Φ := S.trans Φg
  refine ⟨lam ^ 2, sq_pos_of_pos hlam, Φ, ?_, ?_⟩
  · simp [Φ, S, scaleDiffeo_zero, Φg, radialGaugeDiffeo_zero]
  · intro x v w_vec
    have hcomp : (Φ : BryantSpace → BryantSpace) = (Φg : BryantSpace → BryantSpace) ∘ S := rfl
    have hdS : MDifferentiableAt 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace)
        (S : BryantSpace → BryantSpace) x :=
      S.contMDiff.mdifferentiableAt (by simp)
    have hdΦg : MDifferentiableAt 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace)
        (Φg : BryantSpace → BryantSpace) (S x) :=
      Φg.contMDiff.mdifferentiableAt (by simp)
    have hmf_comp := mfderiv_comp x hdΦg hdS
    rw [hcomp, hmf_comp]
    simp only [ContinuousLinearMap.comp_apply]
    have hpull : h.inner (Φg (S x))
        (mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace) (Φg : BryantSpace → BryantSpace) (S x)
          (mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace) (S : BryantSpace → BryantSpace) x v))
        (mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace) (Φg : BryantSpace → BryantSpace) (S x)
          (mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace) (S : BryantSpace → BryantSpace) x w_vec)) =
        g.inner (S x)
          (mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace) (S : BryantSpace → BryantSpace) x v)
          (mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace) (S : BryantSpace → BryantSpace) x w_vec) :=
      (Diffeomorph.pullbackMetric_inner h Φg (S x) _ _).symm
    change h.inner (Φg (S x)) _ _ = _
    rw [hpull, scaleDiffeo_mfderiv lam hlam x v, scaleDiffeo_mfderiv lam hlam x w_vec]
    let vE : BryantSpace := tangentSpaceModelContinuousLinearEquiv x v
    let wE : BryantSpace := tangentSpaceModelContinuousLinearEquiv x w_vec
    change g.inner (lam • x) (lam • vE) (lam • wE) = lam ^ 2 * bryantMetric.inner x vE wE
    by_cases hx : x = 0
    · subst hx
      rw [smul_zero, radialGaugeDiffeo_inner_zero, bryantMetric_inner_zero,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      ring
    · have hlx : lam • x ≠ 0 := smul_ne_zero hlam.ne' hx
      rw [radialGaugeDiffeo_inner_ne_zero hsym hc hlx, bryantMetric_inner_ne_zero hx,
        radialBilinearField_apply, radialBilinearField_apply]
      have hnorm : ‖lam • x‖ = lam * ‖x‖ := by
        rw [norm_smul, Real.norm_of_nonneg hlam.le]
      have hw_ratio : w ‖lam • x‖ / ‖lam • x‖ = bryantMetricW ‖x‖ / ‖x‖ := by
        rw [hnorm, hw_eq (lam * ‖x‖), mul_div_cancel_left₀ _ hlam.ne']
        field_simp [hlam.ne', (norm_pos_iff.mpr hx).ne']
      rw [hw_ratio, hnorm, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      have h1 : ⟪lam • x, lam • vE⟫_ℝ / (lam * ‖x‖) = lam * (⟪x, vE⟫_ℝ / ‖x‖) := by
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        field_simp [hlam.ne', (norm_pos_iff.mpr hx).ne']
      have h2 : ⟪lam • x, lam • wE⟫_ℝ / (lam * ‖x‖) = lam * (⟪x, wE⟫_ℝ / ‖x‖) := by
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        field_simp [hlam.ne', (norm_pos_iff.mpr hx).ne']
      rw [h1, h2]
      ring

/-- Uniqueness of the 3D Bryant steady gradient Ricci soliton up to positive scaling
(`BryantSolitonUniqueStatement`). -/
theorem bryantSoliton_unique : BryantSolitonUniqueStatement := by
  intro h f h' f' hB hB'
  obtain ⟨c₁, hc₁, Φ₁, _, hΦ₁⟩ := isBryantSoliton_isometric_to_bryantMetric hB
  obtain ⟨c₂, hc₂, Φ₂, _, hΦ₂⟩ := isBryantSoliton_isometric_to_bryantMetric hB'
  refine ⟨c₂ / c₁, div_pos hc₂ hc₁, Φ₁.symm.trans Φ₂, fun x v w => ?_⟩
  obtain ⟨y, rfl⟩ := Φ₁.surjective x
  have hcomp : (Φ₁.symm.trans Φ₂ : BryantSpace → BryantSpace) =
      (Φ₂ : BryantSpace → BryantSpace) ∘ (Φ₁.symm : BryantSpace → BryantSpace) := rfl
  have hd1 : MDifferentiableAt 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace)
      (Φ₁.symm : BryantSpace → BryantSpace) (Φ₁ y) :=
    Φ₁.symm.contMDiff.mdifferentiableAt (by simp)
  have hd2 : MDifferentiableAt 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace)
      (Φ₂ : BryantSpace → BryantSpace) (Φ₁.symm (Φ₁ y)) :=
    Φ₂.contMDiff.mdifferentiableAt (by simp)
  have hmf := mfderiv_comp (Φ₁.toEquiv y) hd2 hd1
  rw [hcomp, hmf]
  simp only [ContinuousLinearMap.comp_apply]
  let v' : TangentSpace 𝓘(ℝ, BryantSpace) y :=
    mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace)
      (Φ₁.symm : BryantSpace → BryantSpace) (Φ₁ y) v
  let w' : TangentSpace 𝓘(ℝ, BryantSpace) y :=
    mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace)
      (Φ₁.symm : BryantSpace → BryantSpace) (Φ₁ y) w
  have hd1_phi : MDifferentiableAt 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace)
      (Φ₁ : BryantSpace → BryantSpace) y :=
    Φ₁.contMDiff.mdifferentiableAt (by simp)
  have hchain : ∀ z : TangentSpace 𝓘(ℝ, BryantSpace) (Φ₁ y),
      mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace) (Φ₁ : BryantSpace → BryantSpace) y
        (mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace)
          (Φ₁.symm : BryantSpace → BryantSpace) (Φ₁ y) z) = z := by
    intro z
    have hid : (Φ₁ : BryantSpace → BryantSpace) ∘ (Φ₁.symm : BryantSpace → BryantSpace) = id :=
      funext fun q => Φ₁.apply_symm_apply q
    have hc_comp := mfderiv_comp (Φ₁ y) (by simpa [Φ₁.symm_apply_apply] using hd1_phi) hd1
    rw [hid, mfderiv_id, Φ₁.symm_apply_apply] at hc_comp
    exact (congrArg (fun L => L z) hc_comp).symm
  have hv_eq : mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace)
      (Φ₁ : BryantSpace → BryantSpace) y v' = v := hchain v
  have hw_eq : mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace)
      (Φ₁ : BryantSpace → BryantSpace) y w' = w := hchain w
  have h_right : h.inner (Φ₁ y) v w = c₁ * bryantMetric.inner y v' w' := by
    rw [← hv_eq, ← hw_eq]
    exact hΦ₁ y v' w'
  have h_left : h'.inner ((Φ₁.symm.trans Φ₂) (Φ₁ y))
      (mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace)
        (Φ₂ : BryantSpace → BryantSpace) (Φ₁.symm (Φ₁ y))
        (mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace)
          (Φ₁.symm : BryantSpace → BryantSpace) (Φ₁ y) v))
      (mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace)
        (Φ₂ : BryantSpace → BryantSpace) (Φ₁.symm (Φ₁ y))
        (mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace)
          (Φ₁.symm : BryantSpace → BryantSpace) (Φ₁ y) w)) =
      c₂ * bryantMetric.inner y v' w' := by
    have h1 := hΦ₂ (Φ₁.symm (Φ₁ y))
      (mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace)
        (Φ₁.symm : BryantSpace → BryantSpace) (Φ₁ y) v)
      (mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace)
        (Φ₁.symm : BryantSpace → BryantSpace) (Φ₁ y) w)
    have hbm : ∀ (z : BryantSpace) (_ : z = y)
        (u₁ : TangentSpace 𝓘(ℝ, BryantSpace) z) (u₂ : TangentSpace 𝓘(ℝ, BryantSpace) y)
        (w₁ : TangentSpace 𝓘(ℝ, BryantSpace) z) (w₂ : TangentSpace 𝓘(ℝ, BryantSpace) y),
        tangentSpaceModelContinuousLinearEquiv z u₁ =
          tangentSpaceModelContinuousLinearEquiv y u₂ →
        tangentSpaceModelContinuousLinearEquiv z w₁ =
          tangentSpaceModelContinuousLinearEquiv y w₂ →
        bryantMetric.inner z u₁ w₁ = bryantMetric.inner y u₂ w₂ := by
      rintro z rfl u₁ u₂ w₁ w₂ hu hw
      rw [(tangentSpaceModelContinuousLinearEquiv z).injective hu,
        (tangentSpaceModelContinuousLinearEquiv z).injective hw]
    rw [hbm (Φ₁.symm (Φ₁ y)) (Φ₁.symm_apply_apply y) _ v' _ w' rfl rfl] at h1
    exact h1
  refine h_left.trans ?_
  calc c₂ * bryantMetric.inner y v' w'
      = c₂ / c₁ * (c₁ * bryantMetric.inner y v' w') := by field_simp [hc₁.ne']
    _ = c₂ / c₁ * h.inner (Φ₁ y) v w := by rw [h_right]

/-- Positive sectional curvature for every 3D Bryant steady soliton
(`BryantSolitonPositiveCurvatureStatement`). -/
theorem bryantSoliton_posCurv : BryantSolitonPositiveCurvatureStatement := by
  intro h f hB x v w hvw
  obtain ⟨c, hc, Φ, _, hΦ⟩ := isBryantSoliton_isometric_to_bryantMetric hB
  have hpull : Diffeomorph.pullbackMetric h Φ = scaleMetric c hc bryantMetric := by
    apply SmoothRiemannianMetric.ext_inner
    intro y u z
    rw [Diffeomorph.pullbackMetric_inner, scaleMetric_inner, hΦ y u z]
  obtain ⟨y, rfl⟩ := Φ.surjective x
  let v' : TangentSpace 𝓘(ℝ, BryantSpace) y :=
    mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace)
      (Φ.symm : BryantSpace → BryantSpace) (Φ y) v
  let w' : TangentSpace 𝓘(ℝ, BryantSpace) y :=
    mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace)
      (Φ.symm : BryantSpace → BryantSpace) (Φ y) w
  have hd1 : MDifferentiableAt 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace)
      (Φ : BryantSpace → BryantSpace) y :=
    Φ.contMDiff.mdifferentiableAt (by simp)
  have hd2 : MDifferentiableAt 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace)
      (Φ.symm : BryantSpace → BryantSpace) (Φ y) :=
    Φ.symm.contMDiff.mdifferentiableAt (by simp)
  have hchain : ∀ z : TangentSpace 𝓘(ℝ, BryantSpace) (Φ y),
      mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace) (Φ : BryantSpace → BryantSpace) y
        (mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace) (Φ.symm : BryantSpace → BryantSpace)
          (Φ y) z) = z := by
    intro z
    have hid : (Φ : BryantSpace → BryantSpace) ∘ (Φ.symm : BryantSpace → BryantSpace) = id :=
      funext fun q => Φ.apply_symm_apply q
    have hc_comp := mfderiv_comp (Φ y) (by simpa [Φ.symm_apply_apply] using hd1) hd2
    rw [hid, mfderiv_id, Φ.symm_apply_apply] at hc_comp
    exact (congrArg (fun L => L z) hc_comp).symm
  have hv_eq : mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace)
      (Φ : BryantSpace → BryantSpace) y v' = v := hchain v
  have hw_eq : mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace)
      (Φ : BryantSpace → BryantSpace) y w' = w := hchain w
  have hli' : LinearIndependent ℝ ![v', w'] := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have ha' := congrArg (mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace)
      (Φ : BryantSpace → BryantSpace) y) ha
    have ha'' : a 0 • v + a 1 • w = 0 := by
      simpa [Fin.sum_univ_two, map_add, map_smul, hv_eq, hw_eq] using ha'
    exact (Fintype.linearIndependent_iff.mp hvw) a (by simpa [Fin.sum_univ_two] using ha'') i
  have hsec_pb := sectionalCurvature_pullback h Φ y v' w'
  rw [hv_eq, hw_eq, hpull, sectionalCurvature_scaleMetric] at hsec_pb
  change 0 < sectionalCurvature h (Φ y) v w
  rw [← hsec_pb]
  exact mul_pos (inv_pos.mpr hc) (bryantMetric_posCurv y v' w' hli')

private lemma bryantMetric_isTipAtOrigin : IsTipAtOrigin bryantMetric := by
  obtain ⟨C, hC⟩ :=
    isSteadyGradientRicciSoliton_scalar_add_normGradSq_constant bryantMetric_isSteadySoliton
  have hf_even : ∀ r, bryantMetricF (-r) = bryantMetricF r := bryantMetricWF_spec.2.2.2.2.2.2.1
  have hf_cd : ContDiff ℝ ∞ bryantMetricF := bryantMetricWF_spec.2.2.2.2.2.1
  have hf'_zero : deriv bryantMetricF 0 = 0 :=
    deriv_zero_eq_zero_of_even (hf_cd.differentiable (by simp) 0) hf_even
  have hf''_pos : ∀ r : ℝ, 0 < r → 0 < deriv (deriv bryantMetricF) r := by
    intro r hr
    rw [(bryantMetricWF_spec.2.2.2.2.2.2.2.1 r hr).1]
    have hconc := (bryantMetricWF_spec.2.2.2.2.1 r hr).1
    have hwp := bryantMetricWF_spec.2.2.2.1 r hr
    exact div_pos (by linarith) hwp
  have hf'_pos : ∀ r : ℝ, 0 < r → 0 < deriv bryantMetricF r := by
    intro r hr
    have hmono : StrictMonoOn (deriv bryantMetricF) (Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0)
        (contDiff_infty_iff_deriv.mp hf_cd).2.continuous.continuousOn fun u hu => ?_
      rw [interior_Ici] at hu
      exact hf''_pos u hu
    rw [← hf'_zero]
    exact hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hr.le) hr
  have hgrad_zero : gradFun bryantMetric bryantPotential 0 = 0 := by
    let g : ℝ → ℝ := fun r => bryantMetricF r - bryantMetricF 0
    have hg_cd : ContDiff ℝ ∞ g := hf_cd.sub contDiff_const
    have hg_even : ∀ r, g (-r) = g r := fun r => by simp [g, hf_even r]
    have hg0 : g 0 = 0 := by simp [g]
    have hpot_eq : (bryantPotential : BryantSpace → ℝ) =
        fun y => bryantMetricF 0 + ‖y‖ ^ 2 * evenDivSq g ‖y‖ := by
      funext y
      change bryantMetricF ‖y‖ = _
      have h1 := sq_mul_evenDivSq_eq hg_cd hg_even hg0 ‖y‖
      dsimp [g] at h1
      linarith
    have hns_der : HasFDerivAt (fun y : BryantSpace => ‖y‖ ^ 2) (0 : BryantSpace →L[ℝ] ℝ) 0 := by
      have h1 :=
        (hasFDerivAt_id (0 : BryantSpace)).inner (𝕜 := ℝ) (hasFDerivAt_id (0 : BryantSpace))
      have h2 : (fun t : BryantSpace => ⟪id t, id t⟫_ℝ) = fun y => ‖y‖ ^ 2 :=
        funext fun z => real_inner_self_eq_norm_sq z
      rw [h2] at h1
      exact h1.congr_fderiv (ContinuousLinearMap.ext fun v => by simp)
    have hq_cd : ContDiff ℝ ∞ (fun y : BryantSpace => evenDivSq g ‖y‖) :=
      contDiff_norm_comp_of_even (evenDivSq_contDiff hg_cd) (evenDivSq_even hg_cd hg_even)
    have hq_der : HasFDerivAt (fun y : BryantSpace => evenDivSq g ‖y‖)
        (fderiv ℝ (fun y : BryantSpace => evenDivSq g ‖y‖) 0) 0 :=
      (hq_cd.differentiable (by simp) 0).hasFDerivAt
    have hpot_der :
        HasFDerivAt (bryantPotential : BryantSpace → ℝ) (0 : BryantSpace →L[ℝ] ℝ) 0 := by
      rw [hpot_eq]
      have hm := (hns_der.mul hq_der).const_add (bryantMetricF 0)
      refine hm.congr_fderiv ?_
      ext v
      simp
    have hmf0 : mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, ℝ) (bryantPotential : BryantSpace → ℝ) 0 = 0 := by
      rw [mfderiv_eq_fderiv]
      exact hpot_der.fderiv
    exact gradFun_eq_zero_of_mfderiv_eq_zero bryantMetric _ hmf0
  have hC_eq : C = metricScalarAt bryantMetric 0 := by
    have h0 := hC 0
    simp only [normGradSqFun_def, hgrad_zero, map_zero, add_zero] at h0
    exact h0.symm
  have hgrad_ne : ∀ {x : BryantSpace}, x ≠ 0 →
      gradFun bryantMetric bryantPotential x =
        (tangentSpaceModelContinuousLinearEquiv x).symm
          (deriv bryantMetricF ‖x‖ • NormedSpace.normalize x) := by
    intro x hx
    have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hf_der : HasFDerivAt (bryantPotential : BryantSpace → ℝ)
        ((deriv bryantMetricF ‖x‖ / ‖x‖) • innerSL ℝ x) x := by
      have h1 : HasDerivAt bryantMetricF (deriv bryantMetricF ‖x‖) ‖x‖ :=
        (hf_cd.differentiable (by simp) ‖x‖).hasDerivAt
      have h2 := h1.comp_hasFDerivAt x (hasFDerivAt_norm_ne_zero hx)
      refine h2.congr_fderiv ?_
      ext v
      simp [smul_smul, div_eq_mul_inv]
    have hinner : ∀ z : TangentSpace 𝓘(ℝ, BryantSpace) x,
        bryantMetric.inner x (gradFun bryantMetric bryantPotential x) z =
          bryantMetric.inner x ((tangentSpaceModelContinuousLinearEquiv x).symm
            (deriv bryantMetricF ‖x‖ • NormedSpace.normalize x)) z := by
      intro z
      rw [inner_gradFun, mfderiv_eq_fderiv]
      change fderiv ℝ (bryantPotential : BryantSpace → ℝ) x z = _
      rw [hf_der.fderiv]
      let zE : BryantSpace := tangentSpaceModelContinuousLinearEquiv x z
      have hz_eq : z = (tangentSpaceModelContinuousLinearEquiv x).symm zE :=
        ((tangentSpaceModelContinuousLinearEquiv x).symm_apply_apply z).symm
      rw [hz_eq]
      change (deriv bryantMetricF ‖x‖ / ‖x‖) * ⟪x, zE⟫_ℝ =
        bryantMetric.inner x (deriv bryantMetricF ‖x‖ • NormedSpace.normalize x) zE
      rw [bryantMetric_inner_ne_zero hx, radialBilinearField_apply]
      have hnorm_x : NormedSpace.normalize x = ‖x‖⁻¹ • x := rfl
      simp only [hnorm_x, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq]
      field_simp [(norm_pos_iff.mpr hx).ne']
      ring
    by_contra hne
    let d := gradFun bryantMetric bryantPotential x -
      (tangentSpaceModelContinuousLinearEquiv x).symm
        (deriv bryantMetricF ‖x‖ • NormedSpace.normalize x)
    have hpos := bryantMetric.pos x d (sub_ne_zero.mpr hne)
    have hzero : bryantMetric.inner x d d = 0 := by
      have h1 : bryantMetric.inner x d (gradFun bryantMetric bryantPotential x) =
          bryantMetric.inner x d ((tangentSpaceModelContinuousLinearEquiv x).symm
            (deriv bryantMetricF ‖x‖ • NormedSpace.normalize x)) := by
        rw [bryantMetric.symm, hinner d, bryantMetric.symm]
      dsimp only [d]
      rw [map_sub, h1, sub_self]
    linarith
  have hnorm_sq_ne : ∀ {x : BryantSpace}, x ≠ 0 →
      normGradSqFun bryantMetric bryantPotential x = deriv bryantMetricF ‖x‖ ^ 2 := by
    intro x hx
    rw [normGradSqFun_def, hgrad_ne hx]
    change bryantMetric.inner x (deriv bryantMetricF ‖x‖ • NormedSpace.normalize x)
      (deriv bryantMetricF ‖x‖ • NormedSpace.normalize x) = _
    rw [bryantMetric_inner_ne_zero hx, radialBilinearField_apply]
    have hnorm_x : NormedSpace.normalize x = ‖x‖⁻¹ • x := rfl
    rw [hnorm_x, smul_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq]
    field_simp [(norm_pos_iff.mpr hx).ne']
    ring
  refine ⟨fun x => ?_, fun v => ?_, fun x hcrit => ?_⟩
  · by_cases hx : x = 0
    · subst hx; exact le_rfl
    · have h0 := hC x
      rw [hC_eq, hnorm_sq_ne hx] at h0
      have hp : 0 < deriv bryantMetricF ‖x‖ ^ 2 := sq_pos_of_pos (hf'_pos ‖x‖ (norm_pos_iff.mpr hx))
      linarith
  · have hd := isSteadyGradientRicciSoliton_differential_scalar bryantMetric_isSteadySoliton 0 v
    rw [differential1FormFun_apply_eq_mvfderiv, hgrad_zero] at hd
    simpa using hd
  · by_contra hx
    have h0 := hcrit (gradFun bryantMetric bryantPotential x)
    have hd := isSteadyGradientRicciSoliton_differential_scalar bryantMetric_isSteadySoliton x
      (gradFun bryantMetric bryantPotential x)
    rw [differential1FormFun_apply_eq_mvfderiv, h0] at hd
    have hric : ricciTensor bryantMetric x (gradFun bryantMetric bryantPotential x)
        (gradFun bryantMetric bryantPotential x) = 0 := by linarith
    rw [bryantMetric_isSteadySoliton.2, hgrad_ne hx] at hric
    obtain ⟨b, hb⟩ := exists_radial_orthonormalBasis hx
    let hw_ne := (bryantMetricWF_spec.2.2.2.1 ‖x‖ (norm_pos_iff.mpr hx)).ne'
    let B := radialMetricBasis bryantMetricW hx hw_ne b
    have hB0 : B 0 = (tangentSpaceModelContinuousLinearEquiv x).symm
        (NormedSpace.normalize x) := by
      have h := radialMetricBasis_apply bryantMetricW hx hw_ne b 0
      simpa [hb] using h
    have hhess := bryantMetric_hessFun_basis hx b hb 0 0
    have hval : hessFun bryantMetric bryantPotential x
        ((tangentSpaceModelContinuousLinearEquiv x).symm
          (deriv bryantMetricF ‖x‖ • NormedSpace.normalize x))
        ((tangentSpaceModelContinuousLinearEquiv x).symm
          (deriv bryantMetricF ‖x‖ • NormedSpace.normalize x)) =
        deriv bryantMetricF ‖x‖ ^ 2 * deriv (deriv bryantMetricF) ‖x‖ := by
      have hsmul : (tangentSpaceModelContinuousLinearEquiv x).symm
          (deriv bryantMetricF ‖x‖ • NormedSpace.normalize x) =
          deriv bryantMetricF ‖x‖ • B 0 := by
        rw [hB0, map_smul]
      have hhess' :
          ((hessFun bryantMetric (bryantPotential : BryantSpace → ℝ) x) (B 0)) (B 0) =
            deriv (deriv bryantMetricF) ‖x‖ := by
        simpa using hhess
      rw [hsmul, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hhess']
      ring
    rw [hval] at hric
    have hr := norm_pos_iff.mpr hx
    have hpos : 0 < deriv bryantMetricF ‖x‖ ^ 2 * deriv (deriv bryantMetricF) ‖x‖ :=
      mul_pos (sq_pos_of_pos (hf'_pos ‖x‖ hr)) (hf''_pos ‖x‖ hr)
    linarith

/-- Every 3D Bryant steady soliton has its unique scalar curvature tip at the origin
(`BryantSolitonTipStatement`). -/
theorem bryantSoliton_tip : BryantSolitonTipStatement := by
  intro h f hB
  obtain ⟨c, hc, Φ, hΦ0, hΦ⟩ := isBryantSoliton_isometric_to_bryantMetric hB
  have hpull : Diffeomorph.pullbackMetric h Φ = scaleMetric c hc bryantMetric := by
    apply SmoothRiemannianMetric.ext_inner
    intro y u z
    rw [Diffeomorph.pullbackMetric_inner, scaleMetric_inner, hΦ y u z]
  have hscal_eq : ∀ y : BryantSpace,
      metricScalarAt (I := 𝓘(ℝ, BryantSpace)) h (Φ y) =
        c⁻¹ * metricScalarAt (I := 𝓘(ℝ, BryantSpace)) bryantMetric y := by
    intro y
    have h1 := metricScalarAt_pullback_scaleMetricCross (I := 𝓘(ℝ, BryantSpace))
      (J := 𝓘(ℝ, BryantSpace)) h Φ 1 zero_lt_one y
    have hpb : Diffeomorph.pullbackMetricCross (scaleMetric 1 zero_lt_one h) Φ =
        Diffeomorph.pullbackMetric h Φ := by
      apply SmoothRiemannianMetric.ext_inner
      intro z u w
      rw [Diffeomorph.pullbackMetricCross_inner, scaleMetric_inner, one_mul,
        Diffeomorph.pullbackMetric_inner]
    rw [hpb, hpull, metricScalarAt_scaleMetric, div_one] at h1
    exact h1.symm
  have hscal_x : ∀ x : BryantSpace,
      metricScalarAt (I := 𝓘(ℝ, BryantSpace)) h x =
        c⁻¹ * metricScalarAt (I := 𝓘(ℝ, BryantSpace)) bryantMetric (Φ.symm x) := by
    intro x
    simpa [Φ.apply_symm_apply] using hscal_eq (Φ.symm x)
  have hΦ_symm0 : Φ.symm 0 = 0 := by
    apply Φ.injective
    simp [hΦ0]
  have htip := bryantMetric_isTipAtOrigin
  have hscal_cd : ContMDiff 𝓘(ℝ, BryantSpace) 𝓘(ℝ, ℝ) ∞
      (fun y : BryantSpace => metricScalarAt (I := 𝓘(ℝ, BryantSpace)) bryantMetric y) :=
    metricScalar_smooth (I := 𝓘(ℝ, BryantSpace)) bryantMetric
  have hcrit_iff : ∀ x : BryantSpace,
      IsScalarCriticalPoint h x ↔ IsScalarCriticalPoint bryantMetric (Φ.symm x) := by
    intro x
    have hfun : (fun z : BryantSpace => metricScalarAt (I := 𝓘(ℝ, BryantSpace)) h z) =
        (fun y : BryantSpace => c⁻¹ * metricScalarAt (I := 𝓘(ℝ, BryantSpace)) bryantMetric y) ∘
          (Φ.symm : BryantSpace → BryantSpace) := by
      funext z
      exact hscal_x z
    have hmd_scal : MDifferentiableAt 𝓘(ℝ, BryantSpace) 𝓘(ℝ, ℝ)
        (fun y : BryantSpace => metricScalarAt (I := 𝓘(ℝ, BryantSpace)) bryantMetric y)
          (Φ.symm x) :=
      (hscal_cd (Φ.symm x)).mdifferentiableAt (by simp)
    have hmd_symm : MDifferentiableAt 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace)
        (Φ.symm : BryantSpace → BryantSpace) x :=
      Φ.symm.contMDiff.mdifferentiableAt (by simp)
    have hfderiv_eq : ∀ u : BryantSpace,
        fderiv ℝ (fun z : BryantSpace => metricScalarAt (I := 𝓘(ℝ, BryantSpace)) h z) x u =
          c⁻¹ * fderiv ℝ (fun y : BryantSpace =>
            metricScalarAt (I := 𝓘(ℝ, BryantSpace)) bryantMetric y) (Φ.symm x)
            (fderiv ℝ (Φ.symm : BryantSpace → BryantSpace) x u) := by
      intro u
      have hfd1 : HasFDerivAt (fun y => c⁻¹ * metricScalarAt bryantMetric y)
          (c⁻¹ • fderiv ℝ (fun y => metricScalarAt bryantMetric y) (Φ.symm x)) (Φ.symm x) :=
        hmd_scal.differentiableAt.hasFDerivAt.const_mul c⁻¹
      have hc1 := hfd1.comp x hmd_symm.differentiableAt.hasFDerivAt
      rw [hfun, hc1.fderiv]
      simp
    have hcrit_h : IsScalarCriticalPoint h x ↔
        ∀ u : BryantSpace, fderiv ℝ (fun z => metricScalarAt h z) x u = 0 := by
      constructor
      · intro hx u
        have h0 := hx ((tangentSpaceModelContinuousLinearEquiv x).symm u)
        rw [mvfderiv_model_apply_eq_fderiv] at h0
        simpa using h0
      · intro hu v
        rw [mvfderiv_model_apply_eq_fderiv]
        exact hu (tangentSpaceModelContinuousLinearEquiv x v)
    have hcrit_b : IsScalarCriticalPoint bryantMetric (Φ.symm x) ↔
        ∀ u : BryantSpace, fderiv ℝ (fun y => metricScalarAt bryantMetric y) (Φ.symm x) u = 0 := by
      constructor
      · intro hb u
        have h0 := hb ((tangentSpaceModelContinuousLinearEquiv (Φ.symm x)).symm u)
        rw [mvfderiv_model_apply_eq_fderiv] at h0
        simpa using h0
      · intro hu v
        rw [mvfderiv_model_apply_eq_fderiv]
        exact hu (tangentSpaceModelContinuousLinearEquiv (Φ.symm x) v)
    rw [hcrit_h, hcrit_b]
    have hmd_Φ : MDifferentiableAt 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace)
        (Φ : BryantSpace → BryantSpace) (Φ.symm x) :=
      Φ.contMDiff.mdifferentiableAt (by simp)
    have hcomp_id :
        fderiv ℝ (Φ.symm : BryantSpace → BryantSpace) x ∘L
          fderiv ℝ (Φ : BryantSpace → BryantSpace) (Φ.symm x) =
          ContinuousLinearMap.id ℝ BryantSpace := by
      have hid : (Φ.symm : BryantSpace → BryantSpace) ∘ (Φ : BryantSpace → BryantSpace) = id :=
        funext fun q => Φ.symm_apply_apply q
      have hmd_symm' : MDifferentiableAt 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace)
          (Φ.symm : BryantSpace → BryantSpace) (Φ (Φ.symm x)) := by
        simpa [Φ.apply_symm_apply] using hmd_symm
      have hfc := (hmd_symm'.differentiableAt.hasFDerivAt).comp (Φ.symm x)
        hmd_Φ.differentiableAt.hasFDerivAt
      rw [Φ.apply_symm_apply, hid] at hfc
      exact (hfc.unique (hasFDerivAt_id (Φ.symm x)))
    constructor
    · intro hx w
      have hw : fderiv ℝ (Φ.symm : BryantSpace → BryantSpace) x
          (fderiv ℝ (Φ : BryantSpace → BryantSpace) (Φ.symm x) w) = w :=
        congrArg (fun L => L w) hcomp_id
      have h0 := hx (fderiv ℝ (Φ : BryantSpace → BryantSpace) (Φ.symm x) w)
      rw [hfderiv_eq, hw] at h0
      exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hc.ne')
    · intro hsymm u
      rw [hfderiv_eq u, hsymm _, mul_zero]
  refine ⟨fun x => ?_, ?_, fun x hcrit => ?_⟩
  · rw [hscal_x x, hscal_x 0, hΦ_symm0]
    exact mul_le_mul_of_nonneg_left (htip.1 (Φ.symm x)) (inv_pos.mpr hc).le
  · rw [hcrit_iff 0, hΦ_symm0]
    exact htip.2.1
  · have hsymm0 := htip.2.2 (Φ.symm x) ((hcrit_iff x).mp hcrit)
    calc x = Φ (Φ.symm x) := (Φ.apply_symm_apply x).symm
      _ = Φ 0 := by rw [hsymm0]
      _ = 0 := hΦ0

end BryantUniqueness

end DifferentialGeometry.RicciFlow.Soliton
