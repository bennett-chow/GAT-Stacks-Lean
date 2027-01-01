module

public import GenericTypeI.Statements.Appendices
public import DGExt.Geometry.Curvature.WarpedProduct.CylinderScalar
public import DGExt.Analysis.Gaussian.Hermite
public import GenericTypeI.AppE.SplittingNormalization
public import DifferentialGeometry.Geometry.Operator.Product
public import DifferentialGeometry.Geometry.Operator.Cylinder
public import DifferentialGeometry.Geometry.Metric.Cylinder.CylinderModelEvolution
public import DifferentialGeometry.Geometry.Measure.RoundCylinderVolume
public import DifferentialGeometry.Geometry.Measure.ProductFubini
public import DifferentialGeometry.Geometry.Coordinates.Calculus.FixedBaseDerivative
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.CoordinateFormula
public import DifferentialGeometry.Geometry.Curvature.Bochner.Surface
public import DifferentialGeometry.Geometry.Curvature.Product
public import DifferentialGeometry.Geometry.Metric.Euclidean.Curvature

/-!
# Appendix E: spectral collar and mixed kernel
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace GenericTypeI

open MeasureTheory Filter
open DifferentialGeometry
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open scoped Topology Manifold ContDiff

local instance appESpecLocalInst1 : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨by simp⟩

local instance sphereMeasurable : MeasurableSpace SpatialNeckSphere :=
  DifferentialGeometry.Integral.Measure.Invariance.instMeasurableSpace_differentialGeometry_1

local instance sphereBorel : BorelSpace SpatialNeckSphere := ⟨rfl⟩

/-- `0 < 2`, named so that the proof term in the scaled sphere metric is stable. -/
theorem two_pos_real : (0 : ℝ) < 2 := by norm_num

/-- The round product metric `appCylMetric` is DG's `roundCylinderMetric`, the product of
`S²(√2)` with the real line. -/
theorem appCylMetric_eq_roundCylinderMetric :
    appCylMetric =
      DifferentialGeometry.Geometry.Metric.roundCylinderMetric
        (E := EuclideanSpace ℝ (Fin 3)) (n := 2) := by
  unfold appCylMetric
  rw [DifferentialGeometry.Geometry.Metric.Cylinder.scalarOneShrinkingCylinderMetric_zero]
  exact KappaSolutions.doubleSphereCylinderMetric_eq_roundCylinderMetric

/-- The volume of an axial slab of the round cylinder: the sphere factor `S²(√2)` has
area `8π`, so `cylVolume (univ × Icc a b) = 8π (b - a)`. This pins down the normalization
of the volume measure used in `cylWeightedDensity`. -/
theorem appCyl_volume_slab (a b : ℝ) :
    cylVolume (Set.univ ×ˢ Set.Icc a b) =
      ENNReal.ofReal (8 * Real.pi) * ENNReal.ofReal (b - a) := by
  rw [cylVolume, appCylMetric_eq_roundCylinderMetric]
  exact DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_roundCylinder_interval a b

/-- `appCylMetric` is a cylinder metric `cylinderMetric g` with sphere part `S²(√2)`. -/
theorem appCylMetric_eq_cylinderMetric :
    appCylMetric =
      DifferentialGeometry.Geometry.Metric.cylinderMetric
        (DifferentialGeometry.scaleMetric 2 two_pos_real
          (DifferentialGeometry.Geometry.roundMetric
            (E := EuclideanSpace ℝ (Fin 3)) (n := 2))) := by
  rw [appCylMetric_eq_roundCylinderMetric]
  rfl

/-- For a smooth axial function `φ`, the squared gradient norm on the round cylinder is
`(φ')²`. -/
theorem appCyl_axial_grad_normSq (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (x : AppCyl) :
    appCylMetric.inner x
        (DifferentialGeometry.Geometry.Operator.gradFun appCylMetric
          (fun q : AppCyl => φ q.2) x)
      (DifferentialGeometry.Geometry.Operator.gradFun appCylMetric
        (fun q : AppCyl => φ q.2) x) = (deriv φ x.2) ^ 2 := by
  rw [appCylMetric_eq_cylinderMetric]
  exact DifferentialGeometry.Geometry.Operator.inner_gradFun_comp_height_cylinderMetric
    (DifferentialGeometry.scaleMetric 2 two_pos_real
      (DifferentialGeometry.Geometry.roundMetric
        (E := EuclideanSpace ℝ (Fin 3)) (n := 2))) hφ x

/-- Bochner integrals are unchanged by casting a measure along an equality of measurable
spaces. -/
private theorem integral_cast_measurableSpace {X : Type*} {m₁ m₂ : MeasurableSpace X}
    (hm : m₁ = m₂) (μ : @Measure X m₁) (f : X → ℝ) :
    ∫ x, f x ∂(cast (congrArg (fun m : MeasurableSpace X => @Measure X m) hm) μ) =
      ∫ x, f x ∂μ := by
  cases hm
  rfl

/-- The product formula for axial integrals on the round cylinder:
`∫ F(x₂) dV_{ḡ} = 8π ∫ F(x) dx`, because the sphere factor `S²(√2)` has area `8π`. -/
theorem appCyl_integral_axial (F : ℝ → ℝ) :
    ∫ q : AppCyl, F q.2 ∂cylVolume = 8 * Real.pi * ∫ x : ℝ, F x := by
  let h : SmoothRiemannianMetric (𝓡 2) SpatialNeckSphere :=
    DifferentialGeometry.scaleMetric 2 two_pos_real
      (DifferentialGeometry.Geometry.roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))
  have hinner : ∀ (y : SpatialNeckSphere) (s : ℝ)
      (v w : TangentSpace (𝓡 2) y) (a c : ℝ),
      (DifferentialGeometry.Geometry.Metric.roundCylinderMetric
        (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner (y, s) (v, a) (w, c)
        = h.inner y v w + a * c := by
    intro y s v w a c
    exact DifferentialGeometry.Geometry.Metric.cylinderMetric_inner h (y, s) (v, a) (w, c)
  have hreal : (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
      (I := 𝓡 2) (M := SpatialNeckSphere) h).real Set.univ = 8 * Real.pi := by
    have hsv : GenericTypeI.sphereVolume.real Set.univ = 8 * Real.pi := by
      rw [sphereVolume_real_univ]
      unfold sphereArea
      ring
    exact hsv
  have : IsFiniteMeasure (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
      (I := 𝓡 2) (M := SpatialNeckSphere) h) :=
    DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace h
  let μ : Measure (SpatialNeckSphere × ℝ) :=
    (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := 𝓡 2)
      (M := SpatialNeckSphere) h).prod (volume : Measure ℝ)
  rw [cylVolume, appCylMetric_eq_roundCylinderMetric,
    DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_product_real_of_inner_eq
      (I := 𝓡 2) h _ hinner]
  change ∫ q : SpatialNeckSphere × ℝ, F q.2
      ∂(cast (congrArg (fun m : MeasurableSpace (SpatialNeckSphere × ℝ) =>
        @Measure (SpatialNeckSphere × ℝ) m)
        (BorelSpace.measurable_eq (α := SpatialNeckSphere × ℝ))) μ) =
      8 * Real.pi * ∫ x : ℝ, F x
  rw [integral_cast_measurableSpace (BorelSpace.measurable_eq (α := SpatialNeckSphere × ℝ))
    μ (fun q => F q.2)]
  rw [MeasureTheory.integral_fun_snd]
  rw [hreal]
  rw [smul_eq_mul]

/-- The cross inner product of the gradients of two smooth axial functions is
`ψ' φ'`, proved by polarizing the squared-gradient formula. -/
theorem appCyl_grad_inner_axial (ψ φ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hφ : ContDiff ℝ ∞ φ) (x : AppCyl) :
    (DifferentialGeometry.Geometry.Metric.cylinderMetric
        (DifferentialGeometry.scaleMetric 2 two_pos_real
          (DifferentialGeometry.Geometry.roundMetric
            (E := EuclideanSpace ℝ (Fin 3)) (n := 2)))).inner x
      (DifferentialGeometry.Geometry.Operator.gradFun
        (DifferentialGeometry.Geometry.Metric.cylinderMetric
          (DifferentialGeometry.scaleMetric 2 two_pos_real
            (DifferentialGeometry.Geometry.roundMetric
              (E := EuclideanSpace ℝ (Fin 3)) (n := 2))))
        (fun q : AppCyl => ψ q.2) x)
      (DifferentialGeometry.Geometry.Operator.gradFun
        (DifferentialGeometry.Geometry.Metric.cylinderMetric
          (DifferentialGeometry.scaleMetric 2 two_pos_real
            (DifferentialGeometry.Geometry.roundMetric
              (E := EuclideanSpace ℝ (Fin 3)) (n := 2))))
        (fun q : AppCyl => φ q.2) x) = deriv ψ x.2 * deriv φ x.2 := by
  let g : SmoothRiemannianMetric SpatialNeckCylinderModel AppCyl :=
    DifferentialGeometry.Geometry.Metric.cylinderMetric
      (DifferentialGeometry.scaleMetric 2 two_pos_real
        (DifferentialGeometry.Geometry.roundMetric
          (E := EuclideanSpace ℝ (Fin 3)) (n := 2)))
  let A : TangentSpace SpatialNeckCylinderModel x :=
    DifferentialGeometry.Geometry.Operator.gradFun g (fun q : AppCyl => ψ q.2) x
  let B : TangentSpace SpatialNeckCylinderModel x :=
    DifferentialGeometry.Geometry.Operator.gradFun g (fun q : AppCyl => φ q.2) x
  have hdψ : MDifferentiableAt SpatialNeckCylinderModel 𝓘(ℝ, ℝ)
      (fun q : AppCyl => ψ q.2) x :=
    (hψ.contMDiff.comp contMDiff_snd).mdifferentiableAt (by simp)
  have hdφ : MDifferentiableAt SpatialNeckCylinderModel 𝓘(ℝ, ℝ)
      (fun q : AppCyl => φ q.2) x :=
    (hφ.contMDiff.comp contMDiff_snd).mdifferentiableAt (by simp)
  have hgrad : DifferentialGeometry.Geometry.Operator.gradFun g
      ((fun q : AppCyl => ψ q.2) + (fun q : AppCyl => φ q.2)) x = A + B :=
    DifferentialGeometry.Geometry.Operator.gradFun_add (g := g) hdψ hdφ
  have hfun : ((fun q : AppCyl => ψ q.2) + (fun q : AppCyl => φ q.2)) =
      (fun q : AppCyl => ψ q.2 + φ q.2) := by
    funext q
    rfl
  rw [hfun] at hgrad
  have hsum := appCyl_axial_grad_normSq (fun y : ℝ => ψ y + φ y) (hψ.add hφ) x
  rw [appCylMetric_eq_cylinderMetric] at hsum
  change g.inner x
      (DifferentialGeometry.Geometry.Operator.gradFun g (fun q : AppCyl => ψ q.2 + φ q.2) x)
      (DifferentialGeometry.Geometry.Operator.gradFun g (fun q : AppCyl => ψ q.2 + φ q.2) x)
    = _ at hsum
  rw [hgrad] at hsum
  have h1 : g.inner x (A + B) A = g.inner x A A + g.inner x B A := by
    rw [map_add, add_apply]
  have h2 : g.inner x (A + B) B = g.inner x A B + g.inner x B B := by
    rw [map_add, add_apply]
  rw [map_add] at hsum
  rw [h1, h2] at hsum
  have hA0 := appCyl_axial_grad_normSq ψ hψ x
  rw [appCylMetric_eq_cylinderMetric] at hA0
  have hA : g.inner x A A = deriv ψ x.2 ^ 2 := hA0
  have hB0 := appCyl_axial_grad_normSq φ hφ x
  rw [appCylMetric_eq_cylinderMetric] at hB0
  have hB : g.inner x B B = deriv φ x.2 ^ 2 := hB0
  have hsym : g.inner x A B = g.inner x B A := g.symm x A B
  have hd : deriv (fun y : ℝ => ψ y + φ y) x.2 = deriv ψ x.2 + deriv φ x.2 :=
    deriv_add (hψ.differentiable (by simp) x.2) (hφ.differentiable (by simp) x.2)
  rw [hd] at hsum
  change g.inner x A B = deriv ψ x.2 * deriv φ x.2
  rw [hsym]
  rw [hA, hB, hsym] at hsum
  have hsq : (deriv ψ x.2 + deriv φ x.2) ^ 2 =
      deriv ψ x.2 ^ 2 + 2 * deriv ψ x.2 * deriv φ x.2 + deriv φ x.2 ^ 2 := by
    ring
  rw [hsq] at hsum
  linarith

/-- For smooth axial functions `ψ, φ`, the drift Laplacian on the round cylinder is
`φ'' - ψ' φ'`. -/
theorem appCyl_driftLaplacian_axial (ψ φ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hφ : ContDiff ℝ ∞ φ) (x : AppCyl) :
    cylDriftLaplacian (fun q : AppCyl => ψ q.2) (fun q : AppCyl => φ q.2) x =
      deriv (deriv φ) x.2 - deriv ψ x.2 * deriv φ x.2 := by
  unfold cylDriftLaplacian
  rw [appCylMetric_eq_cylinderMetric]
  rw [DifferentialGeometry.Geometry.Curvature.metricCov]
  rw [DifferentialGeometry.Geometry.Operator.laplacian_comp_height_cylinderMetric _ hφ x]
  have hcross := appCyl_grad_inner_axial ψ φ hψ hφ x
  change (DifferentialGeometry.Geometry.Metric.cylinderMetric
        (DifferentialGeometry.scaleMetric 2 two_pos_real
          (DifferentialGeometry.Geometry.roundMetric
            (E := EuclideanSpace ℝ (Fin 3)) (n := 2)))).inner x
      (DifferentialGeometry.Geometry.Operator.gradFun
        (DifferentialGeometry.Geometry.Metric.cylinderMetric
          (DifferentialGeometry.scaleMetric 2 two_pos_real
            (DifferentialGeometry.Geometry.roundMetric
              (E := EuclideanSpace ℝ (Fin 3)) (n := 2))))
        (fun q : AppCyl => ψ q.2) x)
      (DifferentialGeometry.Geometry.Operator.gradFun
        (DifferentialGeometry.Geometry.Metric.cylinderMetric
          (DifferentialGeometry.scaleMetric 2 two_pos_real
            (DifferentialGeometry.Geometry.roundMetric
              (E := EuclideanSpace ℝ (Fin 3)) (n := 2))))
        (fun q : AppCyl => φ q.2) x) = deriv ψ x.2 * deriv φ x.2 at hcross
  rw [hcross]

/-- The mixed density is invariant under the reflection `(x,p) ↦ (-x,-p)`, for every `θ`
(the formula is even in the axial coordinate). -/
theorem mixedDensity_reflection (δ L θ : ℝ) (x : AppCyl) :
    mixedDensity δ L θ (cylReflection x) = mixedDensity δ L θ x := by
  simp only [mixedDensity, cylReflection]
  have h1 : -x.2 - L = -(x.2 + L) := by ring
  have h2 : -x.2 + L = -(x.2 - L) := by ring
  rw [h1, h2, neg_sq, neg_sq]
  ring_nf

/-- The mixed density is positive for positive `θ` and `δ`, where the two-point weights
`p/2` and `1-p` are nonnegative. -/
theorem mixedDensity_pos (δ L : ℝ) (hδ : 0 < δ) {θ : ℝ} (hθ : 0 < θ) (x : AppCyl) :
    0 < mixedDensity δ L θ x := by
  have hq : 0 < 1 / 4 + δ := by linarith
  have hp_le : Real.exp (-(1 / 4 + δ) * L ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [sq_nonneg L]
  have hp_pos : 0 < Real.exp (-(1 / 4 + δ) * L ^ 2) := Real.exp_pos _
  have hcoef : 0 < (4 * Real.pi * θ) ^ (-(1 : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hA : 0 < (4 * Real.pi * θ) ^ (-(1 : ℝ) / 2) *
      Real.exp (-(x.2 ^ 2) / (4 * θ)) := by positivity
  have hB : 0 < (4 * Real.pi * θ) ^ (-(1 : ℝ) / 2) *
      Real.exp (-((x.2 - L) ^ 2) / (4 * θ)) := by positivity
  have hC : 0 < (4 * Real.pi * θ) ^ (-(1 : ℝ) / 2) *
      Real.exp (-((x.2 + L) ^ 2) / (4 * θ)) := by positivity
  have hsum : 0 < (1 - Real.exp (-(1 / 4 + δ) * L ^ 2)) *
        ((4 * Real.pi * θ) ^ (-(1 : ℝ) / 2) *
          Real.exp (-(x.2 ^ 2) / (4 * θ))) +
      (Real.exp (-(1 / 4 + δ) * L ^ 2) / 2) *
        ((4 * Real.pi * θ) ^ (-(1 : ℝ) / 2) *
          Real.exp (-((x.2 - L) ^ 2) / (4 * θ))) +
      (Real.exp (-(1 / 4 + δ) * L ^ 2) / 2) *
        ((4 * Real.pi * θ) ^ (-(1 : ℝ) / 2) *
          Real.exp (-((x.2 + L) ^ 2) / (4 * θ))) := by
    have h1 : 0 ≤ (1 - Real.exp (-(1 / 4 + δ) * L ^ 2)) *
        ((4 * Real.pi * θ) ^ (-(1 : ℝ) / 2) *
          Real.exp (-(x.2 ^ 2) / (4 * θ))) :=
      mul_nonneg (by linarith) hA.le
    have h2 : 0 < (Real.exp (-(1 / 4 + δ) * L ^ 2) / 2) *
        ((4 * Real.pi * θ) ^ (-(1 : ℝ) / 2) *
          Real.exp (-((x.2 - L) ^ 2) / (4 * θ))) :=
      mul_pos (by positivity) hB
    have h3 : 0 < (Real.exp (-(1 / 4 + δ) * L ^ 2) / 2) *
        ((4 * Real.pi * θ) ^ (-(1 : ℝ) / 2) *
          Real.exp (-((x.2 + L) ^ 2) / (4 * θ))) :=
      mul_pos (by positivity) hC
    linarith
  have hden : 0 < 8 * Real.pi * θ := by positivity
  unfold mixedDensity
  exact div_pos hsum hden

/-- The variance-2 Gaussian density `(4π)^{-1/2} e^{-x²/4}` integrates to one. -/
theorem integral_gaussianDensity_one :
    ∫ x : ℝ, (4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(x ^ 2) / 4) = 1 := by
  rw [integral_const_mul]
  have hquarter := integral_exp_neg_quarter_sq
  simp only [neg_div] at hquarter ⊢
  rw [hquarter]
  have h4 : (0 : ℝ) < 4 * Real.pi := by positivity
  have hsqrt : (4 * Real.pi) ^ ((1 : ℝ) / 2) = 2 * Real.sqrt Real.pi := by
    rw [← Real.sqrt_eq_rpow]
    rw [show (4 : ℝ) * Real.pi = 2 ^ 2 * Real.pi by norm_num]
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 ^ 2)]
    rw [show Real.sqrt ((2 : ℝ) ^ 2) = 2 by
      rw [Real.sqrt_sq_eq_abs]
      norm_num]
  rw [Real.rpow_neg h4.le, hsqrt]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp

/-- The same Gaussian density shifted by `L` still integrates to one. -/
theorem integral_gaussianDensity_shift (L : ℝ) :
    ∫ x : ℝ, (4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-((x - L) ^ 2) / 4) = 1 := by
  have hmap : Measure.map (fun x : ℝ => x - L) (volume : Measure ℝ) = volume := by
    simpa only [sub_eq_add_neg] using
      (MeasureTheory.map_add_right_eq_self (μ := (volume : Measure ℝ)) (-L))
  have h : (∫ x : ℝ, (4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(x ^ 2) / 4)) =
      ∫ x : ℝ, (4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-((x - L) ^ 2) / 4) := by
    calc
      (∫ x : ℝ, (4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(x ^ 2) / 4)) =
          ∫ x : ℝ, (4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(x ^ 2) / 4)
            ∂(Measure.map (fun x : ℝ => x - L) (volume : Measure ℝ)) := by rw [hmap]
      _ = ∫ y : ℝ, (4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-((y - L) ^ 2) / 4) := by
        rw [integral_map]
        · fun_prop
        · fun_prop
  rw [← h]
  exact integral_gaussianDensity_one

/-- The model probability normalization on the round cylinder: with the paper's
`f(x) = log 2 + x²/4` (paper 29206--29209), `cylWeightedDensity` has total mass one.  This is the
formal check of the `(4π)^{-3/2}` constant against the `8π` sphere area. -/
theorem cylWeightedDensity_model_mass :
    ∫ x : AppCyl,
      cylWeightedDensity (fun q : AppCyl => Real.log 2 + q.2 ^ 2 / 4) x ∂cylVolume = 1 := by
  have h := appCyl_integral_axial
    (fun y : ℝ => (4 * Real.pi) ^ (-(3 : ℝ) / 2) *
      Real.exp (-(Real.log 2 + y ^ 2 / 4)))
  rw [show (∫ x : AppCyl,
      cylWeightedDensity (fun q : AppCyl => Real.log 2 + q.2 ^ 2 / 4) x ∂cylVolume) =
      ∫ x : AppCyl, (4 * Real.pi) ^ (-(3 : ℝ) / 2) *
        Real.exp (-(Real.log 2 + x.2 ^ 2 / 4)) ∂cylVolume from rfl] at *
  rw [h]
  have hconst : ∀ y : ℝ,
      (4 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(Real.log 2 + y ^ 2 / 4)) =
        (1 / (8 * Real.pi)) * ((4 * Real.pi) ^ (-(1 : ℝ) / 2) *
          Real.exp (-(y ^ 2) / 4)) := by
    intro y
    have h4 : (0 : ℝ) < 4 * Real.pi := by positivity
    have hsplit : (4 * Real.pi) ^ (-(3 : ℝ) / 2) =
        (4 * Real.pi) ^ (-(1 : ℝ)) * (4 * Real.pi) ^ (-(1 : ℝ) / 2) := by
      rw [show (-(3 : ℝ) / 2) = -(1 : ℝ) + (-(1 : ℝ) / 2) by norm_num,
        Real.rpow_add h4]
    have hexp : Real.exp (-(Real.log 2 + y ^ 2 / 4)) =
        (1 / 2) * Real.exp (-(y ^ 2) / 4) := by
      rw [show -(Real.log 2 + y ^ 2 / 4) = -Real.log 2 + (-(y ^ 2) / 4) by ring,
        Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      ring
    rw [hsplit, hexp, Real.rpow_neg_one]
    field_simp
    ring
  simp_rw [hconst]
  rw [integral_const_mul, integral_gaussianDensity_one]
  field_simp

/-! ### The one-dimensional spectral-collar model

The manuscript's construction (paper 29176--29183) is
`u_L(x) = x + a(η(x-L) - η(-x-L))`, `a = e^{-δL²}`, `η ∈ C_c^∞((0,1))`, and
`f_L'(x) = (u_L''(x) + u_L(x)/2)/u_L'(x)`.  The following lemmas record the purely
one-dimensional algebra of that construction: oddness, the equality `u_L = x` on the inner side
`|x| ≤ L`, and the defining ODE.  They are stated for an arbitrary `η` with the required
support.  The concrete bump with `η'' ≢ 0` is `collarEta` (defined below) and the concrete axial
family is `collarU`; the analytic bounds (`u' ≥ 1/2`, unit mass, `L²`, energy, pointwise
Hessian) are still missing.
-/

/-- The model axial function `u_L(x) = x + a(η(x-L) - η(-x-L))` is odd. -/
theorem model_collar_u_odd (η : ℝ → ℝ) (a L : ℝ) :
    Function.Odd (fun x : ℝ => x + a * (η (x - L) - η (-x - L))) := by
  intro x
  change (-x) + a * (η (-x - L) - η (-(-x) - L)) =
    -(x + a * (η (x - L) - η (-x - L)))
  ring_nf

/-- If `η` is supported in `(0,1)`, the model axial function equals `x` on `|x| ≤ L`. -/
theorem model_collar_u_eq_self (η : ℝ → ℝ)
    (hη : ∀ y : ℝ, η y ≠ 0 → 0 < y ∧ y < 1) (a L x : ℝ) (hx : |x| ≤ L) :
    x + a * (η (x - L) - η (-x - L)) = x := by
  have hL : 0 ≤ L := (abs_nonneg x).trans hx
  have h1 : η (x - L) = 0 := by
    by_contra h
    obtain ⟨hpos, -⟩ := hη (x - L) h
    have hxL : L < x := by linarith
    have hgt : L < |x| := by
      rw [abs_of_nonneg (by linarith)]
      exact hxL
    linarith
  have h2 : η (-x - L) = 0 := by
    by_contra h
    obtain ⟨hpos, -⟩ := hη (-x - L) h
    have hxL : x < -L := by linarith
    have hgt : L < |x| := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    linarith
  rw [h1, h2]
  ring_nf

/-- If `η` is supported in `(0,1)` and `L ≥ 0`, the model axial function equals `x` on the
outer side `L + 1 ≤ |x|` as well.  (For negative `L` the outer region can overlap the collar, so
the hypothesis `0 ≤ L` is needed; the proposition only uses large positive `L`.) -/
theorem model_collar_u_eq_self_outer (η : ℝ → ℝ)
    (hη : ∀ y : ℝ, η y ≠ 0 → 0 < y ∧ y < 1) (a L x : ℝ) (hL : 0 ≤ L)
    (hx : L + 1 ≤ |x|) :
    x + a * (η (x - L) - η (-x - L)) = x := by
  have h1 : η (x - L) = 0 := by
    by_contra h
    obtain ⟨hpos, hlt⟩ := hη (x - L) h
    have hxL : L < x := by linarith
    have hxL1 : x < L + 1 := by linarith
    rcases lt_or_ge 0 x with hx0 | hx0
    · have hge : L + 1 ≤ x := by
        rwa [abs_of_nonneg (le_of_lt hx0)] at hx
      linarith
    · have hle : x ≤ -L - 1 := by
        have h := hx
        rw [abs_of_nonpos hx0] at h
        linarith
      linarith
  have h2 : η (-x - L) = 0 := by
    by_contra h
    obtain ⟨hpos, hlt⟩ := hη (-x - L) h
    have hxL : x < -L := by linarith
    have hxL1 : -L - 1 < x := by linarith
    rcases lt_or_ge 0 x with hx0 | hx0
    · have hge : L + 1 ≤ x := by
        rwa [abs_of_nonneg (le_of_lt hx0)] at hx
      linarith
    · have hle : x ≤ -L - 1 := by
        have h := hx
        rw [abs_of_nonpos hx0] at h
        linarith
      linarith
  rw [h1, h2]
  ring_nf

/-- The defining ODE of the spectral collar: with `f' = (u'' + u/2)/u'`, one has
`u'' - f' u' = -u/2`, i.e. `Δ_f u = -u/2` on the line. -/
theorem model_collar_ode (u : ℝ → ℝ) (hu : ∀ x : ℝ, deriv u x ≠ 0) (x : ℝ) :
    deriv (deriv u) x -
        ((deriv (deriv u) x + u x / 2) / deriv u x) * deriv u x = -u x / 2 := by
  field_simp [hu x]
  ring_nf

/-- The metric `(0,2)`-tensor scales linearly under a constant rescaling of the metric. -/
lemma metricTensor0S_scaleMetric (c : ℝ) (hc : 0 < c)
    (g : SmoothRiemannianMetric SpatialNeckCylinderModel AppCyl) (x : AppCyl) :
    DifferentialGeometry.Geometry.Operator.metricTensor0S
        (DifferentialGeometry.scaleMetric c hc g) x =
      c • DifferentialGeometry.Geometry.Operator.metricTensor0S g x := by
  ext v
  have hv : v = DifferentialGeometry.Geometry.Curvature.vec2 (v 0) (v 1) := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
  simp only [DifferentialGeometry.Geometry.Operator.metricTensor0S_apply,
    smul_apply, smul_eq_mul,
    DifferentialGeometry.scaleMetric_inner]

/-- The Hessian `(0,2)`-tensor is invariant under a constant rescaling of the metric. -/
lemma hessianTensorAt_scaleMetric (c : ℝ) (hc : 0 < c)
    (g : SmoothRiemannianMetric SpatialNeckCylinderModel AppCyl) (f : AppCyl → ℝ)
    (x : AppCyl) :
    hessianTensorAt (DifferentialGeometry.scaleMetric c hc g) f x =
      hessianTensorAt g f x := by
  unfold hessianTensorAt
  unfold DifferentialGeometry.Geometry.Connection.abstractHessian
  rw [DifferentialGeometry.Geometry.Connection.lcConn_scaleMetric c hc g]

/-- The encoded `mixedDefectNormSq` is `θ²` times the paper's pointwise defect norm, whose
`(0,2)`-tensor is `g(-θ)/(2θ) - Ric(g(-θ)) - ∇²f` and whose norm is taken with respect to
`g(-θ)`. -/
theorem mixedDefectNormSq_eq_theta_sq (θ : ℝ) (hθ : 0 < θ) (f : AppCyl → ℝ) (x : AppCyl) :
    mixedDefectNormSq θ hθ f x =
      θ ^ 2 * DifferentialGeometry.Tensor0SBundle.normSq0S
        (I := SpatialNeckCylinderModel) (shrinkingCylMetric θ hθ) x 2
        ((1 / (2 * θ)) • DifferentialGeometry.Geometry.Operator.metricTensor0S
            (shrinkingCylMetric θ hθ) x -
          DifferentialGeometry.Geometry.Curvature.metricRicciAt
            (shrinkingCylMetric θ hθ) x -
          hessianTensorAt (shrinkingCylMetric θ hθ) f x) := by
  unfold mixedDefectNormSq defectNormSqOf
  rw [DifferentialGeometry.Tensor0SBundle.normSq0S_scale (θ⁻¹) (inv_pos.mpr hθ)
    (shrinkingCylMetric θ hθ) (x := x) (s := 2)]
  rw [metricTensor0S_scaleMetric (θ⁻¹) (inv_pos.mpr hθ) (shrinkingCylMetric θ hθ) x]
  rw [DifferentialGeometry.Geometry.Curvature.metricRicciAt_scaleMetric (θ⁻¹) (inv_pos.mpr hθ)
    (shrinkingCylMetric θ hθ) x]
  rw [hessianTensorAt_scaleMetric (θ⁻¹) (inv_pos.mpr hθ) (shrinkingCylMetric θ hθ) f x]
  have hcoef : ((1 / 2 : ℝ) • ((θ⁻¹) • DifferentialGeometry.Geometry.Operator.metricTensor0S
      (shrinkingCylMetric θ hθ) x)) =
      (1 / (2 * θ)) • DifferentialGeometry.Geometry.Operator.metricTensor0S
        (shrinkingCylMetric θ hθ) x := by
    rw [smul_smul]
    congr 1
    field_simp
  rw [hcoef]
  have hc : ((θ⁻¹)⁻¹) ^ 2 = θ ^ 2 := by
    rw [inv_inv]
  rw [hc]

/-- The paper's pointwise defect norm, with the norm taken with respect to `g(-θ)`
(paper 29237--29244).  This is the faithful normalization; `mixedDefectNormSq` differs from it
by the factor `θ²` proved in `mixedDefectNormSq_eq_theta_sq_paper`. -/
noncomputable def mixedDefectNormSqPaper (θ : ℝ) (hθ : 0 < θ) (f : AppCyl → ℝ)
    (x : AppCyl) : ℝ :=
  DifferentialGeometry.Tensor0SBundle.normSq0S
    (I := SpatialNeckCylinderModel) (shrinkingCylMetric θ hθ) x 2
    ((1 / (2 * θ)) • DifferentialGeometry.Geometry.Operator.metricTensor0S
        (shrinkingCylMetric θ hθ) x -
      DifferentialGeometry.Geometry.Curvature.metricRicciAt
        (shrinkingCylMetric θ hθ) x -
      hessianTensorAt (shrinkingCylMetric θ hθ) f x)

/-- The paper's entropy dissipation `D_L`, with the `g(-θ)` norm and the `2θ` weight
(paper 29237--29244). -/
noncomputable def mixedDissipationPaper (δ L : ℝ) : ℝ :=
  ∫ θ in (1 / 2 : ℝ)..2, 2 * θ *
    ∫ x, (if hθ : 0 < θ then
        mixedDefectNormSqPaper θ hθ (fun y => - Real.log (mixedDensity δ L θ y)) x else 0)
      ∂(mixedMeasure δ L θ)

/-- The encoded mixed defect norm is exactly `θ²` times the paper's pointwise defect norm. -/
theorem mixedDefectNormSq_eq_theta_sq_paper (θ : ℝ) (hθ : 0 < θ) (f : AppCyl → ℝ)
    (x : AppCyl) :
    mixedDefectNormSq θ hθ f x = θ ^ 2 * mixedDefectNormSqPaper θ hθ f x := by
  unfold mixedDefectNormSqPaper
  exact mixedDefectNormSq_eq_theta_sq θ hθ f x

/-- Evaluation of the project's Hessian tensor on a pair of vectors. -/
lemma hessianTensorAt_apply (g : SmoothRiemannianMetric SpatialNeckCylinderModel AppCyl)
    (f : AppCyl → ℝ) (x : AppCyl) (v w : TangentSpace SpatialNeckCylinderModel x) :
    hessianTensorAt g f x (DifferentialGeometry.Geometry.Curvature.vec2 v w) =
      DifferentialGeometry.Geometry.Connection.abstractHessian g f x v w := by
  unfold hessianTensorAt
  rfl

/-- For a smooth function, the project's `hessianTensorAt` (built from `abstractHessian`)
agrees with DG's `hessTensorAt` (built from `hessFun`). -/
lemma hessianTensorAt_eq_hessTensorAt
    (g : SmoothRiemannianMetric SpatialNeckCylinderModel AppCyl) (f : AppCyl → ℝ)
    (hf : ContMDiff SpatialNeckCylinderModel 𝓘(ℝ, ℝ) ∞ f) (x : AppCyl) :
    hessianTensorAt g f x =
      DifferentialGeometry.Geometry.Connection.hessTensorAt g f x := by
  ext v
  have hv : v = DifferentialGeometry.Geometry.Curvature.vec2 (v 0) (v 1) := by
    funext i
    fin_cases i <;> rfl
  rw [hv, hessianTensorAt_apply,
    DifferentialGeometry.Geometry.Connection.hessTensorAt_apply]
  exact (DifferentialGeometry.Geometry.Connection.abstractHessian_eq_inner_cov_gradFun_extend
      g hf x (v 0) (v 1)).symm.trans
    (DifferentialGeometry.Geometry.Connection.hessFun_eq_cov_grad g hf x (v 0) (v 1)).symm

/-- A concrete smooth bump `χ` equal to one near the origin and supported in the ball of
radius `2`. -/
noncomputable def collarBump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

/-- The model profile `φ(s) = s² χ(s)`. -/
noncomputable def collarProfile (s : ℝ) : ℝ := s ^ 2 * collarBump s

/-- The concrete collar profile `η(t) = φ(8(t - 1/2))`, supported in `(0,1)`. -/
noncomputable def collarEta (t : ℝ) : ℝ := collarProfile (8 * (t - 1 / 2))

theorem collarProfile_contDiff : ContDiff ℝ ∞ collarProfile := by
  unfold collarProfile
  exact (contDiff_id.pow 2).mul collarBump.contDiff

theorem collarEta_contDiff : ContDiff ℝ ∞ collarEta := by
  unfold collarEta
  have hg : ContDiff ℝ ∞ (fun t : ℝ => 8 * (t - 1 / 2)) := by fun_prop
  exact collarProfile_contDiff.comp hg

theorem collarEta_support (t : ℝ) (ht : collarEta t ≠ 0) : 0 < t ∧ t < 1 := by
  have hφ : collarProfile (8 * (t - 1 / 2)) ≠ 0 := ht
  have hχ : collarBump (8 * (t - 1 / 2)) ≠ 0 := by
    intro h
    apply hφ
    unfold collarProfile
    rw [h, mul_zero]
  have hmem : 8 * (t - 1 / 2) ∈ Function.support collarBump := hχ
  rw [collarBump.support_eq] at hmem
  have hdist : |8 * (t - 1 / 2)| < 2 := by
    simpa [collarBump, Real.dist_eq] using hmem
  constructor
  · rcases lt_or_ge 0 (8 * (t - 1 / 2)) with h | h
    · rw [abs_of_nonneg (le_of_lt h)] at hdist
      linarith
    · rw [abs_of_nonpos h] at hdist
      linarith
  · rcases lt_or_ge 0 (8 * (t - 1 / 2)) with h | h
    · rw [abs_of_nonneg (le_of_lt h)] at hdist
      linarith
    · rw [abs_of_nonpos h] at hdist
      linarith


theorem collarEta_ne_zero : collarEta (9 / 16) ≠ 0 := by
  have hval : collarEta (9 / 16) = (1 / 4) * collarBump (1 / 2) := by
    unfold collarEta collarProfile
    norm_num
  rw [hval]
  have hpos : 0 < collarBump (1 / 2) := by
    apply collarBump.pos_of_mem_ball
    rw [Metric.mem_ball, Real.dist_eq]
    norm_num [collarBump]
  positivity

theorem collarEta_second_deriv_ne_zero : ∃ t : ℝ, deriv (deriv collarEta) t ≠ 0 := by
  by_contra h
  have h' : ∀ t : ℝ, deriv (deriv collarEta) t = 0 := by
    intro t
    by_contra ht
    exact h ⟨t, ht⟩
  have hηC : ContDiff ℝ ∞ collarEta := collarEta_contDiff
  have hdC : ContDiff ℝ ∞ (deriv collarEta) := (contDiff_infty_iff_deriv.mp hηC).2
  have hd : Differentiable ℝ (deriv collarEta) := hdC.differentiable (by simp)
  let c : ℝ := deriv collarEta 0
  have hc : ∀ t : ℝ, deriv collarEta t = c := fun t =>
    is_const_of_deriv_eq_zero hd h' t 0
  have hψd : Differentiable ℝ (fun t : ℝ => collarEta t - c * t) := by
    exact (hηC.differentiable (by simp)).sub (differentiable_id.const_mul c)
  have hψ : ∀ t : ℝ, deriv (fun t : ℝ => collarEta t - c * t) t = 0 := by
    intro t
    have h1 : HasDerivAt collarEta c t := by
      rw [← hc t]
      exact (hηC.differentiable (by simp) t).hasDerivAt
    have h2 : HasDerivAt (fun y : ℝ => c * y) c t := by
      simpa using (hasStrictDerivAt_id t).hasDerivAt.const_mul c
    have h3 : HasDerivAt (fun y : ℝ => collarEta y - c * y) (c - c) t := h1.sub h2
    rw [h3.deriv]
    ring
  let d : ℝ := collarEta 0 - c * 0
  have hd_eq : ∀ t : ℝ, collarEta t - c * t = d := fun t =>
    is_const_of_deriv_eq_zero hψd hψ t 0
  have haff : ∀ t : ℝ, collarEta t = c * t + d := by
    intro t
    have := hd_eq t
    linarith
  have h2 : collarEta 2 = 0 := by
    by_contra hne
    have hs := collarEta_support 2 hne
    norm_num at hs
  have h3 : collarEta 3 = 0 := by
    by_contra hne
    have hs := collarEta_support 3 hne
    norm_num at hs
  have hc0 : c = 0 := by linarith [haff 2, haff 3, h2, h3]
  have hd0 : d = 0 := by linarith [haff 2, h2, hc0]
  apply collarEta_ne_zero
  rw [haff (9 / 16), hc0, hd0]
  norm_num

lemma laplacian_normGradSq_axial (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (x : AppCyl) :
    DifferentialGeometry.Geometry.Operator.ΔG appCylMetric
      ⟨DifferentialGeometry.Geometry.Operator.normGradSqFun appCylMetric
          (fun q : AppCyl => φ q.2),
        DifferentialGeometry.Geometry.Operator.normGradSqFun_contMDiff appCylMetric
          (hφ.contMDiff.comp contMDiff_snd)⟩ x =
      2 * (deriv (deriv φ) x.2) ^ 2 +
        2 * deriv φ x.2 * deriv (deriv (deriv φ)) x.2 := by
  have hsq : ContDiff ℝ ∞ (fun y : ℝ => (deriv φ y) ^ 2) := by
    have hd : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
    exact hd.pow 2
  have hsqM : ContMDiff SpatialNeckCylinderModel 𝓘(ℝ, ℝ) ∞
      (fun q : AppCyl => (deriv φ q.2) ^ 2) := hsq.contMDiff.comp contMDiff_snd
  have hfun : (fun q : AppCyl =>
      appCylMetric.inner q
        (DifferentialGeometry.Geometry.Operator.gradFun appCylMetric
          (fun q : AppCyl => φ q.2) q)
        (DifferentialGeometry.Geometry.Operator.gradFun appCylMetric
          (fun q : AppCyl => φ q.2) q)) =
      (fun q : AppCyl => (deriv φ q.2) ^ 2) := by
    funext q
    exact appCyl_axial_grad_normSq φ hφ q
  have hbundle : (⟨DifferentialGeometry.Geometry.Operator.normGradSqFun appCylMetric
        (fun q : AppCyl => φ q.2),
        DifferentialGeometry.Geometry.Operator.normGradSqFun_contMDiff appCylMetric
          (hφ.contMDiff.comp contMDiff_snd)⟩ :
      C^∞⟮SpatialNeckCylinderModel, AppCyl; ℝ⟯) =
      ⟨fun q : AppCyl => (deriv φ q.2) ^ 2, hsqM⟩ := by
    ext q
    exact congrFun hfun q
  rw [hbundle]
  rw [← DifferentialGeometry.Geometry.Operator.laplacian_levi_eq
    (g := appCylMetric) (f := fun q : AppCyl => (deriv φ q.2) ^ 2) hsqM x]
  rw [appCylMetric_eq_cylinderMetric]
  rw [DifferentialGeometry.Geometry.Operator.laplacian_comp_height_cylinderMetric _ hsq x]
  have h1 : deriv (fun z : ℝ => (deriv φ z) ^ 2) =
      fun z => 2 * deriv φ z * deriv (deriv φ) z := by
    funext z
    have hd : Differentiable ℝ (deriv φ) :=
      (contDiff_infty_iff_deriv.mp hφ).2.differentiable (by simp)
    have h : HasDerivAt (fun z : ℝ => (deriv φ z) ^ 2)
        (2 * deriv φ z * deriv (deriv φ) z) z := by
      have hp := (hd z).hasDerivAt.mul (hd z).hasDerivAt
      convert hp using 1
      · funext w
        simp only [Pi.mul_apply]
        ring
      · ring
    exact h.deriv
  rw [h1]
  have h2 : deriv (fun z : ℝ => 2 * deriv φ z * deriv (deriv φ) z) =
      fun z => 2 * (deriv (deriv φ) z) ^ 2 +
        2 * deriv φ z * deriv (deriv (deriv φ)) z := by
    funext z
    have hd1 : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
    have hd2 : Differentiable ℝ (deriv (deriv φ)) :=
      (contDiff_infty_iff_deriv.mp hd1).2.differentiable (by simp)
    have h2d : Differentiable ℝ (deriv φ) := hd1.differentiable (by simp)
    have hp : HasDerivAt (fun w : ℝ => 2 * deriv φ w * deriv (deriv φ) w)
        ((2 * deriv (deriv φ) z) * deriv (deriv φ) z +
          2 * deriv φ z * deriv (deriv (deriv φ)) z) z := by
      have hfirst : HasDerivAt (fun w : ℝ => 2 * deriv φ w) (2 * deriv (deriv φ) z) z := by
        simpa using ((h2d z).hasDerivAt.const_mul 2)
      exact hfirst.mul (hd2 z).hasDerivAt
    have hd := hp.deriv
    convert hd using 1
    ring
  rw [h2]

theorem cylHessianNormSq_axial_model (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (x : AppCyl) :
    cylHessianNormSq (fun q : AppCyl => φ q.2) x =
      (deriv (deriv φ) x.2) ^ 2 := by
  let h : SmoothRiemannianMetric (𝓡 2) SpatialNeckSphere :=
    DifferentialGeometry.scaleMetric 2 two_pos_real
      (DifferentialGeometry.Geometry.roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))
  let g : SmoothRiemannianMetric SpatialNeckCylinderModel AppCyl :=
    DifferentialGeometry.Geometry.Metric.cylinderMetric h
  let f : AppCyl → ℝ := fun q => φ q.2
  have hf : ContMDiff SpatialNeckCylinderModel 𝓘(ℝ, ℝ) ∞ f :=
    hφ.contMDiff.comp contMDiff_snd
  have hg : appCylMetric = g := appCylMetric_eq_cylinderMetric
  unfold cylHessianNormSq
  rw [hg]
  rw [hessianTensorAt_eq_hessTensorAt g f hf x]
  have hsurf : Tensor0SBundle.normSq0S g x 2
      (DifferentialGeometry.Geometry.Connection.hessTensorAt g f x) =
      DifferentialGeometry.Geometry.Operator.chartHessFrobeniusSq g f x :=
    DifferentialGeometry.Geometry.Curvature.surfaceEntropy_hessian_norm_eq_chart
      g (⟨f, hf⟩ : C^∞⟮SpatialNeckCylinderModel, AppCyl; Real⟯) x
  rw [hsurf]
  -- Bochner identity
  have hB := DifferentialGeometry.Geometry.Curvature.bochner_pointwise_concrete_metric
    g hf x
  have hLap : DifferentialGeometry.Geometry.Operator.ΔG g
      ⟨DifferentialGeometry.Geometry.Operator.normGradSqFun g f,
        DifferentialGeometry.Geometry.Operator.normGradSqFun_contMDiff g hf⟩ x =
      2 * (deriv (deriv φ) x.2) ^ 2 +
        2 * deriv φ x.2 * deriv (deriv (deriv φ)) x.2 := by
    have h0 := laplacian_normGradSq_axial φ hφ x
    rw [show g = appCylMetric from hg.symm]
    exact h0
  have hGrad : DifferentialGeometry.Geometry.Operator.gradFun g f x =
      deriv φ x.2 • DifferentialGeometry.Geometry.Metric.cylinderAxis x :=
    DifferentialGeometry.Geometry.Operator.gradFun_comp_height_cylinderMetric h hφ x
  have hRic : DifferentialGeometry.Geometry.Curvature.ricciTensor g x
      (DifferentialGeometry.Geometry.Operator.gradFun g f x)
      (DifferentialGeometry.Geometry.Operator.gradFun g f x) = 0 := by
    rw [hGrad]
    simp only [map_smul, smul_apply, smul_eq_mul]
    have hz : DifferentialGeometry.Geometry.Curvature.ricciTensor g x
        (DifferentialGeometry.Geometry.Metric.cylinderAxis x)
        (DifferentialGeometry.Geometry.Metric.cylinderAxis x) = 0 := by
      rw [show g = DifferentialGeometry.Geometry.Metric.cylinderMetric h from rfl]
      rw [DifferentialGeometry.Geometry.Metric.cylinderMetric,
        show DifferentialGeometry.Geometry.Metric.lineMetric =
          DifferentialGeometry.euclideanMetric (E := ℝ) from rfl]
      exact DifferentialGeometry.Geometry.Curvature.ricciTensor_productReal_vertical_eq_zero
        h x 1 (DifferentialGeometry.Geometry.Metric.cylinderAxis x)
    rw [hz]
    ring
  have hDeltaFun : (DifferentialGeometry.Geometry.Operator.ΔG g
      ⟨f, hf⟩ : AppCyl → ℝ) = fun q => deriv (deriv φ) q.2 := by
    funext q
    rw [← DifferentialGeometry.Geometry.Operator.laplacian_levi_eq
      (g := g) (f := f) hf q]
    exact DifferentialGeometry.Geometry.Operator.laplacian_comp_height_cylinderMetric h hφ q
  have hInner : g.inner x (DifferentialGeometry.Geometry.Operator.gradFun g f x)
      (DifferentialGeometry.Geometry.Operator.gradFun g
        (DifferentialGeometry.Geometry.Operator.ΔG g ⟨f, hf⟩) x) =
      deriv φ x.2 * deriv (deriv (deriv φ)) x.2 := by
    rw [hDeltaFun]
    have h0 := appCyl_grad_inner_axial φ (deriv (deriv φ)) hφ
      (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hφ).2).2 x
    simpa only [g, h, f] using h0
  rw [hLap, hRic, hInner] at hB
  nlinarith [hB]


lemma deriv_deriv_quadratic_sub (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (x : ℝ) :
    deriv (deriv (fun y : ℝ => y ^ 2 / 4 - ψ y)) x =
      1 / 2 - deriv (deriv ψ) x := by
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hψ'd : Differentiable ℝ (deriv ψ) :=
    (contDiff_infty_iff_deriv.mp hψ).2.differentiable (by simp)
  have hquad : deriv (fun y : ℝ => y ^ 2 / 4) = fun y => y / 2 := by
    funext y
    simpa using deriv_affine_quadratic 0 y
  have hlin : deriv (fun y : ℝ => y / 2) = fun _ => 1 / 2 := by
    funext y
    rw [deriv_div_const, deriv_id'']
  have h1 : deriv (fun y : ℝ => y ^ 2 / 4 - ψ y) =
      fun y => y / 2 - deriv ψ y := by
    funext y
    have hq : HasDerivAt (fun z : ℝ => z ^ 2 / 4) (y / 2) y := by
      have hd : DifferentiableAt ℝ (fun z : ℝ => z ^ 2 / 4) y :=
        (differentiableAt_id.pow 2).div_const 4
      have hh := hd.hasDerivAt
      rwa [hquad] at hh
    exact (hq.sub ((hψd y).hasDerivAt)).deriv
  rw [h1]
  have h2 : HasDerivAt (fun y : ℝ => y / 2 - deriv ψ y)
      (1 / 2 - deriv (deriv ψ) x) x := by
    have hl : HasDerivAt (fun y : ℝ => y / 2) (1 / 2) x := by
      have hd : DifferentiableAt ℝ (fun z : ℝ => z / 2) x := differentiableAt_id.div_const 2
      have hh := hd.hasDerivAt
      rwa [hlin] at hh
    exact hl.sub ((hψ'd x).hasDerivAt)
  exact h2.deriv

/-- Evaluation of `hessianTensorAt` on a pair of vectors as `hessFun`. -/
lemma hessianTensorAt_apply_eq_hessFun
    (g : SmoothRiemannianMetric SpatialNeckCylinderModel AppCyl) (f : AppCyl → ℝ)
    (hf : ContMDiff SpatialNeckCylinderModel 𝓘(ℝ, ℝ) ∞ f) (x : AppCyl)
    (v w : TangentSpace SpatialNeckCylinderModel x) :
    hessianTensorAt g f x (DifferentialGeometry.Geometry.Curvature.vec2 v w) =
      DifferentialGeometry.Geometry.Operator.hessFun g f x v w := by
  rw [hessianTensorAt_apply]
  exact (DifferentialGeometry.Geometry.Connection.abstractHessian_eq_inner_cov_gradFun_extend
      g hf x v w).symm.trans
    (DifferentialGeometry.Geometry.Connection.hessFun_eq_cov_grad g hf x v w).symm


lemma defectTensor_apply
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (x : AppCyl)
    (v w : TangentSpace SpatialNeckCylinderModel x) :
    (((1 / 2 : ℝ) • DifferentialGeometry.Geometry.Operator.metricTensor0S
          (DifferentialGeometry.Geometry.Metric.cylinderMetric
            (DifferentialGeometry.scaleMetric 2 two_pos_real
              (DifferentialGeometry.Geometry.roundMetric
                (E := EuclideanSpace ℝ (Fin 3)) (n := 2)))) x -
        DifferentialGeometry.Geometry.Curvature.metricRicciAt
          (DifferentialGeometry.Geometry.Metric.cylinderMetric
            (DifferentialGeometry.scaleMetric 2 two_pos_real
              (DifferentialGeometry.Geometry.roundMetric
                (E := EuclideanSpace ℝ (Fin 3)) (n := 2)))) x -
        hessianTensorAt (DifferentialGeometry.Geometry.Metric.cylinderMetric
            (DifferentialGeometry.scaleMetric 2 two_pos_real
              (DifferentialGeometry.Geometry.roundMetric
                (E := EuclideanSpace ℝ (Fin 3)) (n := 2))))
          (fun q : AppCyl => ψ q.2) x)
      (DifferentialGeometry.Geometry.Curvature.vec2 v w)) =
    hessianTensorAt (DifferentialGeometry.Geometry.Metric.cylinderMetric
        (DifferentialGeometry.scaleMetric 2 two_pos_real
          (DifferentialGeometry.Geometry.roundMetric
            (E := EuclideanSpace ℝ (Fin 3)) (n := 2))))
      (fun q : AppCyl => (fun y : ℝ => y ^ 2 / 4 - ψ y) q.2) x
      (DifferentialGeometry.Geometry.Curvature.vec2 v w) := by
  let h : SmoothRiemannianMetric (𝓡 2) SpatialNeckSphere :=
    DifferentialGeometry.scaleMetric 2 two_pos_real
      (DifferentialGeometry.Geometry.roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))
  have hf : ContMDiff SpatialNeckCylinderModel 𝓘(ℝ, ℝ) ∞ (fun q : AppCyl => ψ q.2) :=
    hψ.contMDiff.comp contMDiff_snd
  have hφ : ContDiff ℝ ∞ (fun y : ℝ => y ^ 2 / 4 - ψ y) :=
    ((contDiff_id.pow 2).div_const 4).sub hψ
  have hφM : ContMDiff SpatialNeckCylinderModel 𝓘(ℝ, ℝ) ∞
      (fun q : AppCyl => (fun y : ℝ => y ^ 2 / 4 - ψ y) q.2) :=
    hφ.contMDiff.comp contMDiff_snd
  change (((1 / 2 : ℝ) • DifferentialGeometry.Geometry.Operator.metricTensor0S
        (DifferentialGeometry.Geometry.Metric.cylinderMetric h) x -
      DifferentialGeometry.Geometry.Curvature.metricRicciAt
        (DifferentialGeometry.Geometry.Metric.cylinderMetric h) x -
      hessianTensorAt (DifferentialGeometry.Geometry.Metric.cylinderMetric h)
        (fun q : AppCyl => ψ q.2) x)
      (DifferentialGeometry.Geometry.Curvature.vec2 v w)) =
    hessianTensorAt (DifferentialGeometry.Geometry.Metric.cylinderMetric h)
      (fun q : AppCyl => (fun y : ℝ => y ^ 2 / 4 - ψ y) q.2) x
      (DifferentialGeometry.Geometry.Curvature.vec2 v w)
  rw [sub_apply, sub_apply, smul_apply, smul_eq_mul,
    DifferentialGeometry.Geometry.Operator.metricTensor0S_apply,
    DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor,
    hessianTensorAt_apply_eq_hessFun _ _ hf x v w,
    hessianTensorAt_apply_eq_hessFun _ _ hφM x v w]
  simp only [DifferentialGeometry.Geometry.Curvature.vec2, ite_true, ite_false, one_ne_zero]
  rw [DifferentialGeometry.Geometry.Operator.hessFun_comp_height_cylinderMetric h hψ x v w]
  rw [DifferentialGeometry.Geometry.Operator.hessFun_comp_height_cylinderMetric h hφ x v w]
  rw [DifferentialGeometry.Geometry.Metric.cylinderMetric,
    DifferentialGeometry.Geometry.Curvature.ricciTensor_productMetric]
  rw [show DifferentialGeometry.Geometry.Metric.lineMetric =
    DifferentialGeometry.euclideanMetric (E := ℝ) from rfl]
  have hline : DifferentialGeometry.Geometry.Curvature.ricciTensor
      (DifferentialGeometry.euclideanMetric (E := ℝ)) x.2 v.2 w.2 = 0 :=
    DifferentialGeometry.Geometry.euclideanMetric_ricciTensor x.2 v.2 w.2
  rw [hline, add_zero]
  rw [DifferentialGeometry.Geometry.Curvature.ricciTensor_scaledRoundSphere 2 two_pos_real
    (x := x.1) (v := v.1) (w := w.1)]
  rw [deriv_deriv_quadratic_sub ψ hψ x.2]
  rw [SmoothRiemannianMetric.prod_inner]
  have heuc : (DifferentialGeometry.euclideanMetric (E := ℝ)).inner x.2 v.2 w.2 =
      v.2 * w.2 := by
    change (inner ℝ v.2 w.2 : ℝ) = v.2 * w.2
    exact Real.inner_apply v.2 w.2
  rw [heuc]
  have hscale : ((DifferentialGeometry.scaleMetric 2 two_pos_real
      (DifferentialGeometry.Geometry.roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))).inner
        x.1) v.1 w.1 = h.inner x.1 v.1 w.1 := rfl
  rw [hscale]
  ring

lemma defectTensor_eq_hessian (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (x : AppCyl) :
    ((1 / 2 : ℝ) • DifferentialGeometry.Geometry.Operator.metricTensor0S
        (DifferentialGeometry.Geometry.Metric.cylinderMetric
          (DifferentialGeometry.scaleMetric 2 two_pos_real
            (DifferentialGeometry.Geometry.roundMetric
              (E := EuclideanSpace ℝ (Fin 3)) (n := 2)))) x -
      DifferentialGeometry.Geometry.Curvature.metricRicciAt
        (DifferentialGeometry.Geometry.Metric.cylinderMetric
          (DifferentialGeometry.scaleMetric 2 two_pos_real
            (DifferentialGeometry.Geometry.roundMetric
              (E := EuclideanSpace ℝ (Fin 3)) (n := 2)))) x -
      hessianTensorAt (DifferentialGeometry.Geometry.Metric.cylinderMetric
          (DifferentialGeometry.scaleMetric 2 two_pos_real
            (DifferentialGeometry.Geometry.roundMetric
              (E := EuclideanSpace ℝ (Fin 3)) (n := 2))))
        (fun q : AppCyl => ψ q.2) x) =
    hessianTensorAt (DifferentialGeometry.Geometry.Metric.cylinderMetric
        (DifferentialGeometry.scaleMetric 2 two_pos_real
          (DifferentialGeometry.Geometry.roundMetric
            (E := EuclideanSpace ℝ (Fin 3)) (n := 2))))
      (fun q : AppCyl => (fun y : ℝ => y ^ 2 / 4 - ψ y) q.2) x := by
  ext v
  have hv : v = DifferentialGeometry.Geometry.Curvature.vec2 (v 0) (v 1) := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
  exact defectTensor_apply ψ hψ x (v 0) (v 1)

lemma cylDefectNormSq_eq_hessianNormSq (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (x : AppCyl) :
    cylDefectNormSq (fun q : AppCyl => ψ q.2) x =
      cylHessianNormSq (fun q : AppCyl => (fun y : ℝ => y ^ 2 / 4 - ψ y) q.2) x := by
  unfold cylDefectNormSq defectNormSqOf cylHessianNormSq
  rw [appCylMetric_eq_cylinderMetric]
  rw [defectTensor_eq_hessian ψ hψ x]

theorem cylDefectNormSq_axial_model (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (x : AppCyl) :
    cylDefectNormSq (fun q : AppCyl => ψ q.2) x =
      (1 / 2 - deriv (deriv ψ) x.2) ^ 2 := by
  have hφ : ContDiff ℝ ∞ (fun y : ℝ => y ^ 2 / 4 - ψ y) :=
    ((contDiff_id.pow 2).div_const 4).sub hψ
  rw [cylDefectNormSq_eq_hessianNormSq ψ hψ x,
    cylHessianNormSq_axial_model _ hφ x,
    deriv_deriv_quadratic_sub ψ hψ x.2]


/-! ### The concrete collar family -/

/-- The concrete axial collar function
`u_L(x) = x + e^{-δL²}(η(x-L) - η(-x-L))`, with `η = collarEta`. -/
noncomputable def collarU (δ L : ℝ) (x : ℝ) : ℝ :=
  x + Real.exp (-(δ * L ^ 2)) * (collarEta (x - L) - collarEta (-x - L))

theorem collarU_contDiff (δ L : ℝ) : ContDiff ℝ ∞ (collarU δ L) := by
  unfold collarU
  have h1 : ContDiff ℝ ∞ (fun x : ℝ => collarEta (x - L)) :=
    collarEta_contDiff.comp (contDiff_id.sub contDiff_const)
  have h2 : ContDiff ℝ ∞ (fun x : ℝ => collarEta (-x - L)) :=
    collarEta_contDiff.comp (contDiff_id.neg.sub contDiff_const)
  exact contDiff_id.add (contDiff_const.mul (h1.sub h2))

theorem collarU_odd (δ L : ℝ) : Function.Odd (collarU δ L) := by
  intro x
  simpa only [collarU] using
    model_collar_u_odd collarEta (Real.exp (-(δ * L ^ 2))) L x

theorem collarU_eq_self (δ L x : ℝ) (hx : |x| ≤ L) : collarU δ L x = x := by
  simpa only [collarU] using
    model_collar_u_eq_self collarEta collarEta_support (Real.exp (-(δ * L ^ 2))) L x hx

theorem collarU_eq_self_outer (δ L x : ℝ) (hL : 0 ≤ L) (hx : L + 1 ≤ |x|) :
    collarU δ L x = x := by
  simpa only [collarU] using
    model_collar_u_eq_self_outer collarEta collarEta_support
      (Real.exp (-(δ * L ^ 2))) L x hL hx

/-! ### Axiom audit -/


end GenericTypeI
