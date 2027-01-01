import IndexTheory.Geometry.ConformalSignatureDensity4
import IndexTheory.Analysis.SignaturePontryagin4
import IndexTheory.Integration.TopFormIntegral
import DifferentialGeometry.Geometry.Connection.LeviCivita.Christoffel.Euclidean
import DifferentialGeometry.Geometry.Curvature.Coordinates.RiemannTensorBridge
import IndexTheory.Geometry.OrthogonalExteriorOrientation
import DifferentialGeometry.Geometry.Metric.Product
import DifferentialGeometry.Geometry.Metric.Euclidean
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Conformal round product collar of the flat quotient end

A smooth conformal exponent `u_R` on `ℝ⁴`, equal to `0` on `r ≤ R` and to `-log r` on `r ≥ 2R`,
gives a metric invariant under all linear isometries. On `r ≥ 2R` it is exactly the product
`dt² + g_round` on `(S³/Γ) × ℝ` in the log coordinates `t = log r`, which carry the standard
orientation to the time-first (outward-normal-first) orientation. The signature integral is
invariant under conformal change, and the signature density of every conformally flat metric
`e^{2u} δ` vanishes. Transport of the conformal factor to an ALE manifold is not done here.
-/
/-! # Conformal invariance of the signature integral; conformally flat metrics -/
noncomputable section
open Set Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace IndexTheory
open CurvatureCoordinates4 MetricCurvature4 IndexTheory.Analysis

local notation "E4" => EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

/-- **Conformal invariance of the Pontryagin form** as a smooth top form. -/
theorem pontryaginForm_conformalMetric (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (u : C^∞⟮𝓘(ℝ, Euclidean4), M; ℝ⟯) (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) :
    pontryaginForm (conformalMetric g u) o = pontryaginForm g o := by
  apply ContMDiffSection.ext
  intro x
  rw [pontryaginForm_apply, pontryaginForm_apply, pontryaginFormAt_conformalMetric g u o x]

private theorem topFormDensity_pontryaginForm (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M) :
    topFormDensity g o (pontryaginForm g o) x = 3 * metricSignatureDensity4 g o x :=
  topFormDensity_eq_of_eq_smul g o _ x _ (by
    rw [pontryaginForm_apply, pontryaginFormAt_eq_smul_metricVolumeFormAt g o x])

section Integral

variable [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **Integral conformal invariance.** For `ĝ = e^{2u} g` and every measurable set `A`,
`∫_A L₁(ĝ) dV_ĝ = ∫_A L₁(g) dV_g`. -/
theorem setIntegral_metricSignatureDensity4_conformalMetric
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (u : C^∞⟮𝓘(ℝ, Euclidean4), M; ℝ⟯) (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4)
    {A : Set M} (hA : MeasurableSet A) :
    ∫ x in A, metricSignatureDensity4 (conformalMetric g u) o x
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, Euclidean4)) (M := M) (conformalMetric g u) =
      ∫ x in A, metricSignatureDensity4 g o x
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, Euclidean4)) (M := M) g := by
  have key : ∀ q : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M,
      ∫ x in A, metricSignatureDensity4 q o x
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, Euclidean4)) (M := M) q =
        integralTopFormOn q o (pontryaginForm q o) A / 3 := by
    intro q
    unfold integralTopFormOn
    simp_rw [topFormDensity_pontryaginForm q o]
    rw [integral_const_mul]
    ring
  rw [key, key, pontryaginForm_conformalMetric g u o,
    integralTopFormOn_changeMetric g o (conformalMetric g u) _ hA]

/-- The top-form version: the oriented integrals of `p₁(ĝ)` and `p₁(g)` coincide. -/
theorem integralTopForm_pontryaginForm_conformalMetric
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (u : C^∞⟮𝓘(ℝ, Euclidean4), M; ℝ⟯) (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) :
    integralTopForm (conformalMetric g u) o (pontryaginForm (conformalMetric g u) o) =
      integralTopForm g o (pontryaginForm g o) := by
  rw [pontryaginForm_conformalMetric g u o, integralTopForm_changeMetric g o (conformalMetric g u)]

end Integral

/-- The signature density vanishes wherever the curvature tensor vanishes. -/
theorem metricSignatureDensity4_eq_zero_of_metricRm04At_eq_zero
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M) (h : metricRm04At g x = 0) :
    metricSignatureDensity4 g o x = 0 := by
  obtain ⟨e, hON, hpos⟩ := exists_pos_metricOrthonormalBasis g o x (by decide)
  have hc : coefficients g x e =
      ofTensor fun i j k l => 0 * (tensor (coefficients g x e) i j k l + knTensor 0 i j k l) := by
    change ofTensor (frameTensor g x e) = _
    congr 1
    funext i j k l
    simp only [frameTensor, h, zero_mul]
    rfl
  have := metricSignatureDensity4_eq_sq_mul_of_coefficients g g o x e e hON hpos hON hpos 0
    (by simp [Matrix.IsSymm]) 0 hc
  simpa using this

/-- **Conformally flat metrics have vanishing signature density**: if `g` is flat at `x`, then
so is the signature density of every conformal metric `e^{2u} g` at `x`. -/
theorem metricSignatureDensity4_conformalMetric_eq_zero_of_flat
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (u : C^∞⟮𝓘(ℝ, Euclidean4), M; ℝ⟯) (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M)
    (h : metricRm04At g x = 0) :
    metricSignatureDensity4 (conformalMetric g u) o x = 0 := by
  rw [(metricSignatureDensity4_conformalMetric g u o x).1,
    metricSignatureDensity4_eq_zero_of_metricRm04At_eq_zero g o x h, mul_zero]

/-- The Euclidean metric of `ℝ⁴` is flat. -/
theorem metricRm04At_euclideanMetric_four (x : E4) :
    metricRm04At (I := 𝓡 4) (euclideanMetric (E := E4)) x = 0 := by
  have hR (i j k l : Fin (Module.finrank ℝ E4)) :
      chartRiemannTensor (euclideanMetric (E := E4)) x i j k l = 0 := by
    funext y
    rw [chartRiemannTensor_def]
    simp_rw [chartChristoffel_euclideanMetric]
    simp [partialDeriv]
  ext v
  have hv : v = vec4 (I := 𝓡 4) (v 0) (v 1) (v 2) (v 3) := by
    ext i
    fin_cases i <;> rfl
  rw [hv]
  change metricRm04StandardAt (euclideanMetric (E := E4)) x (v 0) (v 1) (v 2) (v 3) = 0
  rw [metricRm04StandardAt_eq_chartRiemannCLM, chartRiemannCLM_apply]
  simp only [hR, Pi.zero_apply, mul_zero, zero_smul, Finset.sum_const_zero, map_zero]

/-- **Every metric on `ℝ⁴` conformal to the Euclidean one has zero signature density.** -/
theorem metricSignatureDensity4_conformal_euclidean_eq_zero
    (u : C^∞⟮𝓡 4, E4; ℝ⟯) (o : ManifoldOrientation (𝓡 4) E4 4) (x : E4) :
    metricSignatureDensity4 (conformalMetric (euclideanMetric (E := E4)) u) o x = 0 :=
  metricSignatureDensity4_conformalMetric_eq_zero_of_flat _ u o x
    (metricRm04At_euclideanMetric_four x)


/-! ### The radial conformal cutoff `e^{2u_R} = r⁻²` for `r ≥ 2R`, `= 1` for `r ≤ R` -/

/-- `u_R(x) = -ψ((‖x‖ - R)/R) log ‖x‖`, with `ψ` the smooth transition (`0` on `(-∞,0]`,
`1` on `[1,∞)`). -/
def collarConformalExponent (R : ℝ) (x : E4) : ℝ :=
  -(Real.smoothTransition ((‖x‖ - R) / R) * Real.log ‖x‖)

theorem collarConformalExponent_of_le (R : ℝ) (hR : 0 < R) {x : E4} (hx : ‖x‖ ≤ R) :
    collarConformalExponent R x = 0 := by
  rw [collarConformalExponent, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hR.le), zero_mul, neg_zero]

theorem collarConformalExponent_of_two_mul_le (R : ℝ) (hR : 0 < R) {x : E4}
    (hx : 2 * R ≤ ‖x‖) : collarConformalExponent R x = -Real.log ‖x‖ := by
  rw [collarConformalExponent, Real.smoothTransition.one_of_one_le
    (by rw [le_div_iff₀ hR]; linarith), one_mul]

theorem contDiff_collarConformalExponent (R : ℝ) (hR : 0 < R) :
    ContDiff ℝ ∞ (collarConformalExponent R) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : ‖x‖ < R
  · have hev : (fun _ : E4 => (0 : ℝ)) =ᶠ[𝓝 x] collarConformalExponent R := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
      exact (collarConformalExponent_of_le R hR (le_of_lt hy)).symm
    exact contDiffAt_const.congr_of_eventuallyEq hev.symm
  · have hx0 : x ≠ 0 := by
      intro h; rw [h, norm_zero] at hx; exact hx hR
    have hn : ContDiffAt ℝ ∞ (fun y : E4 => ‖y‖) x := contDiffAt_norm ℝ hx0
    have hlog : ContDiffAt ℝ ∞ (fun y : E4 => Real.log ‖y‖) x :=
      (Real.contDiffAt_log.mpr (norm_ne_zero_iff.mpr hx0)).comp x hn
    have hpsi : ContDiffAt ℝ ∞ (fun y : E4 => Real.smoothTransition ((‖y‖ - R) / R)) x :=
      Real.smoothTransition.contDiffAt.comp x ((hn.sub contDiffAt_const).div_const R)
    exact (hpsi.mul hlog).neg

/-- The cutoff exponent as a smooth function on `ℝ⁴`. -/
def collarConformalFactor (R : ℝ) (hR : 0 < R) : C^∞⟮𝓡 4, E4; ℝ⟯ :=
  ⟨collarConformalExponent R, (contDiff_collarConformalExponent R hR).contMDiff⟩

/-- The conformally rescaled Euclidean metric `e^{2u_R} δ` on `ℝ⁴`. -/
def collarConformalMetric (R : ℝ) (hR : 0 < R) : SmoothRiemannianMetric (𝓡 4) E4 :=
  conformalMetric (euclideanMetric (E := E4)) (collarConformalFactor R hR)

/-- On `{r ≥ 2R}` the rescaled metric is `r⁻² δ`. -/
theorem collarConformalMetric_inner_of_two_mul_le (R : ℝ) (hR : 0 < R) {x : E4}
    (hx : 2 * R ≤ ‖x‖) (v w : E4) :
    (collarConformalMetric R hR).inner x v w = (‖x‖ ^ 2)⁻¹ * inner ℝ v w := by
  have hpos : 0 < ‖x‖ := by linarith
  change Real.exp (2 * collarConformalExponent R x) * inner ℝ v w = _
  rw [collarConformalExponent_of_two_mul_le R hR hx]
  congr 1
  rw [show 2 * -Real.log ‖x‖ = -Real.log (‖x‖ ^ 2) by rw [Real.log_pow]; push_cast; ring,
    Real.exp_neg, Real.exp_log (by positivity)]

/-- On `{r ≤ R}` the rescaled metric is Euclidean. -/
theorem collarConformalMetric_inner_of_le (R : ℝ) (hR : 0 < R) {x : E4}
    (hx : ‖x‖ ≤ R) (v w : E4) :
    (collarConformalMetric R hR).inner x v w = inner ℝ v w := by
  change Real.exp (2 * collarConformalExponent R x) * inner ℝ v w = _
  rw [collarConformalExponent_of_le R hR hx, mul_zero, Real.exp_zero, one_mul]

/-- The rescaled metric is invariant under every linear isometry of `ℝ⁴`, in particular
under every finite orthogonal end action. -/
theorem collarConformalMetric_inner_linearIsometry (R : ℝ) (hR : 0 < R)
    (A : E4 ≃ₗᵢ[ℝ] E4) (x v w : E4) :
    (collarConformalMetric R hR).inner (A x) (A v) (A w) =
      (collarConformalMetric R hR).inner x v w := by
  change Real.exp (2 * collarConformalExponent R (A x)) * inner ℝ (A v) (A w) =
    Real.exp (2 * collarConformalExponent R x) * inner ℝ v w
  rw [LinearIsometryEquiv.inner_map_map]
  simp only [collarConformalExponent, LinearIsometryEquiv.norm_map]

/-- **The rescaled end has vanishing signature density** (it is conformally flat). -/
theorem metricSignatureDensity4_collarConformalMetric (R : ℝ) (hR : 0 < R)
    (o : ManifoldOrientation (𝓡 4) E4 4) (x : E4) :
    metricSignatureDensity4 (collarConformalMetric R hR) o x = 0 :=
  metricSignatureDensity4_conformal_euclidean_eq_zero _ o x

end IndexTheory

noncomputable section
open Manifold Module Set Metric DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace IndexTheory

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1
private instance logFact : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

/-- Derivative of the Euclidean norm away from the origin. -/
private theorem hasFDerivAt_norm_four {x : E4} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E4 => ‖y‖) ((‖x‖)⁻¹ • innerSL ℝ x) x := by
  have hn : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt hn
  have he : (fun y : E4 => √(‖y‖ ^ 2)) = fun y => ‖y‖ := by
    funext y; exact Real.sqrt_sq (norm_nonneg y)
  rw [he, Real.sqrt_sq (norm_nonneg x)] at h
  convert h using 1
  ext v
  simp only [smul_apply, smul_eq_mul, two_smul, add_apply]
  field_simp
  ring

/-- Derivative of the radial projection `y ↦ y/‖y‖`. -/
private theorem hasFDerivAt_normalize {x : E4} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E4 => ‖y‖⁻¹ • y)
      ((‖x‖)⁻¹ • ContinuousLinearMap.id ℝ E4 +
        (-(‖x‖ ^ 2)⁻¹ • ((‖x‖)⁻¹ • innerSL ℝ x)).smulRight x) x := by
  have hinv := (hasDerivAt_inv (norm_ne_zero_iff.mpr hx)).comp_hasFDerivAt x
    (hasFDerivAt_norm_four hx)
  exact hinv.smul (hasFDerivAt_id x)

/-- Derivative of `log ‖y‖`. -/
private theorem hasFDerivAt_log_norm {x : E4} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E4 => Real.log ‖y‖) ((‖x‖)⁻¹ • ((‖x‖)⁻¹ • innerSL ℝ x)) x :=
  (hasFDerivAt_norm_four hx).log (norm_ne_zero_iff.mpr hx)

/-- The pointwise identity behind `r⁻² δ = dt² + g_round` with `t = log r`. -/
private theorem polar_identity {x : E4} (hx : x ≠ 0) (v w : E4) :
    inner ℝ ((‖x‖)⁻¹ • v + (-(‖x‖ ^ 2)⁻¹ * ((‖x‖)⁻¹ * inner ℝ x v)) • x)
        ((‖x‖)⁻¹ • w + (-(‖x‖ ^ 2)⁻¹ * ((‖x‖)⁻¹ * inner ℝ x w)) • x) +
      ((‖x‖)⁻¹ * ((‖x‖)⁻¹ * inner ℝ x v)) * ((‖x‖)⁻¹ * ((‖x‖)⁻¹ * inner ℝ x w)) =
      (‖x‖ ^ 2)⁻¹ * inner ℝ v w := by
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq, RCLike.conj_to_real]
  rw [real_inner_comm v x, real_inner_comm w x]
  field_simp
  ring


local notation "IR" => (ModelWithCorners.prod 𝓘(ℝ) (𝓡 3))
local notation "RI" => (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ))
variable {Γ : Type*} [Group Γ] [Finite Γ]
  (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ a : Γ, ∀ x : S3, ρ a (x : E4) = x → a = 1)
  (R₀ : ℝ) (hR₀ : 0 ≤ R₀)
local notation "Q" => (Topology.ClosedOrientedManifold.Carrier
  (Topology.ConnectedClosedOrientedManifold.toClosedOrientedManifold
    (orthogonalSphereQuotientManifold ρ hdet hfree)))
local notation "Ext" => (TopologicalSpace.Opens.mk (Set.preimage (norm : E4 → ℝ) (Ioi R₀)) (isOpen_Ioi.preimage continuous_norm))

include hR₀ in
omit [Finite Γ] in
private theorem ext_ne_zero (x : Ext) : (x : E4) ≠ 0 := by
  intro h
  have hx : R₀ < ‖(x : E4)‖ := x.property
  rw [h, norm_zero] at hx
  linarith

/-- The unit direction `x/‖x‖` of a point of the exterior. -/
def exteriorDirection (x : Ext) : S3 :=
  ⟨‖(x : E4)‖⁻¹ • (x : E4), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (ext_ne_zero R₀ hR₀ x))]⟩

private theorem hasMFDerivAt_ext {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E4 → F} {f' : E4 →L[ℝ] F} (x : Ext) (hf : HasFDerivAt f f' (x : E4)) :
    HasMFDerivAt (𝓡 4) 𝓘(ℝ, F) (fun y : Ext => f (y : E4)) x f' := by
  have h1 : HasMFDerivAt 𝓘(ℝ, E4) 𝓘(ℝ, F) f (x : E4) f' := hasMFDerivAt_iff_hasFDerivAt.mpr hf
  have h2 := hasMFDerivAt_subtype_val (I := 𝓡 4) Ext x
  exact h1.comp x h2

include hR₀ in
private theorem contMDiff_normalize_ext :
    ContMDiff (𝓡 4) 𝓘(ℝ, E4) ∞ (fun y : Ext => ‖(y : E4)‖⁻¹ • (y : E4)) := by
  intro x
  have hx := ext_ne_zero R₀ hR₀ x
  have hc : ContDiffAt ℝ ∞ (fun y : E4 => ‖y‖⁻¹ • y) (x : E4) :=
    ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
  exact hc.contMDiffAt.comp x (contMDiff_subtype_val x)

theorem contMDiff_exteriorDirection : ContMDiff (𝓡 4) (𝓡 3) ∞ (exteriorDirection R₀ hR₀) :=
  ContMDiff.codRestrict_sphere (contMDiff_normalize_ext R₀ hR₀) _

/-- **Logarithmic exterior coordinates** `x ↦ ([x/‖x‖], log ‖x‖) ∈ (S³/Γ) × ℝ`. -/
def logExteriorCoordinates (x : Ext) : Q × ℝ :=
  (orthogonalSphereProjection ρ hdet hfree (exteriorDirection R₀ hR₀ x), Real.log ‖(x : E4)‖)

include hR₀ in
/-- **The logarithmic exterior coordinates are a local isometry from `r⁻² δ` to the product
metric `g_round + dt²`.** -/
theorem logExteriorCoordinates_inner (x : Ext) (v w : E4) :
    ((orientedOrthogonalSphereRoundMetric ρ hdet hfree).prod (euclideanMetric (E := ℝ))).inner
        (logExteriorCoordinates ρ hdet hfree R₀ hR₀ x)
        (mfderiv (𝓡 4) RI (logExteriorCoordinates ρ hdet hfree R₀ hR₀) x v)
        (mfderiv (𝓡 4) RI (logExteriorCoordinates ρ hdet hfree R₀ hR₀) x w) =
      (‖(x : E4)‖ ^ 2)⁻¹ * inner ℝ v w := by
  have hx := ext_ne_zero R₀ hR₀ x
  let dir := exteriorDirection R₀ hR₀
  let p := orthogonalSphereProjection ρ hdet hfree
  have hp := orthogonalSphereProjection_isLocalDiffeomorph ρ hdet hfree
  have hdir : MDifferentiableAt (𝓡 4) (𝓡 3) dir x :=
    (contMDiff_exteriorDirection R₀ hR₀ x).mdifferentiableAt (by simp)
  have hpd : MDifferentiableAt (𝓡 3) (𝓡 3) p (dir x) := (hp (dir x)).mdifferentiableAt (by simp)
  have hA : MDifferentiableAt (𝓡 4) (𝓡 3) (fun y => p (dir y)) x := hpd.comp x hdir
  have hBd := hasMFDerivAt_ext R₀ x (hasFDerivAt_log_norm hx)
  have hB : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (fun y : Ext => Real.log ‖(y : E4)‖) x :=
    hBd.mdifferentiableAt
  have hNd := hasMFDerivAt_ext R₀ x (hasFDerivAt_normalize hx)
  have hι : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E4) ((↑) : S3 → E4) (dir x) :=
    (contMDiff_coe_sphere (m := ∞) (dir x)).mdifferentiableAt (by simp)
  have hincl : ∀ u : E4, mfderiv (𝓡 3) 𝓘(ℝ, E4) ((↑) : S3 → E4) (dir x)
      (mfderiv (𝓡 4) (𝓡 3) dir x u) =
      ((‖(x : E4)‖)⁻¹ • ContinuousLinearMap.id ℝ E4 +
        (-(‖(x : E4)‖ ^ 2)⁻¹ • ((‖(x : E4)‖)⁻¹ • innerSL ℝ (x : E4))).smulRight (x : E4)) u := by
    intro u
    exact (mfderiv_comp_apply x hι hdir u).symm.trans
      (congrFun (congrArg DFunLike.coe hNd.mfderiv) u)
  have hround : ∀ a b : TangentSpace (𝓡 3) (dir x),
      (orientedOrthogonalSphereRoundMetric ρ hdet hfree).inner (p (dir x))
        (mfderiv (𝓡 3) (𝓡 3) p (dir x) a) (mfderiv (𝓡 3) (𝓡 3) p (dir x) b) =
      @inner ℝ E4 _ (mfderiv (𝓡 3) 𝓘(ℝ, E4) ((↑) : S3 → E4) (dir x) a)
        (mfderiv (𝓡 3) 𝓘(ℝ, E4) ((↑) : S3 → E4) (dir x) b) := by
    intro a b
    rw [← localPullMetric_inner (orientedOrthogonalSphereRoundMetric ρ hdet hfree) p hp,
      localPullMetric_orientedOrthogonalSphereRoundMetric ρ hdet hfree,
      DifferentialGeometry.Geometry.roundMetric_inner]
    rfl
  have hAd : ∀ u : E4, mfderiv (𝓡 4) (𝓡 3) (fun y => p (dir y)) x u =
      mfderiv (𝓡 3) (𝓡 3) p (dir x) (mfderiv (𝓡 4) (𝓡 3) dir x u) :=
    fun u => mfderiv_comp_apply x hpd hdir u
  have he : ∀ a b : ℝ,
      (euclideanMetric (E := ℝ)).inner (Real.log ‖(x : E4)‖) a b = a * b := by
    intro a b
    change inner ℝ a b = a * b
    exact (RCLike.inner_apply (𝕜 := ℝ) a b).trans (by rw [starRingEnd_apply, star_trivial, mul_comm])
  change ((orientedOrthogonalSphereRoundMetric ρ hdet hfree).prod (euclideanMetric (E := ℝ))).inner
      (p (dir x), Real.log ‖(x : E4)‖)
      (mfderiv (𝓡 4) RI (fun y => (p (dir y), Real.log ‖(y : E4)‖)) x v)
      (mfderiv (𝓡 4) RI (fun y => (p (dir y), Real.log ‖(y : E4)‖)) x w) = _
  rw [mfderiv_prodMk hA hB, SmoothRiemannianMetric.prod_inner]
  change (orientedOrthogonalSphereRoundMetric ρ hdet hfree).inner (p (dir x))
      (mfderiv (𝓡 4) (𝓡 3) (fun y => p (dir y)) x v)
      (mfderiv (𝓡 4) (𝓡 3) (fun y => p (dir y)) x w) +
    (euclideanMetric (E := ℝ)).inner (Real.log ‖(x : E4)‖)
      (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (fun y : Ext => Real.log ‖(y : E4)‖) x v)
      (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (fun y : Ext => Real.log ‖(y : E4)‖) x w) = _
  have hBv : ∀ u : E4, mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (fun y : Ext => Real.log ‖(y : E4)‖) x u =
      (‖(x : E4)‖)⁻¹ * ((‖(x : E4)‖)⁻¹ * inner ℝ (x : E4) u) := by
    intro u
    rw [hBd.mfderiv]
    rfl
  rw [hAd v, hAd w, hround, hincl, hincl, hBv v, hBv w]
  erw [he]
  rw [← polar_identity hx v w]
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]


/-- The radial reparametrization `(q, s) ↦ (q, log (s + R₀))` of the shifted collar coordinate,
as a partial diffeomorphism of `Q × ℝ`. -/
def logShiftPartialDiffeomorph : PartialDiffeomorph RI RI (Q × ℝ) (Q × ℝ) ∞ where
  toFun p := (p.1, Real.log (p.2 + R₀))
  invFun p := (p.1, Real.exp p.2 - R₀)
  source := univ ×ˢ Ioi (-R₀)
  target := univ
  map_source' _ _ := mem_univ _
  map_target' p _ := ⟨mem_univ _, by
    change -R₀ < Real.exp p.2 - R₀
    linarith [Real.exp_pos p.2]⟩
  left_inv' p hp := by
    have hp2 : 0 < p.2 + R₀ := by have := hp.2; change -R₀ < p.2 at this; linarith
    change (p.1, Real.exp (Real.log (p.2 + R₀)) - R₀) = p
    rw [Real.exp_log hp2, add_sub_cancel_right]
  right_inv' p _ := by
    change (p.1, Real.log (Real.exp p.2 - R₀ + R₀)) = p
    rw [sub_add_cancel, Real.log_exp]
  open_source := isOpen_univ.prod isOpen_Ioi
  open_target := isOpen_univ
  contMDiffOn_toFun := by
    intro p hp
    have hp2 : p.2 + R₀ ≠ 0 := by
      have := hp.2; change -R₀ < p.2 at this; linarith
    have hl : ContDiffAt ℝ ∞ (fun s : ℝ => Real.log (s + R₀)) p.2 :=
      (Real.contDiffAt_log.mpr hp2).comp p.2 (contDiffAt_id.add contDiffAt_const)
    exact (contMDiffAt_fst.prodMk (hl.contMDiffAt.comp p contMDiffAt_snd)).contMDiffWithinAt
  contMDiffOn_invFun := by
    intro p _
    have hl : ContDiffAt ℝ ∞ (fun s : ℝ => Real.exp s - R₀) p.2 :=
      Real.contDiff_exp.contDiffAt.sub contDiffAt_const
    exact (contMDiffAt_fst.prodMk (hl.contMDiffAt.comp p contMDiffAt_snd)).contMDiffWithinAt

theorem logShiftPartialDiffeomorph_apply (p : Q × ℝ) :
    logShiftPartialDiffeomorph ρ hdet hfree R₀ p = (p.1, Real.log (p.2 + R₀)) := rfl

/-- The logarithmic coordinates factor through the shifted exterior coordinates. -/
theorem logExteriorCoordinates_eq_comp :
    logExteriorCoordinates ρ hdet hfree R₀ hR₀ =
      logShiftPartialDiffeomorph ρ hdet hfree R₀ ∘ orthogonalExteriorCoordinates ρ hdet hfree R₀ hR₀ := by
  funext x
  change (orthogonalSphereProjection ρ hdet hfree (exteriorDirection R₀ hR₀ x),
      Real.log ‖(x : E4)‖) =
    ((orthogonalExteriorCoordinates ρ hdet hfree R₀ hR₀ x).1,
      Real.log ((orthogonalExteriorCoordinates ρ hdet hfree R₀ hR₀ x).2 + R₀))
  rw [orthogonalExteriorCoordinates_radius, sub_add_cancel]
  congr 1
  change _ = (puncturedOrthogonalProjection ρ hdet hfree _).1
  rw [puncturedOrthogonalProjection_direction]
  congr 1
  apply Subtype.ext
  simp [exteriorDirection]

private theorem logShift_mem_source (x : Ext) :
    orthogonalExteriorCoordinates ρ hdet hfree R₀ hR₀ x ∈
      (logShiftPartialDiffeomorph ρ hdet hfree R₀).source := by
  refine ⟨mem_univ _, ?_⟩
  change -R₀ < (orthogonalExteriorCoordinates ρ hdet hfree R₀ hR₀ x).2
  rw [orthogonalExteriorCoordinates_radius]
  have : R₀ < ‖(x : E4)‖ := x.property
  linarith

/-- The logarithmic exterior coordinates are a local diffeomorphism. -/
theorem logExteriorCoordinates_isLocalDiffeomorph :
    IsLocalDiffeomorph (𝓡 4) RI ∞ (logExteriorCoordinates ρ hdet hfree R₀ hR₀) := by
  intro x
  rw [logExteriorCoordinates_eq_comp]
  exact (orthogonalExteriorCoordinates_isLocalDiffeomorph ρ hdet hfree R₀ hR₀ x).comp RI (Q × ℝ)
    ((logShiftPartialDiffeomorph ρ hdet hfree R₀).isLocalDiffeomorphAt RI RI ∞
      (logShift_mem_source ρ hdet hfree R₀ hR₀ x))


private theorem positive_comp_at'
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'} {K : ModelWithCorners ℝ G H''}
    {A B C : Type*} [TopologicalSpace A] [ChartedSpace H A]
    [TopologicalSpace B] [ChartedSpace H' B] [TopologicalSpace C] [ChartedSpace H'' C]
    [IsManifold I ∞ A] [IsManifold J ∞ B] [IsManifold K ∞ C]
    {n : ℕ} {f : A → B} {g : B → C} {x : A}
    (hf : IsLocalDiffeomorphAt I J ∞ f x) (hg : IsLocalDiffeomorphAt J K ∞ g (f x))
    (oA : ManifoldOrientation I A n) (oB : ManifoldOrientation J B n)
    (oC : ManifoldOrientation K C n)
    (hfo : Orientation.map (Fin n) (hf.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
      (oA.orientation x) = oB.orientation (f x))
    (hgo : Orientation.map (Fin n) (hg.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
      (oB.orientation (f x)) = oC.orientation (g (f x))) :
    Orientation.map (Fin n) ((hf.comp K C hg).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
      (oA.orientation x) = oC.orientation (g (f x)) := by
  have hd : ((hf.comp K C hg).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv =
      (hf.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv.trans
        (hg.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv := by
    apply LinearEquiv.ext
    intro v
    exact mfderiv_comp_apply x (hg.mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp)) v
  rw [hd, orientation_map_trans_fin, hfo, hgo]

private theorem timeFirst_basis_iff (p : Q × ℝ) (b : Module.Basis (Fin 4) ℝ (TangentSpace RI p)) :
    b.orientation = (timeFirstOrientation (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
      (orthogonalSphereQuotientManifold ρ hdet hfree).orientation).orientation p ↔
    0 < timeFirstForm (metricVolumeForm (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
      (orthogonalSphereQuotientManifold ρ hdet hfree).orientation) p b := by
  unfold timeFirstOrientation
  exact DifferentialForm.basis_orientation_eq_iff _ _ _ p b

private theorem mfderiv_logShift (p : Q × ℝ) (hp : p ∈ (logShiftPartialDiffeomorph ρ hdet hfree R₀).source)
    (v : TangentSpace RI p) :
    mfderiv RI RI (logShiftPartialDiffeomorph ρ hdet hfree R₀) p v =
      (v.1, (p.2 + R₀)⁻¹ * v.2) := by
  have hp2 : p.2 + R₀ ≠ 0 := by have := hp.2; change -R₀ < p.2 at this; linarith
  have hd : HasDerivAt (fun s : ℝ => Real.log (s + R₀)) (1 / (p.2 + R₀)) p.2 :=
    ((hasDerivAt_id p.2).add_const R₀).log hp2
  have hl : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun s : ℝ => Real.log (s + R₀)) p.2
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (1 / (p.2 + R₀))) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr hd.hasFDerivAt
  have h2 : HasMFDerivAt RI 𝓘(ℝ) (fun q : Q × ℝ => Real.log (q.2 + R₀)) p
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (1 / (p.2 + R₀))).comp
        (ContinuousLinearMap.snd ℝ (TangentSpace (𝓡 3) p.1) (TangentSpace 𝓘(ℝ, ℝ) p.2))) :=
    hl.comp p (hasMFDerivAt_snd (I := 𝓡 3) (I' := 𝓘(ℝ)) p)
  have hfst := hasMFDerivAt_fst (I := 𝓡 3) (I' := 𝓘(ℝ)) p
  change mfderiv RI RI (fun q : Q × ℝ => (q.1, Real.log (q.2 + R₀))) p v = _
  rw [mfderiv_prodMk hfst.mdifferentiableAt h2.mdifferentiableAt, hfst.mfderiv, h2.mfderiv]
  change (v.1, (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (1 / (p.2 + R₀))) v.2) = _
  simp [mul_comm]

private theorem timeFirstForm_scale_time (α : DifferentialForm (𝓡 3) Q 3) (q : Q) (s s' c : ℝ)
    (v : Fin 4 → TangentSpace RI (q, s)) (w : Fin 4 → TangentSpace RI (q, s'))
    (hw1 : ∀ i, (w i).1 = (v i).1) (hw2 : ∀ i, (w i).2 = c * (v i).2) :
    timeFirstForm α (q, s') w = c * timeFirstForm α (q, s) v := by
  rw [timeFirstForm_apply, timeFirstForm_apply]
  simp only [hw1, hw2]
  ring

private theorem logShift_positive (p : Q × ℝ)
    (hp : p ∈ (logShiftPartialDiffeomorph ρ hdet hfree R₀).source) :
    Orientation.map (Fin 4)
      (((logShiftPartialDiffeomorph ρ hdet hfree R₀).isLocalDiffeomorphAt RI RI ∞ hp).mfderivToContinuousLinearEquiv
        (by simp)).toLinearEquiv
      ((timeFirstOrientation (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
        (orthogonalSphereQuotientManifold ρ hdet hfree).orientation).orientation p) =
    (timeFirstOrientation (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
        (orthogonalSphereQuotientManifold ρ hdet hfree).orientation).orientation
      (logShiftPartialDiffeomorph ρ hdet hfree R₀ p) := by
  have hp2 : 0 < p.2 + R₀ := by have := hp.2; change -R₀ < p.2 at this; linarith
  set oT := (timeFirstOrientation (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
        (orthogonalSphereQuotientManifold ρ hdet hfree).orientation)
  set T := (((logShiftPartialDiffeomorph ρ hdet hfree R₀).isLocalDiffeomorphAt RI RI ∞ hp).mfderivToContinuousLinearEquiv
        (by simp)).toLinearEquiv
  have hcard : Fintype.card (Fin 4) = Module.finrank ℝ (TangentSpace RI p) := by
    change 4 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3) × ℝ)
    simp [Module.finrank_prod]
  set b := (oT.orientation p).someBasis hcard
  have hb : b.orientation = oT.orientation p := Orientation.someBasis_orientation _ _
  have hbpos := (timeFirst_basis_iff ρ hdet hfree p b).mp hb
  rw [← hb, ← Module.Basis.orientation_map]
  apply (timeFirst_basis_iff ρ hdet hfree _ (b.map T)).mpr
  have hT : ∀ i, (b.map T) i = (((b i : EuclideanSpace ℝ (Fin 3) × ℝ)).1,
      (p.2 + R₀)⁻¹ * ((b i : EuclideanSpace ℝ (Fin 3) × ℝ)).2) := by
    intro i
    rw [Module.Basis.map_apply]
    exact mfderiv_logShift ρ hdet hfree R₀ p hp (b i)
  have hval : timeFirstForm (metricVolumeForm (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
      (orthogonalSphereQuotientManifold ρ hdet hfree).orientation)
      (logShiftPartialDiffeomorph ρ hdet hfree R₀ p) (b.map T) =
      (p.2 + R₀)⁻¹ * timeFirstForm (metricVolumeForm (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
      (orthogonalSphereQuotientManifold ρ hdet hfree).orientation) p b := by
    exact timeFirstForm_scale_time ρ hdet hfree _ p.1 p.2 _ _ b (b.map T)
      (fun i => by rw [hT i]) (fun i => by rw [hT i])
  rw [hval]
  exact mul_pos (inv_pos.mpr hp2) hbpos

/-- **Orientation: standard `ℝ⁴` maps to the time-first product orientation.** The time
coordinate `t = log r` increases outward, so this is the outward-normal-first convention. -/
theorem logExteriorCoordinates_positive (x : Ext) :
    Orientation.map (Fin 4)
      ((logExteriorCoordinates_isLocalDiffeomorph ρ hdet hfree R₀ hR₀ x).mfderivToContinuousLinearEquiv
        (by simp)).toLinearEquiv
      (((ManifoldOrientation.modelSpace
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation (by simp)).restrictOpen Ext).orientation x) =
      (timeFirstOrientation (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
        (orthogonalSphereQuotientManifold ρ hdet hfree).orientation).orientation
        (logExteriorCoordinates ρ hdet hfree R₀ hR₀ x) := by
  have hc := orthogonalExteriorCoordinates_isLocalDiffeomorph ρ hdet hfree R₀ hR₀ x
  have hL := (logShiftPartialDiffeomorph ρ hdet hfree R₀).isLocalDiffeomorphAt RI RI ∞
      (logShift_mem_source ρ hdet hfree R₀ hR₀ x)
  have h := positive_comp_at' hc hL _ _ _
    (orthogonalExteriorCoordinates_positive ρ hdet hfree R₀ hR₀ x)
    (logShift_positive ρ hdet hfree R₀ _ (logShift_mem_source ρ hdet hfree R₀ hR₀ x))
  have hd : ((logExteriorCoordinates_isLocalDiffeomorph ρ hdet hfree R₀ hR₀ x).mfderivToContinuousLinearEquiv
        (by simp)).toLinearEquiv =
      ((hc.comp RI (Q × ℝ) hL).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv := by
    apply LinearEquiv.ext
    intro v
    change mfderiv (𝓡 4) RI (logExteriorCoordinates ρ hdet hfree R₀ hR₀) x v =
      mfderiv (𝓡 4) RI (logShiftPartialDiffeomorph ρ hdet hfree R₀ ∘
        orthogonalExteriorCoordinates ρ hdet hfree R₀ hR₀) x v
    rw [logExteriorCoordinates_eq_comp]
  rw [hd, congrFun (logExteriorCoordinates_eq_comp ρ hdet hfree R₀ hR₀) x]
  exact h

end IndexTheory

namespace IndexTheory

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1
local notation "RI" => (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ))
variable {Γ : Type*} [Group Γ] [Finite Γ]
  (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ a : Γ, ∀ x : S3, ρ a (x : E4) = x → a = 1)
  (R₀ : ℝ) (hR₀ : 0 ≤ R₀)
local notation "Ext" => (TopologicalSpace.Opens.mk (Set.preimage (norm : E4 → ℝ) (Set.Ioi R₀)) (isOpen_Ioi.preimage continuous_norm))

/-- **The conformal collar is an exact round product.** On `{r ≥ 2R}`, the cutoff conformal
metric `e^{2u_R} δ = r⁻² δ` is carried by the logarithmic exterior coordinates
`x ↦ ([x/‖x‖], log ‖x‖)` isometrically onto `g_round + dt²` on `(S³/Γ) × ℝ`. -/
theorem collarConformalMetric_eq_product (R : ℝ) (hR : 0 < R) (x : Ext)
    (hx : 2 * R ≤ ‖(x : E4)‖) (v w : E4) :
    (collarConformalMetric R hR).inner (x : E4) v w =
      ((orientedOrthogonalSphereRoundMetric ρ hdet hfree).prod (euclideanMetric (E := ℝ))).inner
        (logExteriorCoordinates ρ hdet hfree R₀ hR₀ x)
        (mfderiv (𝓡 4) RI (logExteriorCoordinates ρ hdet hfree R₀ hR₀) x v)
        (mfderiv (𝓡 4) RI (logExteriorCoordinates ρ hdet hfree R₀ hR₀) x w) := by
  rw [collarConformalMetric_inner_of_two_mul_le R hR hx, logExteriorCoordinates_inner]

end IndexTheory
