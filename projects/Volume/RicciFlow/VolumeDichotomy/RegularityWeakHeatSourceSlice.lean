/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityWeakHeatActualSaturatedInputs

/-! # The actual forced source equals the derivative pairing on each retained slice -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [T2Space M] [SigmaCompactSpace M] in
/-- Product derivative for a saturated pointwise heat coordinate and a
moving test. Only the individual spatial slice is differentiated in space. -/
theorem regularity_saturated_moving_test_hasDerivAt
    {u φ : ℝ → M → ℝ} {t : ℝ} {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hheat : ∀ x, HasDerivAt (fun s => u s x) (laplacian (LeviCivita g) g (u t) x) t)
    (hφ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry φ)) {m : ℝ} (hm : 0 < m) (x : M) :
    HasDerivAt (fun s => regularityValueTruncation m (u s x)*φ s x)
      (regularityValueTruncationSlope m (u t x)*laplacian (LeviCivita g) g (u t) x*φ t x +
        regularityValueTruncation m (u t x)*deriv (fun s => φ s x) t) t := by
  have hφt : DifferentiableAt ℝ (fun s => φ s x) t :=
    ((hφ.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp)) t
  exact ((regularityValueTruncation_hasDerivAt hm _).comp t (hheat x)).mul hφt.hasDerivAt

/-- For each time the literal forced source is the integral of the
pointwise derivative. This identity includes the time variation of the test
and uses no differentiation under the integral sign. -/
theorem regularity_saturated_source_eq_integral_slice_derivative
    (q : SmoothRiemannianMetric 𝓘(ℝ, E) M) (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {t : ℝ} {u : ℝ → M → ℝ} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (u t))
    (hheat : ∀ x, HasDerivAt (fun s => u s x) (laplacian (LeviCivita (G t)) (G t) (u t) x) t)
    {J : Set ℝ} {O : Set M} (φ : RegularityWeakHeatSpacetimeTest (E := E) J O) (n : ℕ) :
    regularitySaturatedFamilySource q G u O n φ.val t =
      ∫ x, deriv (fun s => regularityValueTruncation ((n : ℝ)+1) (u s x)*φ.val s x) t
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) M q := by
  let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M q
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  let m := (n : ℝ)+1
  have hm : 0 < m := by dsimp [m]; positivity
  let v := fun s x => regularityValueTruncation m (u s x)
  let A := regularityFixedVolumeAdjoint q (G t) (φ.val t)
  let D := fun x => deriv (fun s => φ.val s x) t
  let e := normGradSqFun (G t) (u t)
  let R := fun x => regularityValueTruncationSecond m (u t x)*(e x*φ.val t x)
  let K := Prod.snd '' tsupport (uncurry φ.val)
  have hK : IsCompact K := φ.property.2.1.image continuous_snd
  have hzero (x : M) (hx : x ∉ K) := regularity_heat_test_operators_zero_off_tsupport
    q G φ.val (t := t) (x := x) (fun h => hx ⟨(t,x),h,rfl⟩)
  have hφs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (φ.val t) :=
    φ.property.1.comp (contMDiff_const.prodMk contMDiff_id)
  have hφc : HasCompactSupport (φ.val t) := HasCompactSupport.intro hK (fun x hx => (hzero x hx).1)
  have hvc := (regularityValueTruncation_spatial hu hm).1.continuous
  have hDt := regularity_spacetime_test_time_derivative_contMDiff φ.property.1
  have hDc : Continuous D := hDt.continuous.comp (continuous_const.prodMk continuous_id)
  have hAc : Continuous A := (riemannianVolumeDensity_contMDiff q (G t)).continuous.mul
    (contMDiff_laplacian_leviCivita (G t)
      ((riemannianVolumeDensity_contMDiff (G t) q).mul hφs)).continuous
  have hiA : Integrable (fun x => v t x * A x) μ := by
    apply (hvc.mul hAc).integrable_of_hasCompactSupport
    apply HasCompactSupport.intro hK
    intro x hx
    change v t x * A x = 0
    exact mul_eq_zero_of_right _ (hzero x hx).2.2
  have hiD : Integrable (fun x => v t x * D x) μ := by
    apply (hvc.mul hDc).integrable_of_hasCompactSupport
    apply HasCompactSupport.intro hK
    intro x hx
    change v t x * D x = 0
    exact mul_eq_zero_of_right _ (hzero x hx).2.1
  have hRc : Continuous R := ((regularityValueTruncationSecond_continuous m).comp
    hu.continuous).mul ((normGradSqFun_continuous (G t) hu).mul hφs.continuous)
  have hiR : Integrable R μ := hRc.integrable_of_hasCompactSupport hφc.mul_left.mul_left
  have hvdt (x : M) : deriv (fun s => v s x) t =
      regularityValueTruncationSlope m (u t x)*laplacian (LeviCivita (G t)) (G t) (u t) x :=
    ((regularityValueTruncation_hasDerivAt hm _).comp t (hheat x)).deriv
  have hsl : Continuous (regularityValueTruncationSlope m) := continuous_iff_continuousAt.mpr
    (fun x => (regularityValueTruncationSlope_hasDerivAt m x).continuousAt)
  have hder : Continuous (fun x => deriv (fun s => v s x) t) := by
    simp_rw [hvdt]
    exact (hsl.comp hu.continuous).mul (contMDiff_laplacian_leviCivita (G t) hu).continuous
  have hiV : Integrable (fun x => φ.val t x*deriv (fun s => v s x) t) μ :=
    (hφs.continuous.mul hder).integrable_of_hasCompactSupport hφc.mul_right
  have hgreen := integral_saturated_time_derivative_eq_fixed_adjoint q (G t) hu hheat hφs hφc hm
  change (∫ x, φ.val t x*deriv (fun s => v s x) t ∂μ) =
    (∫ x, v t x*A x ∂μ) - ∫ x, R x ∂μ at hgreen
  change (∫ x in O, v t x*(D x+A x)-R x ∂μ) = _
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    have h := regularity_heat_test_operators_zero_off_tsupport q G φ.val (t := t) (x := x)
      (fun h => hx (φ.property.2.2 h).2)
    simp only [D,A,R,h.1,h.2.1,h.2.2,add_zero,mul_zero,sub_zero])]
  calc
    _ = ((∫ x, v t x*D x ∂μ)+(∫ x, v t x*A x ∂μ)) - ∫ x, R x ∂μ := by
      simp_rw [mul_add]
      have hadd : Integrable (fun x => v t x * D x + v t x * A x) μ := hiD.add hiA
      rw [integral_sub hadd hiR, integral_add hiD hiA]
    _ = (∫ x, φ.val t x*deriv (fun s => v s x) t ∂μ) + ∫ x, v t x*D x ∂μ := by linarith
    _ = _ := by
      rw [← integral_add hiV hiD]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change φ.val t x * deriv (fun s => v s x) t + v t x * D x =
          deriv (fun s => regularityValueTruncation m (u s x) * φ.val s x) t
        rw [(regularity_saturated_moving_test_hasDerivAt hheat φ.property.1 hm x).deriv,hvdt]
        dsimp only [D,v]
        ring

end RicciFlow.VolumeDichotomy
