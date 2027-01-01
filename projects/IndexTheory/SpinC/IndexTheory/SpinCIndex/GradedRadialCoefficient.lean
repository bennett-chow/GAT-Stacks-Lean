import IndexTheory.SpinCIndex.CoordinateGradedSource
import IndexTheory.SpinCIndex.RadialQuadraticJet
import IndexTheory.Analysis.RadialIntegralNaturality

/-!
# The graded second coefficient from a local radial transport recursion

This completes the local algebra and calculus once the same genuine geometric
recursion is expressed in the supplied radial frame. The coefficient is never
defined by a curvature polynomial. The full theorem derives its first graded
source and first centre value from the displayed recursion before evaluating
the second coefficient.

The original bundle operator, frames, density, complex linearity and source
regularity still need their geometric comparisons. The result here is an
explicit conditional local calculation, not a geometric local index theorem.
-/

noncomputable section
open Filter Set DifferentialGeometry.Integral
open scoped Topology

namespace IndexTheory.SpinCIndex

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A]
  {ι : Type*} [Fintype ι]

/-- Ordered multiplication followed by the same continuous real trace.
No cyclicity or commutativity hypothesis is imposed. -/
def traceProductBilinear (τ : A →L[ℝ] ℝ) : A →L[ℝ] A →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ A A ℝ τ).comp (ContinuousLinearMap.mul ℝ A)

/-- The bilinear pairing retains the original multiplication and functional. -/
theorem traceProductBilinear_apply (τ : A →L[ℝ] ℝ) (a b : A) :
    traceProductBilinear τ a b = τ (a * b) := rfl

/-- The trace of the supplied first radial recursion equals the actual
quadratic connection source integrated radially. The integral is justified by
continuity on a star-shaped domain, and trace cancellation holds as a field. -/
theorem trace_radial_first_transport [CompleteSpace A]
    (τ : A →L[ℝ] ℝ) (g : ι → ι → E → ℝ) (Γ : ι → ι → ι → E → ℝ)
    (a : ι → E → A) (e : ι → E) (V : E → A) (ρ : E → ℝ) (U1 : E → A)
    {U : Set E} (hU : IsOpen U) (hstar : StarConvex ℝ 0 U)
    (hρ : ContDiffOn ℝ 2 ρ U) (hρ0 : ∀ y ∈ U, ρ y ≠ 0)
    (ha : ∀ i, ContDiffOn ℝ 1 (a i) U)
    (hτone : τ 1 = 0) (hτa : ∀ i y, y ∈ U → τ (a i y) = 0)
    (hτV : ∀ y ∈ U, τ (V y) = 0)
    (hsource : ContinuousOn (fun y => (ρ y)⁻¹ •
      (coordinateConnectionLaplacian g Γ a e (fun z => ρ z • 1) y +
        V y * (ρ y • 1))) U)
    (hrec : ∀ y ∈ U, U1 y = ρ y • radialIntegral 0 (fun z => (ρ z)⁻¹ •
      (coordinateConnectionLaplacian g Γ a e (fun w => ρ w • 1) z +
        V z * (ρ z • 1))) y) {x : E} (hx : x ∈ U) :
    τ (U1 x) = ρ x * radialIntegral 0
      (quadraticConnectionSource (traceProductBilinear τ) g a) x := by
  rw [hrec x hx, map_smul, map_radialIntegral τ 0 hstar hsource hx]
  change ρ x * _ = ρ x * _
  congr 1
  unfold radialIntegral
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
  have hy : t • x ∈ U := hstar.smul_mem hx ht'.1 ht'.2
  have haz (i) : (fun y => τ (a i y)) =ᶠ[𝓝 (t • x)] fun _ => 0 := by
    filter_upwards [hU.mem_nhds hy] with y hy
    exact hτa i y hy
  simp only [pow_zero, one_smul]
  rw [trace_normalized_first_transport_source τ g Γ a e (V (t • x))
    (hρ.contDiffAt (hU.mem_nhds hy)) (hρ0 _ hy)
    (fun i => ((ha i).contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num))
    hτone haz (hτV _ hy)]
  simp [quadraticConnectionSource, traceProductBilinear_apply, Fintype.sum_prod_type]

/-- A checked assembly interface for the second centre coefficient. Its
assumptions are the original recursion, first trace germ, radial connection
jets and normal-centre geometry, with no prescribed curvature coefficient. -/
theorem trace_second_transport_coefficient [DecidableEq ι]
    (τ : A →L[ℝ] ℝ) (g : ι → ι → E → ℝ) (Γ : ι → ι → ι → E → ℝ)
    (a : ι → E → A) (e : ι → E) (Ω : ι → ι → A)
    (ρ : E → ℝ) (V : A) (U1 : E → A) (U2 : A)
    {U : Set E} (hU : IsOpen U) (hstar : StarConvex ℝ 0 U) (h0 : (0 : E) ∈ U)
    (hg : ∀ i j, ContDiffOn ℝ 2 (g i j) U) (ha : ∀ i, ContDiffOn ℝ 2 (a i) U)
    (hρ : ContDiffAt ℝ 2 ρ 0) (hρ0 : ρ 0 = 1)
    (hg0 : ∀ i j, g i j 0 = if i = j then 1 else 0)
    (hΓ0 : ∀ i j k, Γ i j k 0 = 0) (ha0 : ∀ i, a i 0 = 0)
    (hjet : ∀ k i, fderiv ℝ (a i) 0 (e k) = (1 / 2 : ℝ) • Ω k i)
    (hΩ : ∀ i, Ω i i = 0) (hτV : τ V = 0)
    (hU1 : ContDiffAt ℝ 2 U1 0)
    (htrace : (fun y => τ (U1 y)) =ᶠ[𝓝 (0 : E)]
      fun y => ρ y * radialIntegral 0
        (quadraticConnectionSource (traceProductBilinear τ) g a) y)
    (hone : U1 0 = coordinateConnectionLaplacian g Γ a e (fun y => ρ y • 1) 0 +
      V * (ρ 0 • 1))
    (htwo : U2 = (1 / 2 : ℝ) •
      (coordinateConnectionLaplacian g Γ a e U1 0 + V * U1 0)) :
    τ U2 = (1 / 2 : ℝ) * τ (V * V) +
      (1 / 12 : ℝ) * ∑ k, ∑ i, τ (Ω k i * Ω k i) := by
  have hdiv : ∑ i, fderiv ℝ (a i) 0 (e i) = 0 := by simp [hjet, hΩ]
  have hone' : U1 0 =
      (∑ i, fderiv ℝ (fderiv ℝ ρ) 0 (e i) (e i)) • 1 + V := by
    rw [hone, coordinateConnectionLaplacian_scalar_center g Γ a e hρ hg0 hΓ0 ha0 hdiv,
      hρ0, one_smul, mul_one]
  have hpotential : τ (V * U1 0) = τ (V * V) := by
    simp [hone', mul_add, hτV]
  have hessian_eq (X Y : E) : τ (fderiv ℝ (fderiv ℝ U1) 0 X Y) =
      fderiv ℝ (fderiv ℝ (fun y => ρ y * radialIntegral 0
        (quadraticConnectionSource (traceProductBilinear τ) g a) y)) 0 X Y := by
    rw [← fderiv_fderiv_clm_comp τ hU1 X Y, htrace.fderiv.fderiv_eq]
  have hlap : τ (coordinateConnectionLaplacian g Γ a e U1 0) =
      (1 / 6 : ℝ) * ∑ k, ∑ i, τ (Ω k i * Ω k i) := by
    rw [coordinateConnectionLaplacian_center g Γ a e U1 hg0 hΓ0 ha0 hdiv, map_sum]
    simp_rw [hessian_eq]
    exact radial_quadraticConnectionSource_laplacian (traceProductBilinear τ)
      g a ρ e Ω hU hstar h0 hg ha hρ hρ0 hg0 ha0 hjet
  rw [htwo, map_smul, map_add, hlap, hpotential]
  simp only [smul_eq_mul]
  ring

/-- The complete local graded calculation: derive the first trace germ and
first centre value from the actual displayed radial recursion, then derive the
coefficients one half and one twelfth for the second centre value. The scalar
curvature contribution to the first coefficient need not be computed. -/
theorem trace_second_radial_transport [CompleteSpace A] [DecidableEq ι]
    (τ : A →L[ℝ] ℝ) (g : ι → ι → E → ℝ) (Γ : ι → ι → ι → E → ℝ)
    (a : ι → E → A) (e : ι → E) (Ω : ι → ι → A)
    (ρ : E → ℝ) (V : E → A) (U1 : E → A) (U2 : A)
    {U : Set E} (hU : IsOpen U) (hstar : StarConvex ℝ 0 U) (h0 : (0 : E) ∈ U)
    (hg : ∀ i j, ContDiffOn ℝ 2 (g i j) U) (ha : ∀ i, ContDiffOn ℝ 2 (a i) U)
    (hΓ : ∀ i j k, ContinuousOn (Γ i j k) U) (hV : ContinuousOn V U)
    (hρ : ContDiffOn ℝ 2 ρ U) (hρnz : ∀ y ∈ U, ρ y ≠ 0) (hρ0 : ρ 0 = 1)
    (hg0 : ∀ i j, g i j 0 = if i = j then 1 else 0)
    (hΓ0 : ∀ i j k, Γ i j k 0 = 0) (ha0 : ∀ i, a i 0 = 0)
    (hjet : ∀ k i, fderiv ℝ (a i) 0 (e k) = (1 / 2 : ℝ) • Ω k i)
    (hΩ : ∀ i, Ω i i = 0)
    (hτone : τ 1 = 0) (hτa : ∀ i y, y ∈ U → τ (a i y) = 0)
    (hτV : ∀ y ∈ U, τ (V y) = 0)
    (hU1 : ContDiffAt ℝ 2 U1 0)
    (hrec : ∀ y ∈ U, U1 y = ρ y • radialIntegral 0 (fun z => (ρ z)⁻¹ •
      (coordinateConnectionLaplacian g Γ a e (fun w => ρ w • 1) z +
        V z * (ρ z • 1))) y)
    (htwo : U2 = (1 / 2 : ℝ) •
      (coordinateConnectionLaplacian g Γ a e U1 0 + V 0 * U1 0)) :
    τ U2 = (1 / 2 : ℝ) * τ (V 0 * V 0) +
      (1 / 12 : ℝ) * ∑ k, ∑ i, τ (Ω k i * Ω k i) := by
  have hsource := continuousOn_normalized_first_transport_source g Γ a e V ρ hU
    (fun i j => (hg i j).continuousOn) hΓ
    (fun i => (ha i).of_le (by norm_num)) hρ hρnz hV
  have htrace : (fun y => τ (U1 y)) =ᶠ[𝓝 (0 : E)]
      fun y => ρ y * radialIntegral 0
        (quadraticConnectionSource (traceProductBilinear τ) g a) y := by
    filter_upwards [hU.mem_nhds h0] with y hy
    exact trace_radial_first_transport τ g Γ a e V ρ U1 hU hstar hρ hρnz
      (fun i => (ha i).of_le (by norm_num)) hτone hτa hτV hsource hrec hy
  have hone : U1 0 = coordinateConnectionLaplacian g Γ a e (fun y => ρ y • 1) 0 +
      V 0 * (ρ 0 • 1) := by
    rw [hrec 0 h0, radialIntegral_zero, hρ0]
    norm_num
  exact trace_second_transport_coefficient τ g Γ a e Ω ρ (V 0) U1 U2
    hU hstar h0 hg ha (hρ.contDiffAt (hU.mem_nhds h0)) hρ0 hg0 hΓ0 ha0 hjet hΩ
    (hτV 0 h0) hU1 htrace hone htwo

end IndexTheory.SpinCIndex
