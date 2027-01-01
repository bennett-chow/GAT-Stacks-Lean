import IndexTheory.SpinCIndex.GradedRadialCoefficient

/-!
# The graded coefficient from an actual source and a centre operator

Only the trace of the first source away from the centre and the full operator
at the centre are needed. These lemmas expose that smaller sufficient boundary.
The supplied source, operator and recursions must still be identified with the
original geometric ones; this module does not construct that identification.
In particular, it never assumes the second coefficient's curvature formula.
-/

noncomputable section
open Filter Set DifferentialGeometry.Integral
open scoped Topology

namespace IndexTheory.SpinCIndex

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- Move the same continuous trace through the actual normalized source
integral. Only a scalar source identity, not a full coordinate operator formula,
is needed away from the centre. -/
theorem trace_radial_transport_of_source
    (τ : A →L[ℝ] ℝ) (S : E → A) (Q ρ : E → ℝ) (U1 : E → A)
    {U : Set E} (hstar : StarConvex ℝ 0 U)
    (hρnz : ∀ y ∈ U, ρ y ≠ 0)
    (hsource : ContinuousOn (fun y => (ρ y)⁻¹ • S y) U)
    (htrace : ∀ y ∈ U, τ (S y) = ρ y * Q y)
    (hrec : ∀ y ∈ U, U1 y = ρ y • radialIntegral 0 (fun z => (ρ z)⁻¹ • S z) y)
    {x : E} (hx : x ∈ U) :
    τ (U1 x) = ρ x * radialIntegral 0 Q x := by
  rw [hrec x hx, map_smul, map_radialIntegral τ 0 hstar hsource hx]
  change ρ x * _ = ρ x * _
  congr 1
  unfold radialIntegral
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
  have hy : t • x ∈ U := hstar.smul_mem hx ht'.1 ht'.2
  simp only [pow_zero, map_smul, smul_eq_mul, one_mul]
  rw [htrace _ hy, ← mul_assoc, inv_mul_cancel₀ (hρnz _ hy), one_mul]

/-- The first-source trace, original radial recursion and a centre Laplacian
comparison imply the graded second coefficient. The full off-centre operator
formula is a sufficient way to produce these inputs, but is not required here.
`L0` must be the same geometric centre operator in both source and recursion. -/
theorem trace_second_radial_transport_of_original_source
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : A →L[ℝ] ℝ) (g : ι → ι → E → ℝ) (a : ι → E → A)
    (e : ι → E) (Ω : ι → ι → A) (ρ : E → ℝ) (V : A)
    (S U1 : E → A) (U2 : A) (L0 : (E → A) → A)
    {U : Set E} (hU : IsOpen U) (hstar : StarConvex ℝ 0 U) (h0 : (0 : E) ∈ U)
    (hg : ∀ i j, ContDiffOn ℝ 2 (g i j) U) (ha : ∀ i, ContDiffOn ℝ 2 (a i) U)
    (hρ : ContDiffAt ℝ 2 ρ 0) (hρnz : ∀ y ∈ U, ρ y ≠ 0) (hρ0 : ρ 0 = 1)
    (hg0 : ∀ i j, g i j 0 = if i = j then 1 else 0) (ha0 : ∀ i, a i 0 = 0)
    (hjet : ∀ k i, fderiv ℝ (a i) 0 (e k) = (1 / 2 : ℝ) • Ω k i)
    (hτV : τ V = 0) (hU1 : ContDiffAt ℝ 2 U1 0)
    (hsource : ContinuousOn (fun y => (ρ y)⁻¹ • S y) U)
    (hsourceTrace : ∀ y ∈ U, τ (S y) =
      ρ y * quadraticConnectionSource (traceProductBilinear τ) g a y)
    (hsource0 : S 0 = L0 (fun y => ρ y • 1) + V * (ρ 0 • 1))
    (hL0 : ∀ W : E → A, ContDiffAt ℝ 2 W 0 →
      L0 W = ∑ i, fderiv ℝ (fderiv ℝ W) 0 (e i) (e i))
    (hrec : ∀ y ∈ U, U1 y = ρ y • radialIntegral 0 (fun z => (ρ z)⁻¹ • S z) y)
    (htwo : U2 = (1 / 2 : ℝ) • (L0 U1 + V * U1 0)) :
    τ U2 = (1 / 2 : ℝ) * τ (V * V) +
      (1 / 12 : ℝ) * ∑ k, ∑ i, τ (Ω k i * Ω k i) := by
  have htrace : (fun y => τ (U1 y)) =ᶠ[𝓝 (0 : E)]
      fun y => ρ y * radialIntegral 0
        (quadraticConnectionSource (traceProductBilinear τ) g a) y := by
    filter_upwards [hU.mem_nhds h0] with y hy
    exact trace_radial_transport_of_source τ S _ ρ U1 hstar hρnz hsource
      hsourceTrace hrec hy
  have hone : U1 0 = S 0 := by
    rw [hrec 0 h0, radialIntegral_zero, hρ0]
    norm_num
  have hone' : U1 0 =
      (∑ i, fderiv ℝ (fderiv ℝ ρ) 0 (e i) (e i)) • 1 + V := by
    rw [hone, hsource0, hL0 (fun y => ρ y • 1) (hρ.smul contDiffAt_const), hρ0, one_smul, mul_one]
    simp_rw [fderiv_fderiv_smul_const _ hρ]
    rw [Finset.sum_smul]
  have hpotential : τ (V * U1 0) = τ (V * V) := by
    simp [hone', mul_add, hτV]
  have hessian_eq (X Y : E) : τ (fderiv ℝ (fderiv ℝ U1) 0 X Y) =
      fderiv ℝ (fderiv ℝ (fun y => ρ y * radialIntegral 0
        (quadraticConnectionSource (traceProductBilinear τ) g a) y)) 0 X Y := by
    rw [← fderiv_fderiv_clm_comp τ hU1 X Y, htrace.fderiv.fderiv_eq]
  have hlap : τ (L0 U1) = (1 / 6 : ℝ) * ∑ k, ∑ i, τ (Ω k i * Ω k i) := by
    rw [hL0 U1 hU1, map_sum]
    simp_rw [hessian_eq]
    exact radial_quadraticConnectionSource_laplacian (traceProductBilinear τ)
      g a ρ e Ω hU hstar h0 hg ha hρ hρ0 hg0 ha0 hjet
  rw [htwo, map_smul, map_add, hlap, hpotential]
  simp only [smul_eq_mul]
  ring

end IndexTheory.SpinCIndex
