import IndexTheory.SpinCIndex.OriginalSourceGradedCoefficient

/-! A smaller boundary for the actual scalar-source comparison. The geometric
orthonormal tangent frame, original source trace and potential remain inputs
to be produced. A moving tangent direction contributes no extra first jet when
the ACTUAL pulled column one-form vanishes at the normal center. The same
source/recursions then give the existing second coefficient formula with
constant diagonal weights, without an inverse-coordinate-metric field. -/

noncomputable section
open Set DifferentialGeometry.Integral
open scoped Topology
namespace IndexTheory.SpinCIndex

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

omit [CompleteSpace A] in
/-- A zero connection value kills the derivative of the moving tangent direction. -/
theorem changing_direction_first_jet
    (a : E → E →L[ℝ] A) (b : E → E) {x : E}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (ha0 : a x = 0) (v : E) :
    fderiv ℝ (fun y => a y (b y)) x v = fderiv ℝ a x v (b x) := by
  rw [fderiv_clm_apply ha hb]
  simp [ha0]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace A] in
/-- Diagonal algebraic weights give exactly the sum of the ordered squares. -/
theorem diagonal_quadratic_source
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : A →L[ℝ] ℝ) (b : ι → E → A) (x : E) :
    quadraticConnectionSource (traceProductBilinear τ)
      (fun i j _ => if i = j then 1 else 0) b x = ∑ i, τ (b i x * b i x) := by
  simp [quadraticConnectionSource, traceProductBilinear_apply, Fintype.sum_prod_type]

/-- Conditional calculus for the SAME source and recursion. Geometric
orthonormality is used when proving `hsourceTrace`, not assumed to follow from
the free direction fields here. The center operator remains the original one. -/
theorem trace_second_transport_of_moving_direction_source
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : A →L[ℝ] ℝ) (a : E → E →L[ℝ] A) (b : ι → E → E)
    (e : ι → E) (Ω : ι → ι → A) (ρ : E → ℝ) (V : A)
    (S U1 : E → A) (U2 : A) (L0 : (E → A) → A)
    {U : Set E} (hU : IsOpen U) (hstar : StarConvex ℝ 0 U) (h0 : (0 : E) ∈ U)
    (ha : ContDiffOn ℝ 2 a U) (hb : ∀ i, ContDiffOn ℝ 2 (b i) U)
    (ha0 : a 0 = 0) (hb0 : ∀ i, b i 0 = e i)
    (hjet : ∀ k i, fderiv ℝ a 0 (e k) (e i) = (1 / 2 : ℝ) • Ω k i)
    (hρ : ContDiffAt ℝ 2 ρ 0) (hρnz : ∀ y ∈ U, ρ y ≠ 0) (hρ0 : ρ 0 = 1)
    (hτV : τ V = 0) (hU1 : ContDiffAt ℝ 2 U1 0)
    (hsource : ContinuousOn (fun y => (ρ y)⁻¹ • S y) U)
    (hsourceTrace : ∀ y ∈ U, τ (S y) =
      ρ y * ∑ i, τ (a y (b i y) * a y (b i y)))
    (hsource0 : S 0 = L0 (fun y => ρ y • 1) + V * (ρ 0 • 1))
    (hL0 : ∀ W : E → A, ContDiffAt ℝ 2 W 0 →
      L0 W = ∑ i, fderiv ℝ (fderiv ℝ W) 0 (e i) (e i))
    (hrec : ∀ y ∈ U, U1 y = ρ y • radialIntegral 0 (fun z => (ρ z)⁻¹ • S z) y)
    (htwo : U2 = (1 / 2 : ℝ) • (L0 U1 + V * U1 0)) :
    τ U2 = (1 / 2 : ℝ) * τ (V * V) +
      (1 / 12 : ℝ) * ∑ k, ∑ i, τ (Ω k i * Ω k i) := by
  apply trace_second_radial_transport_of_original_source τ
    (fun i j _ => if i = j then 1 else 0) (fun i y => a y (b i y))
    e Ω ρ V S U1 U2 L0 hU hstar h0
    (fun _ _ => contDiffOn_const) (fun i => ha.clm_apply (hb i))
    hρ hρnz hρ0 (fun _ _ => rfl) (fun _ => by simp [ha0])
    _ hτV hU1 hsource _ hsource0 hL0 hrec htwo
  · intro k i
    rw [changing_direction_first_jet a (b i)
      ((ha.contDiffAt (hU.mem_nhds h0)).differentiableAt (by norm_num))
      (((hb i).contDiffAt (hU.mem_nhds h0)).differentiableAt (by norm_num)) ha0,
      hb0]
    exact hjet k i
  · intro y hy
    rw [diagonal_quadratic_source]
    exact hsourceTrace y hy

end IndexTheory.SpinCIndex
