import IndexTheory.SpinCIndex.BilinearSecondJet
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Graded trace of the coordinate connection Laplacian

The differential expression acts on the output of a column with fixed source
fiber. Matrix multiplication is not assumed commutative. The expression must
still be compared with the original geometric connection Laplacian in the same
radial frame; defining it does not supply that geometric comparison.

The intended normed algebra is the complex continuous endomorphisms of the
original spinor fiber, and the real functional is the real part of its complex
supertrace. Vanishing trace hypotheses hold on a neighborhood whenever they
are differentiated. A pointwise vanishing trace is not substituted for them.
-/

noncomputable section
open Filter
open scoped Topology

namespace IndexTheory.SpinCIndex

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A continuous linear functional that vanishes on a germ also vanishes on its
first derivative. The original function must be differentiable. -/
theorem clm_fderiv_of_eventually_zero (T : F →L[ℝ] G) {f : E → F} {x : E}
    (hf : DifferentiableAt ℝ f x) (hz : (fun y => T (f y)) =ᶠ[𝓝 x] fun _ => 0)
    (X : E) : T (fderiv ℝ f x X) = 0 := by
  have hd := (T.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => T (f y)) x = _ at hd
  rw [hz.fderiv_eq, fderiv_fun_const] at hd
  exact (congrArg (fun L : E →L[ℝ] G => L X) hd).symm

/-- A continuous linear map commutes with the actual second derivative of a C²
function. This applies to the real part of the original complex supertrace. -/
theorem fderiv_fderiv_clm_comp (T : F →L[ℝ] G) {f : E → F} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (X Y : E) :
    fderiv ℝ (fderiv ℝ (fun y => T (f y))) x X Y =
      T (fderiv ℝ (fderiv ℝ f) x X Y) := by
  have heq : fderiv ℝ (fun y => T (f y)) =ᶠ[𝓝 x]
      fun y => T.comp (fderiv ℝ f y) := by
    filter_upwards [hf.eventually (by norm_num)] with y hy
    exact (T.hasFDerivAt.comp y (hy.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hd := ((ContinuousLinearMap.compL ℝ E F G T).hasFDerivAt.comp x
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt).fderiv
  change fderiv ℝ (fun y => T.comp (fderiv ℝ f y)) x = _ at hd
  rw [heq.fderiv_eq, hd]
  rfl

/-- The second derivative of a scalar field times a fixed vector retains that
fixed vector, including the identity endomorphism. -/
theorem fderiv_fderiv_smul_const (v : F) {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (X Y : E) :
    fderiv ℝ (fderiv ℝ (fun y => f y • v)) x X Y =
      (fderiv ℝ (fderiv ℝ f) x X Y) • v := by
  exact fderiv_fderiv_clm_comp ((ContinuousLinearMap.id ℝ ℝ).smulRight v) hf X Y

section Coordinate

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  {ι : Type*} [Fintype ι]

/-- The coordinate expression for a connection Laplacian on a column, with fixed
coordinate vectors. It includes the connection derivatives and Christoffel
correction. Its equality to the original bundle operator is a separate claim. -/
def coordinateConnectionLaplacian
    (g : ι → ι → E → ℝ) (Γ : ι → ι → ι → E → ℝ)
    (a : ι → E → A) (e : ι → E) (U : E → A) (x : E) : A :=
  ∑ i, ∑ j, g i j x •
    (fderiv ℝ (fderiv ℝ U) x (e i) (e j) +
      fderiv ℝ (a j) x (e i) * U x +
      a j x * fderiv ℝ U x (e i) + a i x * fderiv ℝ U x (e j) +
      (a i x * a j x) * U x -
      ∑ k, Γ i j k x • (fderiv ℝ U x (e k) + a k x * U x))

/-- If the graded traces of the identity and connection fields vanish, the
trace of the Laplacian of a scalar identity field retains exactly the quadratic
connection source. No normal-centre conditions or curvature formula are assumed. -/
theorem trace_coordinateConnectionLaplacian_scalar
    (τ : A →L[ℝ] ℝ) (g : ι → ι → E → ℝ) (Γ : ι → ι → ι → E → ℝ)
    (a : ι → E → A) (e : ι → E) {ρ : E → ℝ} {x : E}
    (hρ : ContDiffAt ℝ 2 ρ x) (ha : ∀ i, DifferentiableAt ℝ (a i) x)
    (hτone : τ 1 = 0) (hτa : ∀ i, (fun y => τ (a i y)) =ᶠ[𝓝 x] fun _ => 0) :
    τ (coordinateConnectionLaplacian g Γ a e (fun y => ρ y • 1) x) =
      ρ x * ∑ i, ∑ j, g i j x * τ (a i x * a j x) := by
  have hτpoint (i) : τ (a i x) = 0 := (hτa i).eq_of_nhds
  have hτdiff (i) (X : E) : τ (fderiv ℝ (a i) x X) = 0 :=
    clm_fderiv_of_eventually_zero τ (ha i) (hτa i) X
  simp only [coordinateConnectionLaplacian, fderiv_smul_const
    (hρ.differentiableAt (by norm_num)), ContinuousLinearMap.smulRight_apply,
    fderiv_fderiv_smul_const _ hρ, mul_smul_comm, mul_one,
    map_sum, map_smul, map_add, map_sub, hτone, hτpoint, hτdiff, smul_eq_mul,
    mul_zero, add_zero, zero_add, Finset.sum_const_zero, sub_zero]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Normal-centre metric and Christoffel values, vanishing connection values,
and vanishing connection divergence reduce the expression to the ordinary
coordinate Laplacian on the same supplied field. -/
theorem coordinateConnectionLaplacian_center [DecidableEq ι]
    (g : ι → ι → E → ℝ) (Γ : ι → ι → ι → E → ℝ)
    (a : ι → E → A) (e : ι → E) (U : E → A) {x : E}
    (hg : ∀ i j, g i j x = if i = j then 1 else 0)
    (hΓ : ∀ i j k, Γ i j k x = 0) (ha : ∀ i, a i x = 0)
    (hdiv : ∑ i, fderiv ℝ (a i) x (e i) = 0) :
    coordinateConnectionLaplacian g Γ a e U x =
      ∑ i, fderiv ℝ (fderiv ℝ U) x (e i) (e i) := by
  simp [coordinateConnectionLaplacian, hg, hΓ, ha, ite_smul,
    Finset.sum_add_distrib, ← Finset.sum_mul, hdiv]

/-- At a normal radial centre, the Laplacian of a scalar identity field is a
scalar identity. Its scalar value need not be evaluated as curvature. -/
theorem coordinateConnectionLaplacian_scalar_center [DecidableEq ι]
    (g : ι → ι → E → ℝ) (Γ : ι → ι → ι → E → ℝ)
    (a : ι → E → A) (e : ι → E) {ρ : E → ℝ} {x : E}
    (hρ : ContDiffAt ℝ 2 ρ x)
    (hg : ∀ i j, g i j x = if i = j then 1 else 0)
    (hΓ : ∀ i j k, Γ i j k x = 0) (ha : ∀ i, a i x = 0)
    (hdiv : ∑ i, fderiv ℝ (a i) x (e i) = 0) :
    coordinateConnectionLaplacian g Γ a e (fun y => ρ y • 1) x =
      (∑ i, fderiv ℝ (fderiv ℝ ρ) x (e i) (e i)) • (1 : A) := by
  rw [coordinateConnectionLaplacian_center g Γ a e _ hg hΓ ha hdiv]
  simp_rw [fderiv_fderiv_smul_const _ hρ]
  rw [Finset.sum_smul]

/-- The actual normalized first transport source loses its scalar, linear
connection, and trace-free potential terms. Only the quadratic connection
source remains, with the original ordered products. -/
theorem trace_normalized_first_transport_source
    (τ : A →L[ℝ] ℝ) (g : ι → ι → E → ℝ) (Γ : ι → ι → ι → E → ℝ)
    (a : ι → E → A) (e : ι → E) (V : A) {ρ : E → ℝ} {x : E}
    (hρ : ContDiffAt ℝ 2 ρ x) (hρ0 : ρ x ≠ 0)
    (ha : ∀ i, DifferentiableAt ℝ (a i) x) (hτone : τ 1 = 0)
    (hτa : ∀ i, (fun y => τ (a i y)) =ᶠ[𝓝 x] fun _ => 0) (hτV : τ V = 0) :
    τ ((ρ x)⁻¹ • (coordinateConnectionLaplacian g Γ a e (fun y => ρ y • 1) x +
      V * (ρ x • 1))) = ∑ i, ∑ j, g i j x * τ (a i x * a j x) := by
  rw [map_smul, map_add,
    trace_coordinateConnectionLaplacian_scalar τ g Γ a e hρ ha hτone hτa]
  simp only [mul_smul_comm, mul_one, map_smul, hτV, smul_eq_mul, mul_zero, add_zero]
  rw [← mul_assoc, inv_mul_cancel₀ hρ0, one_mul]

/-- C² column regularity and C¹ connection coefficients make the actual
coordinate expression continuous on an open domain. No derivative is treated
as continuous without its regularity hypothesis. -/
theorem continuousOn_coordinateConnectionLaplacian
    (g : ι → ι → E → ℝ) (Γ : ι → ι → ι → E → ℝ)
    (a : ι → E → A) (e : ι → E) (U : E → A) {W : Set E}
    (hW : IsOpen W) (hg : ∀ i j, ContinuousOn (g i j) W)
    (hΓ : ∀ i j k, ContinuousOn (Γ i j k) W)
    (ha : ∀ i, ContDiffOn ℝ 1 (a i) W) (hU : ContDiffOn ℝ 2 U W) :
    ContinuousOn (coordinateConnectionLaplacian g Γ a e U) W := by
  have hD : ContDiffOn ℝ 1 (fderiv ℝ U) W := hU.fderiv_of_isOpen hW (by norm_num)
  have hD2 := hD.continuousOn_fderiv_of_isOpen hW (by norm_num)
  have hDa (i) := (ha i).continuousOn_fderiv_of_isOpen hW (by norm_num)
  unfold coordinateConnectionLaplacian
  apply continuousOn_finsetSum
  intro i _
  apply continuousOn_finsetSum
  intro j _
  apply (hg i j).smul
  apply ContinuousOn.sub
  · exact (((((hD2.clm_apply continuousOn_const).clm_apply continuousOn_const).add
      ((hDa j).clm_apply continuousOn_const |>.mul hU.continuousOn)).add
      ((ha j).continuousOn.mul (hD.continuousOn.clm_apply continuousOn_const))).add
      ((ha i).continuousOn.mul (hD.continuousOn.clm_apply continuousOn_const))).add
      (((ha i).continuousOn.mul (ha j).continuousOn).mul hU.continuousOn)
  · apply continuousOn_finsetSum
    intro k _
    exact (hΓ i j k).smul ((hD.continuousOn.clm_apply continuousOn_const).add
      ((ha k).continuousOn.mul hU.continuousOn))

/-- The normalized first transport source is continuous under its displayed
coordinate regularity. This justifies taking its radial integral. -/
theorem continuousOn_normalized_first_transport_source
    (g : ι → ι → E → ℝ) (Γ : ι → ι → ι → E → ℝ)
    (a : ι → E → A) (e : ι → E) (V : E → A) (ρ : E → ℝ) {W : Set E}
    (hW : IsOpen W) (hg : ∀ i j, ContinuousOn (g i j) W)
    (hΓ : ∀ i j k, ContinuousOn (Γ i j k) W)
    (ha : ∀ i, ContDiffOn ℝ 1 (a i) W) (hρ : ContDiffOn ℝ 2 ρ W)
    (hρnz : ∀ x ∈ W, ρ x ≠ 0) (hV : ContinuousOn V W) :
    ContinuousOn (fun x => (ρ x)⁻¹ •
      (coordinateConnectionLaplacian g Γ a e (fun y => ρ y • 1) x +
        V x * (ρ x • 1))) W := by
  exact (hρ.continuousOn.inv₀ hρnz).smul
    ((continuousOn_coordinateConnectionLaplacian g Γ a e (fun y => ρ y • 1)
      hW hg hΓ ha (hρ.smul contDiffOn_const)).add
      (hV.mul (hρ.continuousOn.smul continuousOn_const)))

end Coordinate

end IndexTheory.SpinCIndex
