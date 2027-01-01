import IndexTheory.Tensor.ModelForms
import IndexTheory.Tensor.TopFormTrace
import DifferentialGeometry.Analysis.Integration.RadialIntegralSmoothness

/-! # Radial primitives for smooth top forms in a vector space -/
noncomputable section
open Module Set
open scoped BigOperators
namespace ContinuousAlternatingMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- Exterior differentiation of contraction with a varying vector field. -/
theorem extDeriv_curryLeft_comp_apply
    (A : E [⋀^Fin (n+1)]→L[ℝ] ℝ) {V : E → E} {x : E}
    (hV : DifferentiableAt ℝ V x) (v : Fin (n+1) → E) :
    extDeriv (fun y => A.curryLeft (V y)) x v =
      ∑ i, A (Function.update v i (fderiv ℝ V x (v i))) := by
  have hd : HasFDerivAt (fun y => A.curryLeft (V y))
      (A.curryLeft.comp (fderiv ℝ V x)) x := A.curryLeft.hasFDerivAt.comp x hV.hasFDerivAt
  rw [extDeriv, hd.fderiv, alternatizeUncurryFin_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ContinuousLinearMap.comp_apply,curryLeft_apply_apply,← map_insertNth,
    Fin.insertNth_removeNth]

/-- The derivative of a scalar multiple of radial contraction in top degree. -/
theorem extDeriv_smul_radial [FiniteDimensional ℝ E]
    (hdim : finrank ℝ E = n+1) (A : E [⋀^Fin (n+1)]→L[ℝ] ℝ)
    {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) :
    extDeriv (fun y => f y • A.curryLeft y) x =
      (fderiv ℝ f x x + (n+1 : ℝ) * f x) • A := by
  let b : Basis (Fin (n+1)) ℝ E := (Module.finBasis ℝ E).reindex (finCongr hdim)
  let V := fun y => f y • y
  have hV : DifferentiableAt ℝ V x := hf.smul differentiableAt_id
  have hd : fderiv ℝ V x = f x • ContinuousLinearMap.id ℝ E +
      (fderiv ℝ f x).smulRight x := (hf.hasFDerivAt.smul (hasFDerivAt_id x)).fderiv
  have he : (fun y => f y • A.curryLeft y) = fun y => A.curryLeft (V y) := by
    funext y
    exact (A.curryLeft.map_smul (f y) y).symm
  have hDV (z : E) : fderiv ℝ V x z = fderiv ℝ f x z • x + f x • z := by
    rw [hd]
    simp only [_root_.add_apply,_root_.smul_apply,
      ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,add_comm]
  have hsum : (∑ i, b.coord i (fderiv ℝ V x (b i))) =
      fderiv ℝ f x x + (n+1 : ℝ) * f x := by
    simp only [hDV,_root_.map_add,_root_.map_smul,smul_eq_mul,Finset.sum_add_distrib]
    have hrepr := congrArg (fderiv ℝ f x) (b.sum_repr x)
    simp only [_root_.map_sum,_root_.map_smul,smul_eq_mul] at hrepr
    have hfirst : (∑ i, fderiv ℝ f x (b i) * b.coord i x) = fderiv ℝ f x x := by
      simpa only [Basis.coord_apply,mul_comm] using hrepr
    rw [hfirst]
    simp [Basis.coord_apply]
  rw [he]
  ext v
  rw [extDeriv_curryLeft_comp_apply A hV,
    sum_apply_update_eq_sum_basis_mul A b,hsum]
  rfl

end ContinuousAlternatingMap

namespace DifferentialGeometry.Integral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial integral solves the scalar Euler equation on every open
star-convex neighborhood on which the coefficient is smooth. -/
theorem fderiv_radialIntegral_self_add
    (n : ℕ) {f : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hstar : StarConvex ℝ 0 U) (hf : ContDiffOn ℝ 1 f U) {x : E} (hx : x ∈ U) :
    fderiv ℝ (radialIntegral n f) x x + (n+1 : ℝ) * radialIntegral n f x = f x := by
  have hF := hasFDerivAt_radialIntegral n hU hstar hf hx
  have hF1 : HasFDerivAt (radialIntegral n f)
      (radialIntegral (n+1) (fderiv ℝ f) x) (id (1:ℝ) • x) := by simpa using hF
  have hd := hF1.comp_hasDerivAt (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).smul_const x)
  simp only [one_smul] at hd
  have hrad := hasDerivAt_radialIntegral_smul n hU hstar hf.continuousOn hx
  have he := hd.unique hrad
  rw [hF.fderiv]
  change _ + _ = _
  simp only [smul_eq_mul] at he
  linarith

end DifferentialGeometry.Integral
