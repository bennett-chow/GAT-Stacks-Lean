import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.AngularGauge.Mass

/-! Assemble the finitely many real body observations into the angular and radial first jet. -/
noncomputable section
open Set Metric Function
namespace DifferentialGeometry.FourManifold
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

def angularScalarProjection {n : ℕ} (i : Option (Fin n)) : (ℝ × Euc n) →L[ℝ] ℝ :=
  match i with
  | none => ContinuousLinearMap.fst ℝ ℝ (Euc n)
  | some j => (EuclideanSpace.proj j).comp (ContinuousLinearMap.snd ℝ ℝ (Euc n))

theorem norm_le_of_angular_projections {n : ℕ} (z : ℝ × Euc n) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i, |angularScalarProjection i z| ≤ B) : ‖z‖ ≤ (n + 1 : ℝ) * B := by
  have hh : ∀ i : Fin n, |z.2 i| ≤ B := fun i => h (some i)
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have he := b.toBasis.sum_repr z.2
  have hz : ‖z.2‖ ≤ (n:ℝ)*B := calc
    _ = ‖∑ i, z.2 i • b i‖ := (congrArg norm he).symm
    _ ≤ ∑ i, ‖z.2 i • b i‖ := norm_sum_le ..
    _ ≤ ∑ _i : Fin n, B := Finset.sum_le_sum fun i _ => by
      simpa only [norm_smul,b.orthonormal.norm_eq_one,mul_one,Real.norm_eq_abs] using hh i
    _ = _ := by simp
  rw [Prod.norm_def]
  refine max_le ?_ (by linarith)
  have hp : |z.1| ≤ B := h none
  rw [Real.norm_eq_abs]
  nlinarith [mul_nonneg (Nat.cast_nonneg n (α := ℝ)) hB]

theorem norm_derivative_le_of_angular_projections {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} {f : E → ℝ × Euc n} {x : E} (hf : DifferentiableAt ℝ f x)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ i : Option (Fin n),
      ‖fderiv ℝ (angularScalarProjection i ∘ f) x‖ ≤ B) :
    ‖fderiv ℝ f x‖ ≤ (n + 1 : ℝ) * B := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply (norm_le_of_angular_projections _ (mul_nonneg hB (norm_nonneg v)) ?_).trans_eq (by ring)
  intro i
  let P := angularScalarProjection i
  have hd : fderiv ℝ (P ∘ f) x = P.comp (fderiv ℝ f x) :=
    (P.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  have h₁ := (fderiv ℝ (P ∘ f) x).le_opNorm v
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right (h i) (norm_nonneg v))
  rw [hd] at h₂
  exact h₂

end DifferentialGeometry.FourManifold
