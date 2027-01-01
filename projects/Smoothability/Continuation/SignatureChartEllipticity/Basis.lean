import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.PDE.EnergyForm.Sobolev

/-! Changing chart-basis directional derivatives to Euclidean energy-form coordinates. -/
noncomputable section

open Matrix MeasureTheory TopologicalSpace TauCeti
open scoped InnerProductSpace Matrix Distributions

namespace TauCeti.PDE

variable {ι κ : Type*} [Fintype ι]

/-- The row indexed by i consists of the standard Euclidean coordinates of the i-th
basis vector. These rows act on a Euclidean gradient by taking directional derivatives. -/
def basisDirectionMatrix (b : Module.Basis κ ℝ (EuclideanSpace ℝ ι)) : Matrix κ ι ℝ :=
  fun i j => b i j

theorem basisDirectionMatrix_mulVec_apply (b : Module.Basis κ ℝ (EuclideanSpace ℝ ι))
    (v : EuclideanSpace ℝ ι) (i : κ) :
    (basisDirectionMatrix b *ᵥ (v : ι → ℝ)) i = innerSL ℝ v (b i) := by
  simp only [basisDirectionMatrix, Matrix.mulVec, dotProduct, innerSL_apply_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]

/-- A Euclidean gradient is determined by its directional values on a basis. -/
theorem basisDirectionMatrix_mulVec_injective (b : Module.Basis κ ℝ (EuclideanSpace ℝ ι)) :
    Function.Injective (basisDirectionMatrix b).mulVec := by
  intro v w h
  let V : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  let W : EuclideanSpace ℝ ι := WithLp.toLp 2 w
  have he : (innerSL ℝ V).toLinearMap = (innerSL ℝ W).toLinearMap := by
    apply b.ext
    intro i
    exact (basisDirectionMatrix_mulVec_apply b V i).symm.trans
      ((congrFun h i).trans (basisDirectionMatrix_mulVec_apply b W i))
  exact (WithLp.toLp_injective 2) (ext_inner_right ℝ fun z =>
    show inner ℝ V z = inner ℝ W z from DFunLike.congr_fun he z)

variable [Fintype κ]

/-- Coefficients indexed by basis directions in the standard Euclidean energy coordinates. -/
def basisEnergyMatrix (b : Module.Basis κ ℝ (EuclideanSpace ℝ ι)) (A : Matrix κ κ ℝ) :
    Matrix ι ι ℝ :=
  (basisDirectionMatrix b)ᴴ * A * basisDirectionMatrix b

omit [Fintype ι] in
theorem basisEnergyMatrix_posDef [Finite ι] (b : Module.Basis κ ℝ (EuclideanSpace ℝ ι))
    {A : Matrix κ κ ℝ} (hA : A.PosDef) : (basisEnergyMatrix b A).PosDef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  exact hA.conjTranspose_mul_mul_same (basisDirectionMatrix_mulVec_injective b)

/-- The bilinear form in the transformed coordinates evaluates both input gradients
in the actual basis, in the original row and column order. -/
theorem matrixBilinearForm_basisEnergyMatrix (b : Module.Basis κ ℝ (EuclideanSpace ℝ ι))
    (A : Matrix κ κ ℝ) (v w : EuclideanSpace ℝ ι) :
    matrixBilinearForm (basisEnergyMatrix b A) v w =
      (fun i => innerSL ℝ v (b i)) ⬝ᵥ (A *ᵥ fun j => innerSL ℝ w (b j)) := by
  let C := basisDirectionMatrix b
  have hv : C *ᵥ (v : ι → ℝ) = (fun i => innerSL ℝ v (b i)) :=
    funext (basisDirectionMatrix_mulVec_apply b v)
  have hw : C *ᵥ (w : ι → ℝ) = (fun i => innerSL ℝ w (b i)) :=
    funext (basisDirectionMatrix_mulVec_apply b w)
  rw [← hv, ← hw, matrixBilinearForm_apply]
  change (v : ι → ℝ) ⬝ᵥ ((Cᴴ * A * C) *ᵥ (w : ι → ℝ)) = _
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec, dotProduct_comm]

/-- Testing the actual Euclidean Sobolev energy against a compact scalar probe recovers
the sum of the basis-direction test flux times the corresponding genuine weak derivative.
Symmetry on the integration domain exchanges the test and solution slots. -/
theorem energyFormH1_basisEnergyMatrix_test
    (b : Module.Basis κ ℝ (EuclideanSpace ℝ ι))
    {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ ι)} (A : EuclideanSpace ℝ ι → Matrix κ κ ℝ)
    (hA : ∀ x ∈ Ω, (A x).IsSymm) (u : W1p μ Ω 2) (φ : 𝓓(Ω, ℝ))
    {D : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] ℝ}
    (hD : HasWeakFDerivOn μ Ω (W1p.value u) D) :
    energyFormH1 (fun x => basisEnergyMatrix b (A x)) 0 0 u (W1p.ofTestFunctionₗ μ Ω 2 φ) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ ι)), ∑ i,
        (∑ j, A x i j * fderiv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x (b j)) * D x (b i) ∂μ := by
  rw [energyFormH1_zero_zero_eq_setIntegral]
  apply integral_congr_ae
  filter_upwards [gradientTestFunctionLp_apply_ae (mu := μ) 2 φ,
    (W1p.hasWeakFDerivOn u).ae_eq hD,
    ae_restrict_mem (μ := μ) Ω.isOpen.measurableSet] with x hφ hu hx
  rw [W1p.gradient_ofTestFunctionₗ, hφ, matrixBilinearForm_basisEnergyMatrix]
  let T := fun i => innerSL ℝ (gradient (φ : EuclideanSpace ℝ ι → ℝ) x) (b i)
  let S := fun i => innerSL ℝ (W1p.gradient u x) (b i)
  change T ⬝ᵥ ((A x) *ᵥ S) = _
  calc
    _ = T ⬝ᵥ ((A x)ᵀ *ᵥ S) := by rw [(hA x hx).eq]
    _ = S ⬝ᵥ ((A x) *ᵥ T) := Matrix.dotProduct_transpose_mulVec _ _ _
    _ = _ := by
      change (∑ i, S i * (∑ j, A x i j * T j)) = _
      apply Finset.sum_congr rfl
      intro i _
      have hSi : S i = D x (b i) := DFunLike.congr_fun hu (b i)
      simp only [hSi, T, innerSL_apply_apply, inner_gradient_left]
      exact mul_comm _ _

end TauCeti.PDE
