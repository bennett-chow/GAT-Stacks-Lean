import IndexTheory.Index.SpinCurvature4
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Trace

/-!
# Hermitian spinor fibers and the two chirality eigenspaces

This is a local model on the existing Euclidean complex four-space. Its
Clifford action comes from the proved matrix representation. The positive and
negative spinors are actual eigenspaces, with explicit rank-two coordinates.
No global spin-c structure, bundle, or square root of a determinant line is
introduced here.
-/

namespace IndexTheory.Index.Spin4

noncomputable section
open scoped Matrix ComplexConjugate

/-- The Hermitian model fiber; the norm is the Euclidean `L²` norm. -/
abbrev SpinorFiber := EuclideanSpace ℂ (Fin 4)

/-- The proved Clifford representation acting by complex-linear endomorphisms. -/
def fiberRepresentation :
    CliffordAlgebra (negativeMetricQuadraticForm (EuclideanSpace ℝ (Fin 4))) →ₐ[ℝ]
      Module.End ℂ SpinorFiber :=
  ((Matrix.toLpLinAlgEquiv 2).toAlgHom.restrictScalars ℝ).comp representation

/-- Clifford multiplication on the actual Hermitian model fiber. -/
def fiberSymbol (v : EuclideanSpace ℝ (Fin 4)) : Module.End ℂ SpinorFiber :=
  fiberRepresentation (cliffordSymbol v)

theorem fiberSymbol_eq (v : EuclideanSpace ℝ (Fin 4)) :
    fiberSymbol v = (symbol v).toEuclideanLin := by
  simp [fiberSymbol, fiberRepresentation, Matrix.toLpLinAlgEquiv]

theorem symbol_conjTranspose (v : EuclideanSpace ℝ (Fin 4)) :
    (symbol v)ᴴ = -symbol v := by
  simp [symbol, symbolComplex, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    clifford_conjTranspose, Finset.sum_neg_distrib]

/-- The real Clifford symbol is skew-adjoint for the actual Hermitian metric. -/
theorem fiberSymbol_adjoint (v : EuclideanSpace ℝ (Fin 4)) :
    (fiberSymbol v).adjoint = -fiberSymbol v := by
  rw [fiberSymbol_eq, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    symbol_conjTranspose, map_neg]

theorem fiberSymbol_sq (v : EuclideanSpace ℝ (Fin 4)) (ψ : SpinorFiber) :
    fiberSymbol v (fiberSymbol v ψ) = (-‖v‖ ^ 2) • ψ := by
  have h := congrArg (fun A => fiberRepresentation A ψ) (cliffordSymbol_sq v)
  simpa [fiberSymbol, map_smul] using h

theorem fiberSymbol_isUnit {v : EuclideanSpace ℝ (Fin 4)} (hv : v ≠ 0) :
    IsUnit (fiberSymbol v) :=
  cliffordSymbol_image_isUnit fiberRepresentation hv

/-- The principal symbol has exactly the Riemannian length scaling. -/
theorem norm_fiberSymbol_sq (v : EuclideanSpace ℝ (Fin 4)) (ψ : SpinorFiber) :
    ‖fiberSymbol v ψ‖ ^ 2 = ‖v‖ ^ 2 * ‖ψ‖ ^ 2 := by
  calc
    _ = Complex.re (inner ℂ (fiberSymbol v ψ) (fiberSymbol v ψ)) :=
      norm_sq_eq_re_inner (𝕜 := ℂ) _
    _ = Complex.re (inner ℂ ψ ((fiberSymbol v).adjoint (fiberSymbol v ψ))) :=
      congrArg Complex.re ((fiberSymbol v).adjoint_inner_right ψ (fiberSymbol v ψ)).symm
    _ = _ := by
      rw [fiberSymbol_adjoint]
      simp only [LinearMap.neg_apply, fiberSymbol_sq, neg_smul, neg_neg]
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right,
        inner_self_eq_norm_sq_to_K]
      simp [← Complex.ofReal_pow]

/-- Chirality on the model fiber. -/
def fiberChirality : Module.End ℂ SpinorFiber := chirality.toEuclideanLin

theorem fiberChirality_adjoint : fiberChirality.adjoint = fiberChirality := by
  rw [fiberChirality, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    chirality_conjTranspose]

theorem fiberChirality_apply (ψ : SpinorFiber) :
    fiberChirality ψ = WithLp.toLp 2 ![ψ 0, -ψ 1, -ψ 2, ψ 3] := by
  ext i
  fin_cases i <;>
    simp [fiberChirality, chirality_eq, Matrix.toLpLin_apply,
      dotProduct, Fin.sum_univ_succ]

theorem fiberChirality_sq (ψ : SpinorFiber) : fiberChirality (fiberChirality ψ) = ψ := by
  ext i
  fin_cases i <;> simp [fiberChirality_apply]

theorem fiberSymbol_chirality_anticomm (v : EuclideanSpace ℝ (Fin 4)) (ψ : SpinorFiber) :
    fiberChirality (fiberSymbol v ψ) = -fiberSymbol v (fiberChirality ψ) := by
  have hm : chirality * symbol v = -(symbol v * chirality) := by
    simp [symbol, symbolComplex, Finset.mul_sum, Finset.sum_mul,
      chirality_anticomm, Finset.sum_neg_distrib]
  have h := congrArg (fun A : SpinMatrix => A.toEuclideanLin ψ) hm
  simpa [fiberChirality, fiberSymbol_eq, Matrix.toLpLin_mul_same] using h

/-- Finite supertrace on actual complex-linear fiber endomorphisms. -/
def fiberSupertrace (A : Module.End ℂ SpinorFiber) : ℂ :=
  LinearMap.trace ℂ SpinorFiber (fiberChirality * A)

theorem fiberSupertrace_matrix (A : SpinMatrix) :
    fiberSupertrace A.toEuclideanLin = supertrace A := by
  change LinearMap.trace ℂ SpinorFiber
    ((chirality.toLpLin 2 2).comp (A.toLpLin 2 2)) = Matrix.trace (chirality * A)
  rw [← Matrix.toLpLin_mul_same, Matrix.toLpLin_eq_toLin]
  exact Matrix.trace_toLin_eq _ _

/-- The positive spinors are the actual `+1` eigenspace. -/
def positiveSpinors : Submodule ℂ SpinorFiber := fiberChirality.eigenspace 1

/-- The negative spinors are the actual `-1` eigenspace. -/
def negativeSpinors : Submodule ℂ SpinorFiber := fiberChirality.eigenspace (-1)

theorem mem_positiveSpinors (ψ : SpinorFiber) :
    ψ ∈ positiveSpinors ↔ ψ 1 = 0 ∧ ψ 2 = 0 := by
  rw [positiveSpinors, Module.End.mem_eigenspace_iff, one_smul]
  constructor
  · intro h
    have h1 := congrArg (fun s : SpinorFiber => s 1) h
    have h2 := congrArg (fun s : SpinorFiber => s 2) h
    simp only [fiberChirality_apply, PiLp.toLp_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.cons_val] at h1 h2
    exact ⟨CharZero.neg_eq_self_iff.mp h1, CharZero.neg_eq_self_iff.mp h2⟩
  · rintro ⟨h1, h2⟩
    ext i
    fin_cases i <;> simp [fiberChirality_apply, h1, h2]

theorem mem_negativeSpinors (ψ : SpinorFiber) :
    ψ ∈ negativeSpinors ↔ ψ 0 = 0 ∧ ψ 3 = 0 := by
  rw [negativeSpinors, Module.End.mem_eigenspace_iff, neg_one_smul]
  constructor
  · intro h
    have h0 := congrArg (fun s : SpinorFiber => s 0) h
    have h3 := congrArg (fun s : SpinorFiber => s 3) h
    simp only [fiberChirality_apply, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val, PiLp.neg_apply] at h0 h3
    exact ⟨CharZero.eq_neg_self_iff.mp h0, CharZero.eq_neg_self_iff.mp h3⟩
  · rintro ⟨h0, h3⟩
    ext i
    fin_cases i <;> simp [fiberChirality_apply, h0, h3]

/-- Inclusion of the two positive-chirality coordinates. -/
def positiveEmbedding : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] SpinorFiber :=
  ( !![1,0; 0,0; 0,0; 0,1] : Matrix (Fin 4) (Fin 2) ℂ).toEuclideanLin

/-- Inclusion of the two negative-chirality coordinates. -/
def negativeEmbedding : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] SpinorFiber :=
  ( !![0,0; 1,0; 0,1; 0,0] : Matrix (Fin 4) (Fin 2) ℂ).toEuclideanLin

/-- Positive-chirality coordinate projection. -/
def positiveProjection : SpinorFiber →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  ( !![1,0,0,0; 0,0,0,1] : Matrix (Fin 2) (Fin 4) ℂ).toEuclideanLin

/-- Negative-chirality coordinate projection. -/
def negativeProjection : SpinorFiber →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  ( !![0,1,0,0; 0,0,1,0] : Matrix (Fin 2) (Fin 4) ℂ).toEuclideanLin

theorem positiveEmbedding_apply (z : EuclideanSpace ℂ (Fin 2)) :
    positiveEmbedding z = WithLp.toLp 2 ![z 0, 0, 0, z 1] := by
  ext i
  fin_cases i <;> simp [positiveEmbedding, Matrix.toLpLin_apply,
    dotProduct, Fin.sum_univ_succ]

theorem negativeEmbedding_apply (z : EuclideanSpace ℂ (Fin 2)) :
    negativeEmbedding z = WithLp.toLp 2 ![0, z 0, z 1, 0] := by
  ext i
  fin_cases i <;> simp [negativeEmbedding, Matrix.toLpLin_apply,
    dotProduct, Fin.sum_univ_succ]

theorem positiveProjection_apply (ψ : SpinorFiber) :
    positiveProjection ψ = WithLp.toLp 2 ![ψ 0, ψ 3] := by
  ext i
  fin_cases i <;> simp [positiveProjection, Matrix.toLpLin_apply,
    dotProduct, Fin.sum_univ_succ]

theorem negativeProjection_apply (ψ : SpinorFiber) :
    negativeProjection ψ = WithLp.toLp 2 ![ψ 1, ψ 2] := by
  ext i
  fin_cases i <;> simp [negativeProjection, Matrix.toLpLin_apply,
    dotProduct, Fin.sum_univ_succ]

/-- Positive spinors are concretely a complex two-dimensional space. -/
def positiveSpinorEquiv : EuclideanSpace ℂ (Fin 2) ≃ₗ[ℂ] positiveSpinors where
  toFun z := ⟨positiveEmbedding z, by simp [mem_positiveSpinors, positiveEmbedding_apply]⟩
  invFun ψ := positiveProjection ψ
  left_inv z := by
    ext i
    fin_cases i <;> simp [positiveEmbedding_apply, positiveProjection_apply]
  right_inv ψ := by
    apply Subtype.ext
    obtain ⟨h1, h2⟩ := (mem_positiveSpinors ψ).mp ψ.property
    ext i
    fin_cases i <;> simp [positiveEmbedding_apply, positiveProjection_apply, h1, h2]
  map_add' z w := Subtype.ext (map_add positiveEmbedding z w)
  map_smul' z w := Subtype.ext (map_smul positiveEmbedding z w)

/-- Negative spinors are concretely a complex two-dimensional space. -/
def negativeSpinorEquiv : EuclideanSpace ℂ (Fin 2) ≃ₗ[ℂ] negativeSpinors where
  toFun z := ⟨negativeEmbedding z, by simp [mem_negativeSpinors, negativeEmbedding_apply]⟩
  invFun ψ := negativeProjection ψ
  left_inv z := by
    ext i
    fin_cases i <;> simp [negativeEmbedding_apply, negativeProjection_apply]
  right_inv ψ := by
    apply Subtype.ext
    obtain ⟨h0, h3⟩ := (mem_negativeSpinors ψ).mp ψ.property
    ext i
    fin_cases i <;> simp [negativeEmbedding_apply, negativeProjection_apply, h0, h3]
  map_add' z w := Subtype.ext (map_add negativeEmbedding z w)
  map_smul' z w := Subtype.ext (map_smul negativeEmbedding z w)

theorem finrank_positiveSpinors : Module.finrank ℂ positiveSpinors = 2 := by
  rw [← positiveSpinorEquiv.finrank_eq]
  simp

theorem finrank_negativeSpinors : Module.finrank ℂ negativeSpinors = 2 := by
  rw [← negativeSpinorEquiv.finrank_eq]
  simp

theorem chirality_decomposition (ψ : SpinorFiber) :
    positiveEmbedding (positiveProjection ψ) +
      negativeEmbedding (negativeProjection ψ) = ψ := by
  ext i
  fin_cases i <;> simp [positiveEmbedding_apply, negativeEmbedding_apply,
    positiveProjection_apply, negativeProjection_apply]

theorem norm_positiveEmbedding (z : EuclideanSpace ℂ (Fin 2)) :
    ‖positiveEmbedding z‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [EuclideanSpace.norm_sq_eq, positiveEmbedding_apply, Fin.sum_univ_succ]

theorem norm_negativeEmbedding (z : EuclideanSpace ℂ (Fin 2)) :
    ‖negativeEmbedding z‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [EuclideanSpace.norm_sq_eq, negativeEmbedding_apply, Fin.sum_univ_succ]

/-- The rank-two positive coordinates preserve the actual Hermitian norm. -/
def positiveSpinorIsometry : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] positiveSpinors :=
  { positiveSpinorEquiv with
    norm_map' := fun z => norm_positiveEmbedding z }

/-- The rank-two negative coordinates preserve the actual Hermitian norm. -/
def negativeSpinorIsometry : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] negativeSpinors :=
  { negativeSpinorEquiv with
    norm_map' := fun z => norm_negativeEmbedding z }

theorem inner_positive_negative (ψ : positiveSpinors) (φ : negativeSpinors) :
    inner ℂ (ψ : SpinorFiber) (φ : SpinorFiber) = 0 := by
  obtain ⟨h1, h2⟩ := (mem_positiveSpinors ψ).mp ψ.property
  obtain ⟨h0, h3⟩ := (mem_negativeSpinors φ).mp φ.property
  simp [PiLp.inner_apply, Fin.sum_univ_succ, h1, h2, h0, h3]

theorem fiberSymbol_mem_negative (v : EuclideanSpace ℝ (Fin 4))
    {ψ : SpinorFiber} (hψ : ψ ∈ positiveSpinors) :
    fiberSymbol v ψ ∈ negativeSpinors := by
  have h := Module.End.mem_eigenspace_iff.mp hψ
  simp only [one_smul] at h
  rw [negativeSpinors, Module.End.mem_eigenspace_iff, neg_one_smul,
    fiberSymbol_chirality_anticomm, h]

theorem fiberSymbol_mem_positive (v : EuclideanSpace ℝ (Fin 4))
    {ψ : SpinorFiber} (hψ : ψ ∈ negativeSpinors) :
    fiberSymbol v ψ ∈ positiveSpinors := by
  have h := Module.End.mem_eigenspace_iff.mp hψ
  simp only [neg_one_smul] at h
  rw [positiveSpinors, Module.End.mem_eigenspace_iff, one_smul,
    fiberSymbol_chirality_anticomm, h, map_neg, neg_neg]

/-- The principal chiral symbol from positive to negative spinors. -/
def chiralSymbolPlus (v : EuclideanSpace ℝ (Fin 4)) :
    positiveSpinors →ₗ[ℂ] negativeSpinors where
  toFun ψ := ⟨fiberSymbol v ψ, fiberSymbol_mem_negative v ψ.property⟩
  map_add' ψ φ := Subtype.ext (map_add (fiberSymbol v) (ψ : SpinorFiber) (φ : SpinorFiber))
  map_smul' a ψ := Subtype.ext (map_smul (fiberSymbol v) a (ψ : SpinorFiber))

/-- The opposite principal chiral symbol. -/
def chiralSymbolMinus (v : EuclideanSpace ℝ (Fin 4)) :
    negativeSpinors →ₗ[ℂ] positiveSpinors where
  toFun ψ := ⟨fiberSymbol v ψ, fiberSymbol_mem_positive v ψ.property⟩
  map_add' ψ φ := Subtype.ext (map_add (fiberSymbol v) (ψ : SpinorFiber) (φ : SpinorFiber))
  map_smul' a ψ := Subtype.ext (map_smul (fiberSymbol v) a (ψ : SpinorFiber))

/-- Chiral ellipticity: a nonzero real covector gives a complex-linear
isomorphism between the two actual chirality eigenspaces. -/
def chiralSymbolEquiv (v : EuclideanSpace ℝ (Fin 4)) (hv : v ≠ 0) :
    positiveSpinors ≃ₗ[ℂ] negativeSpinors where
  toLinearMap := chiralSymbolPlus v
  invFun φ := (-(‖v‖ ^ 2)⁻¹ : ℝ) • chiralSymbolMinus v φ
  left_inv ψ := by
    apply Subtype.ext
    change (-(‖v‖ ^ 2)⁻¹ : ℝ) • fiberSymbol v (fiberSymbol v ψ) = ψ
    rw [fiberSymbol_sq, smul_smul]
    simp [pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)]
  right_inv φ := by
    apply Subtype.ext
    change fiberSymbol v ((-(‖v‖ ^ 2)⁻¹ : ℝ) • fiberSymbol v φ) = φ
    rw [LinearMap.map_smul_of_tower, fiberSymbol_sq, smul_smul]
    simp [pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)]

theorem bivector_conjTranspose (p : Fin 6) : (bivector p)ᴴ = -bivector p := by
  have hne : TwoFormRepresentation4.pairFirst p ≠ TwoFormRepresentation4.pairSecond p := by
    fin_cases p <;> decide
  have h := clifford_anticomm (TwoFormRepresentation4.pairFirst p)
    (TwoFormRepresentation4.pairSecond p)
  rw [ite_eq_right hne] at h
  simp only [bivector, Matrix.conjTranspose_mul, clifford_conjTranspose, neg_mul_neg]
  apply eq_neg_iff_add_eq_zero.mpr
  simpa only [add_comm] using h

theorem twoFormClifford_conjTranspose (F : Fin 6 → ℂ) :
    (twoFormClifford F)ᴴ = -twoFormClifford (fun p => star (F p)) := by
  simp [twoFormClifford, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    bivector_conjTranspose, Finset.sum_neg_distrib]

/-- Real skew connection coefficients lift to skew-Hermitian spin coefficients. -/
theorem spinLift_conjTranspose (v : Fin 6 → ℝ) : (spinLift v)ᴴ = -spinLift v := by
  simp [spinLift, Matrix.conjTranspose_smul, twoFormClifford_conjTranspose]

/-- Imaginary determinant curvature makes its Clifford two-form action Hermitian. -/
theorem twoFormClifford_hermitian (F : Fin 6 → ℂ) (hF : ∀ p, star (F p) = -F p) :
    (twoFormClifford F)ᴴ = twoFormClifford F := by
  rw [twoFormClifford_conjTranspose]
  simp [hF, twoFormClifford, Finset.sum_neg_distrib]

/-- The finite Lichnerowicz potential is Hermitian for a unitary determinant connection. -/
theorem diracPotential_hermitian (s : ℝ) (F : Fin 6 → ℂ)
    (hF : ∀ p, star (F p) = -F p) :
    (diracPotential s F)ᴴ = diracPotential s F := by
  simp [diracPotential, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    twoFormClifford_hermitian F hF]

theorem diracPotential_adjoint (s : ℝ) (F : Fin 6 → ℂ)
    (hF : ∀ p, star (F p) = -F p) :
    ((diracPotential s F).toEuclideanLin).adjoint = (diracPotential s F).toEuclideanLin := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, diracPotential_hermitian s F hF]

end
end IndexTheory.Index.Spin4
