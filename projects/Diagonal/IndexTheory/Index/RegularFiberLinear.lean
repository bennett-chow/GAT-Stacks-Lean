import IndexTheory.Index.FiniteCokernelSurjectivity
import IndexTheory.Index.SplitSubmersionLevelSet
import Mathlib.Tactic.Linter

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.RegularFiberLinear

variable {X F Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- A surjective Fredholm operator has a bounded linear right inverse. The
Fredholm package supplies the actual closed kernel complement and inverse on
the range; surjectivity identifies that range with the entire target. -/
theorem exists_rightInverse_of_fredholm_surjective (K : X →L[ℝ] Z)
    (hK : K.IsFredholm) (hs : Function.Surjective K) :
    ∃ S : Z →L[ℝ] X, K.comp S = ContinuousLinearMap.id ℝ Z := by
  obtain ⟨p⟩ := hK.nonempty_fredholmPackage
  refine ⟨p.quasiInverse, ?_⟩
  ext z
  exact IndexTheory.Index.fredholmPackage_quasiInverse_on_range K p (hs z)

/-- Correct the second equation inside the literal kernel of the first. All
maps retain their inherited norms and the ordinary maximum product norm. -/
def combinedRightInverse (A : X →L[ℝ] F) (B : X →L[ℝ] Z)
    (R : F →L[ℝ] X) (S : Z →L[ℝ] A.ker) : F × Z →L[ℝ] X :=
  R.comp (ContinuousLinearMap.fst ℝ F Z) +
    A.ker.subtypeL.comp (S.comp (ContinuousLinearMap.snd ℝ F Z -
      (B.comp R).comp (ContinuousLinearMap.fst ℝ F Z)))

@[simp] theorem combinedRightInverse_apply (A : X →L[ℝ] F) (B : X →L[ℝ] Z)
    (R : F →L[ℝ] X) (S : Z →L[ℝ] A.ker) (y : F × Z) :
    combinedRightInverse A B R S y = R y.1 + (S (y.2 - B (R y.1)) : X) := rfl

theorem comp_combinedRightInverse (A : X →L[ℝ] F) (B : X →L[ℝ] Z)
    (R : F →L[ℝ] X) (S : Z →L[ℝ] A.ker)
    (hR : A.comp R = ContinuousLinearMap.id ℝ F)
    (hS : (B.comp A.ker.subtypeL).comp S = ContinuousLinearMap.id ℝ Z) :
    (A.prod B).comp (combinedRightInverse A B R S) = ContinuousLinearMap.id ℝ (F × Z) := by
  apply ContinuousLinearMap.ext
  intro y
  have hA : A (R y.1) = y.1 := congrArg (fun T : F →L[ℝ] F => T y.1) hR
  have hB : B (S (y.2 - B (R y.1))) = y.2 - B (R y.1) :=
    congrArg (fun T : Z →L[ℝ] Z => T (y.2 - B (R y.1))) hS
  apply Prod.ext
  · change A (R y.1 + (S (y.2 - B (R y.1)) : X)) = y.1
    have hz : A (S (y.2 - B (R y.1))) = 0 := (S (y.2 - B (R y.1))).property
    rw [map_add, hz, add_zero, hA]
  · change B (R y.1 + (S (y.2 - B (R y.1)) : X)) = y.2
    rw [map_add, hB]
    abel

/-- The combined kernel is exactly the kernel of the literal restricted map,
with a norm-preserving identification rather than a dimension-only surrogate. -/
def combinedKernelEquiv (A : X →L[ℝ] F) (B : X →L[ℝ] Z) :
    (A.prod B).ker ≃ₗᵢ[ℝ] (B.comp A.ker.subtypeL).ker where
  toFun x := ⟨⟨x.val, congrArg Prod.fst x.property⟩, congrArg Prod.snd x.property⟩
  invFun x := ⟨x.val.val, Prod.ext x.val.property x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- Restricted Fredholm regularity produces finite dimension and the SAME
restricted index for the actual combined kernel. -/
theorem combined_kernel_dimension (A : X →L[ℝ] F) (B : X →L[ℝ] Z)
    (hK : (B.comp A.ker.subtypeL).IsFredholm)
    (hs : Function.Surjective (B.comp A.ker.subtypeL)) :
    FiniteDimensional ℝ (A.prod B).ker ∧
      (Module.finrank ℝ (A.prod B).ker : ℤ) = (B.comp A.ker.subtypeL).toLinearMap.index := by
  let := hK.finite_ker
  let e := combinedKernelEquiv A B
  have hfinite : FiniteDimensional ℝ (A.prod B).ker :=
    FiniteDimensional.of_injective e.toLinearEquiv.toLinearMap e.injective
  refine ⟨hfinite, ?_⟩
  rw [e.toLinearEquiv.finrank_eq]
  exact (LinearMap.index_of_surjective hs).symm

/-- A split first equation and a surjective Fredholm literal restriction of
the second equation produce the bounded right inverse, finite kernel and exact
index dimension required by the combined regular-fiber inverse function theorem.
No right inverse of the restricted operator is assumed. -/
theorem exists_combined_regular_data (A : X →L[ℝ] F) (B : X →L[ℝ] Z)
    (R : F →L[ℝ] X) (hR : A.comp R = ContinuousLinearMap.id ℝ F)
    (hK : (B.comp A.ker.subtypeL).IsFredholm)
    (hs : Function.Surjective (B.comp A.ker.subtypeL)) :
    ∃ T : F × Z →L[ℝ] X,
      (A.prod B).comp T = ContinuousLinearMap.id ℝ (F × Z) ∧
      FiniteDimensional ℝ (A.prod B).ker ∧
      (Module.finrank ℝ (A.prod B).ker : ℤ) = (B.comp A.ker.subtypeL).toLinearMap.index := by
  obtain ⟨S,hS⟩ := exists_rightInverse_of_fredholm_surjective _ hK hs
  exact ⟨combinedRightInverse A B R S,comp_combinedRightInverse A B R S hR hS,
    combined_kernel_dimension A B hK hs⟩

end IndexTheory.Index.RegularFiberLinear
#lint- only unusedArguments simpNF synTaut
