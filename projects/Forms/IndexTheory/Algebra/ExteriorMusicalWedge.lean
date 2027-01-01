import IndexTheory.Algebra.ExteriorHodgeContraction

/-! # Musical transport preserves the exterior product in every degree -/
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace exteriorPower
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

private theorem musical_ιMulti_basis {d k : ℕ}
    (e : OrthonormalBasis (Fin d) ℝ V) (I : Fin k → Fin d) :
    musicalEquiv k (ιMulti ℝ k (fun i => e (I i))) =
      ContinuousAlternatingMap.elementaryCovector e.toBasis.cDualBasis I := by
  ext v
  rw [musicalEquiv_ιMulti_apply, ContinuousAlternatingMap.elementaryCovector_apply,
    ← Matrix.det_transpose]
  congr 1
  ext i j
  simp only [Matrix.transpose_apply, Matrix.of_apply, Module.Basis.cDualBasis,
    Module.Basis.map_apply]
  change ⟪e (I i), v j⟫ = e.toBasis.dualBasis (I i) (v j)
  rw [Module.Basis.dualBasis_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply]

omit [FiniteDimensional ℝ V] in
private theorem musical_wedge_ιMulti {k l : ℕ} (u : Fin k → V) (v : Fin l → V) :
    wedge ℝ V k l (ιMulti ℝ k u) (ιMulti ℝ l v) = ιMulti ℝ (k+l) (Fin.append u v) := by
  ext
  exact ExteriorAlgebra.ιMulti_mul_ιMulti u v

/-- Raising or lowering all indices carries the actual covariant exterior
product to the exterior-power product, without a factorial factor. -/
theorem musicalEquiv_wedge {k l : ℕ} (u : ⋀[ℝ]^k V) (v : ⋀[ℝ]^l V) :
    musicalEquiv (k+l) (wedge ℝ V k l u v) =
      ContinuousAlternatingMap.wedgeProduct (musicalEquiv k u) (musicalEquiv l v)
        (ContinuousLinearMap.mul ℝ ℝ) := by
  let e := stdOrthonormalBasis ℝ V
  have hb {a b : ℕ} (I : Fin a → Fin (Module.finrank ℝ V))
      (J : Fin b → Fin (Module.finrank ℝ V)) :
      musicalEquiv (a+b)
        (wedge ℝ V a b (ιMulti ℝ a (fun i => e (I i)))
          (ιMulti ℝ b (fun i => e (J i)))) =
      ContinuousAlternatingMap.wedgeProduct
        (musicalEquiv a (ιMulti ℝ a (fun i => e (I i))))
        (musicalEquiv b (ιMulti ℝ b (fun i => e (J i))))
        (ContinuousLinearMap.mul ℝ ℝ) := by
    rw [musical_wedge_ιMulti]
    have hfun : Fin.append (fun i => e (I i)) (fun i => e (J i)) =
        (fun i => e (Fin.addCases I J i)) := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
    rw [hfun]
    rw [musical_ιMulti_basis e (Fin.addCases I J), musical_ιMulti_basis e I,
      musical_ιMulti_basis e J]
    exact (ContinuousAlternatingMap.elementaryCovector_wedge _ I J).symm
  change musicalEquiv (k+l) (wedge ℝ V k l u v) =
    ContinuousAlternatingMap.wedgeProductL (ContinuousLinearMap.mul ℝ ℝ)
      (musicalEquiv k u) (musicalEquiv l v)
  rw [← (e.toBasis.exteriorPower k).sum_repr u, ← (e.toBasis.exteriorPower l).sum_repr v]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    sum_apply, smul_apply]
  apply Finset.sum_congr rfl
  intro I _
  apply congrArg (((e.toBasis.exteriorPower l).repr v) I • ·)
  apply Finset.sum_congr rfl
  intro J _
  apply congrArg (((e.toBasis.exteriorPower k).repr u) J • ·)
  simp only [exteriorPower.coe_basis, exteriorPower.ιMulti_family]
  simpa only [OrthonormalBasis.coe_toBasis, Function.comp_def,
    ContinuousAlternatingMap.wedge_productL_apply] using
    hb (Set.powersetCard.ofFinEmbEquiv.symm J) (Set.powersetCard.ofFinEmbEquiv.symm I)

end exteriorPower
