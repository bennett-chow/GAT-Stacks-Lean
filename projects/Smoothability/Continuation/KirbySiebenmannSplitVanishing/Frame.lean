import Smoothability.Topology.OrthonormalFrameChart
import Continuation.KirbySiebenmannFiniteLinearPL.Signs

/-! Local orthonormal bases adapted to the same ordered lines differ by genuine signed changes. -/
noncomputable section
open CategoryTheory Bundle TopologicalSpace Set
namespace Smoothability
variable {B F ι J : Type} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  [IsContinuousRiemannianBundle F E] [Fintype J]
  (U : ι → Opens B) (v : ∀ i, (x : U i) → OrthonormalBasis J ℝ (E x.val))
  (hv : ∀ i k, Continuous (fun x : U i => TotalSpace.mk' F x.val (v i x k)))
  (m : F ≃L[ℝ] (J → ℝ))

private theorem unit_eq_or_neg_of_line {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x y : G} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : x ∈ Submodule.span ℝ {y}) :
    x = y ∨ x = -y := by
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp h
  rw [norm_smul, hy, mul_one, Real.norm_eq_abs] at hx
  rcases (abs_eq (zero_le_one : (0 : ℝ) ≤ 1)).mp hx with h | h
  · exact Or.inl (h ▸ one_smul ℝ y)
  · exact Or.inr (h ▸ neg_one_smul ℝ y)

private theorem frame_coordinate (i : ι) (x : B) (hx : x ∈ U i) (k : J) :
    (orthonormalFrameTrivialization (U i) (v i) (hv i) m).continuousLinearEquivAt ℝ x hx
        (v i ⟨x, hx⟩ k) = Module.Basis.ofEquivFun m.toLinearEquiv k := by
  classical
  apply m.injective
  have h := LinearEquiv.congr_fun
    (orthonormalFrameTrivialization_model_coordinates (U i) (v i) (hv i) m x hx) (v i ⟨x, hx⟩ k)
  refine h.trans ?_
  let q := Module.Basis.ofEquivFun m.toLinearEquiv
  have hm : q.equivFun = m.toLinearEquiv := Module.Basis.equivFun_ofEquivFun _
  change (v i ⟨x, hx⟩).toBasis.equivFun ((v i ⟨x, hx⟩).toBasis k) = m.toLinearEquiv (q k)
  rw [← hm]
  exact funext fun j => ((v i ⟨x, hx⟩).toBasis.equivFun_self k j).trans (q.equivFun_self k j).symm

/-- Unit vectors spanning the same ordered line on each overlap imply that the actual
transition in the original total space acts by independent signs on the fixed model basis. -/
theorem orthonormalFrame_coordChange_basis_signs
    (hl : ∀ i j (x : B) (hi : x ∈ U i) (hj : x ∈ U j) k,
      v i ⟨x, hi⟩ k ∈ Submodule.span ℝ {v j ⟨x, hj⟩ k})
    (i j : ι) (x : B) (hi : x ∈ U i) (hj : x ∈ U j) (k : J) :
    let a := orthonormalFrameTrivialization (U i) (v i) (hv i) m
    let b := orthonormalFrameTrivialization (U j) (v j) (hv j) m
    let w := Module.Basis.ofEquivFun m.toLinearEquiv k
    a.coordChangeL ℝ b x w = w ∨ a.coordChangeL ℝ b x w = -w := by
  let a := orthonormalFrameTrivialization (U i) (v i) (hv i) m
  let b := orthonormalFrameTrivialization (U j) (v j) (hv j) m
  let w := Module.Basis.ofEquivFun m.toLinearEquiv k
  let f := a.continuousLinearEquivAt ℝ x hi
  let g := b.continuousLinearEquivAt ℝ x hj
  have hf : f (v i ⟨x, hi⟩ k) = w := frame_coordinate U v hv m i x hi k
  have hg : g (v j ⟨x, hj⟩ k) = w := frame_coordinate U v hv m j x hj k
  have he : a.coordChangeL ℝ b x w = g (v i ⟨x, hi⟩ k) := by
    rw [a.coordChangeL_apply' (R := ℝ) b ⟨hi, hj⟩,
      a.symm_apply_eq_mk_continuousLinearEquivAt_symm (R := ℝ) x hi,
      b.apply_eq_prod_continuousLinearEquivAt ℝ x hj]
    exact congrArg g (f.symm_apply_eq.mpr hf.symm)
  have h := unit_eq_or_neg_of_line ((v i ⟨x, hi⟩).orthonormal.norm_eq_one k)
    ((v j ⟨x, hj⟩).orthonormal.norm_eq_one k) (hl i j x hi hj k)
  change a.coordChangeL ℝ b x w = w ∨ a.coordChangeL ℝ b x w = -w
  rw [he]
  rcases h with h | h
  · exact Or.inl ((congrArg g h).trans hg)
  · exact Or.inr ((congrArg g h).trans ((map_neg g _).trans (congrArg Neg.neg hg)))

end Smoothability
