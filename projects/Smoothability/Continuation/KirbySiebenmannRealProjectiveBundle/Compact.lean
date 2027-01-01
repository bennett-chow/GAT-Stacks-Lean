import Continuation.KirbySiebenmannRealProjectiveBundle.Quotient
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Compactness and separation of the genuine real line fibers. -/
noncomputable section
open Set Topology Metric
open scoped LinearAlgebra.Projectivization RealInnerProductSpace
namespace Projectivization
variable {E : Type*} [NormedAddCommGroup E]

/-- The quotient of nonzero vectors is covered by the actual unit sphere, also in rank zero. -/
theorem surjective_sphere_real_mk [NormedSpace ℝ E] :
    Function.Surjective (fun v : sphere (0 : E) 1 =>
      mk ℝ v.val (ne_of_mem_sphere v.property one_ne_zero)) := by
  intro l
  let v := l.rep
  have hv : v ≠ 0 := l.rep_nonzero
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  let w := ‖v‖⁻¹ • v
  have hw : w ∈ sphere (0 : E) 1 := by
    change dist (‖v‖⁻¹ • v) 0 = 1
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hn]
  refine ⟨⟨w, hw⟩, ?_⟩
  refine Eq.trans ?_ l.mk_rep
  exact (mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨‖v‖⁻¹, rfl⟩

instance instCompactSpaceReal [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    CompactSpace (ℙ ℝ E) := by
  let f (v : sphere (0 : E) 1) : {v : E // v ≠ 0} :=
    ⟨v.val, ne_of_mem_sphere v.property one_ne_zero⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  exact (surjective_sphere_real_mk (E := E)).compactSpace
    (isOpenQuotientMap_real_mk'.continuous.comp hf)

/-- The line is recovered as the range of its original orthogonal projection, and
evaluating that projection on any fixed vector is continuous in the quotient topology. -/
theorem continuous_real_line_projection [InnerProductSpace ℝ E] (x : E) :
    Continuous (fun l : ℙ ℝ E => l.submodule.starProjection x) := by
  apply (isOpenQuotientMap_real_mk' (E := E)).isQuotientMap.continuous_iff.mpr
  change Continuous (fun z : {v : E // v ≠ 0} => (ℝ ∙ z.val).starProjection x)
  simp only [Submodule.starProjection_singleton, RCLike.ofReal_real_eq_id, id_eq]
  exact ((continuous_subtype_val.inner continuous_const).div (continuous_subtype_val.norm.pow 2)
    (fun z => pow_ne_zero 2 (norm_ne_zero_iff.mpr z.property))).smul continuous_subtype_val

instance instT2SpaceReal [InnerProductSpace ℝ E] : T2Space (ℙ ℝ E) := by
  let f (l : ℙ ℝ E) (x : E) := l.submodule.starProjection x
  have hf : Function.Injective f := by
    intro l k h
    apply submodule_injective
    have he : l.submodule.starProjection = k.submodule.starProjection :=
      ContinuousLinearMap.ext (congrFun h)
    rw [← Submodule.range_starProjection l.submodule, ← Submodule.range_starProjection k.submodule,
      he]
  exact T2Space.of_injective_continuous hf
    (continuous_pi fun x => continuous_real_line_projection x)

end Projectivization
