import Continuation.KirbySiebenmannRealProjectiveBundle.Equivalence
import Mathlib.Topology.VectorBundle.Basic

/-! Projective coordinate charts of the prescribed real vector bundle on its genuine fiber lines. -/
noncomputable section
open Bundle Set Topology
open scoped Bundle LinearAlgebra.Projectivization
namespace Smoothability.RealProjectiveBundle
universe u v w
variable {B : Type u} [TopologicalSpace B] (F : Type v) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type w) [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- Use the original vector chart on its actual domain. A preferred point chart supplies
the values outside that domain required by mathlib's partial-equivalence representation. -/
def chartLinearEquiv (i b : B) : E b ≃L[ℝ] F := by
  classical
  exact if h : b ∈ (trivializationAt F E i).baseSet then
    (trivializationAt F E i).continuousLinearEquivAt ℝ b h
  else VectorBundle.continuousLinearEquivAt ℝ F E b

theorem chartLinearEquiv_of_mem (i b : B) (h : b ∈ (trivializationAt F E i).baseSet) :
    chartLinearEquiv F E i b = (trivializationAt F E i).continuousLinearEquivAt ℝ b h := by
  classical
  simp only [chartLinearEquiv, dite_eq_left h]

/-- On the exact projectivizations of the original vector fibers, use the ordinary map
on lines induced by the prescribed vector coordinate equivalence at the same basepoint. -/
def chart (i : B) :
    Pretrivialization (ℙ ℝ F) (π (ℙ ℝ F) (fun b => ℙ ℝ (E b))) where
  toFun z := (z.proj,
    Projectivization.realCongr (chartLinearEquiv F E i z.proj).toLinearEquiv z.snd)
  invFun z := ⟨z.1,
    (Projectivization.realCongr (chartLinearEquiv F E i z.1).toLinearEquiv).symm z.2⟩
  source := (π (ℙ ℝ F) (fun b => ℙ ℝ (E b))) ⁻¹' (trivializationAt F E i).baseSet
  target := (trivializationAt F E i).baseSet ×ˢ univ
  map_source' _ hz := ⟨hz, trivial⟩
  map_target' _ hz := hz.1
  left_inv' z _ := by
    cases z with
    | mk b l => exact congrArg (TotalSpace.mk b) (Equiv.symm_apply_apply _ l)
  right_inv' z _ := Prod.ext rfl (Equiv.apply_symm_apply _ z.2)
  open_target := (trivializationAt F E i).open_baseSet.prod isOpen_univ
  baseSet := (trivializationAt F E i).baseSet
  open_baseSet := (trivializationAt F E i).open_baseSet
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

theorem chart_apply_mk (i b : B) (hb : b ∈ (trivializationAt F E i).baseSet)
    (v : E b) (hv : v ≠ 0) :
    (chart F E i) ⟨b, Projectivization.mk ℝ v hv⟩ = (b, Projectivization.mk ℝ
      ((trivializationAt F E i).continuousLinearEquivAt ℝ b hb v)
      (((trivializationAt F E i).continuousLinearEquivAt ℝ b hb).map_ne_zero_iff.mpr hv)) := by
  change (b, Projectivization.realCongr (chartLinearEquiv F E i b).toLinearEquiv _) = _
  rw [chartLinearEquiv_of_mem F E i b hb]
  rfl

end Smoothability.RealProjectiveBundle
