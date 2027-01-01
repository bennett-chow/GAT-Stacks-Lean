import Mathlib.Topology.VectorBundle.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Algebra.Algebra.RestrictScalars
noncomputable section
set_option Elab.async false
open Bundle Set
namespace IndexTheory.Index.RealComplexBundleRestrict
variable {B : Type*} [TopologicalSpace B] (V : B → Type*)
  [∀ b, AddCommMonoid (V b)] [∀ b, Module ℂ (V b)]
  [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace ℂ V)]
  [FiberBundle ℂ V] [VectorBundle ℂ ℂ V]
local instance realModule (b : B) : Module ℝ (V b) := Module.restrictScalars ℝ ℂ (V b)
local instance realTower (b : B) : IsScalarTower ℝ ℂ (V b) := IsScalarTower.restrictScalars ℝ ℂ (V b)
local instance realLinear (e : Trivialization ℂ (π ℂ V)) [e.IsLinear ℂ] : e.IsLinear ℝ where
  linear _b hb := (((e.linear ℂ hb).mk' _).restrictScalars ℝ).isLinear

theorem actual_coord_change (e e' : Trivialization ℂ (π ℂ V))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e'] {b : B}
    (hb : b ∈ e.baseSet ∩ e'.baseSet) :
    (e.coordChangeL ℝ e' b : ℂ →L[ℝ] ℂ) =
      (e.coordChangeL ℂ e' b : ℂ →L[ℂ] ℂ).restrictScalars ℝ := by
  ext a
  change e.coordChangeL ℝ e' b a = e.coordChangeL ℂ e' b a
  rw [Trivialization.coordChangeL_apply e e' hb, Trivialization.coordChangeL_apply e e' hb]

theorem realVectorBundle : VectorBundle ℝ ℂ V where
  trivialization_linear' e _ := realLinear V e
  continuousOn_coordChange' e e' _ _ := by
    apply ((ContinuousLinearMap.continuous_restrictScalars ℝ).comp_continuousOn
      (continuousOn_coordChange ℂ e e')).congr
    intro b hb
    exact actual_coord_change V e e' hb
end IndexTheory.Index.RealComplexBundleRestrict
#lint- only unusedArguments simpNF synTaut
