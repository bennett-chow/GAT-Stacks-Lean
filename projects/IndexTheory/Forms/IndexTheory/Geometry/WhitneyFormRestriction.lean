import IndexTheory.Geometry.WhitneyFormFibre4
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! # Smooth four-dimensional forms restricted to compact sets in Whitney coordinates -/
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff BoundedContinuousFunction

namespace IndexTheory.Whitney.Data

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (W : Whitney.Data E M) (K : Set M) [CompactSpace K]

local notation "FormsM" => DifferentialForm 𝓘(ℝ, E) M 0 × DifferentialForm 𝓘(ℝ, E) M 1 ×
  DifferentialForm 𝓘(ℝ, E) M 2 × DifferentialForm 𝓘(ℝ, E) M 3 × DifferentialForm 𝓘(ℝ, E) M 4

/-- Restriction of a smooth form tuple to a compact set, in the Whitney fibre. -/
def formRestriction4 : FormsM →ₗ[ℝ] (K →ᵇ Whitney.FormFibre4 W.n) where
  toFun Φ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => (W.formVec 0 Φ.1 x, W.formVec 1 Φ.2.1 x, W.formVec 2 Φ.2.2.1 x,
      W.formVec 3 Φ.2.2.2.1 x, W.formVec 4 Φ.2.2.2.2 x),
      ((W.continuous_formVec 0 Φ.1).prodMk ((W.continuous_formVec 1 Φ.2.1).prodMk
        ((W.continuous_formVec 2 Φ.2.2.1).prodMk ((W.continuous_formVec 3 Φ.2.2.2.1).prodMk
          (W.continuous_formVec 4 Φ.2.2.2.2))))).comp continuous_subtype_val⟩
  map_add' := by
    intro Φ Ψ
    apply BoundedContinuousFunction.ext
    intro x
    change (W.formVec 0 (Φ + Ψ).1 x, W.formVec 1 (Φ + Ψ).2.1 x,
      W.formVec 2 (Φ + Ψ).2.2.1 x, W.formVec 3 (Φ + Ψ).2.2.2.1 x,
      W.formVec 4 (Φ + Ψ).2.2.2.2 x) = _
    simp only [Whitney.Data.formVec, Prod.fst_add, Prod.snd_add, DifferentialForm.add_apply]
    rfl
  map_smul' := by
    intro r Φ
    apply BoundedContinuousFunction.ext
    intro x
    change (W.formVec 0 (r • Φ).1 x, W.formVec 1 (r • Φ).2.1 x,
      W.formVec 2 (r • Φ).2.2.1 x, W.formVec 3 (r • Φ).2.2.2.1 x,
      W.formVec 4 (r • Φ).2.2.2.2 x) = _
    simp only [Whitney.Data.formVec, Prod.smul_fst, Prod.smul_snd, DifferentialForm.smul_apply]
    rfl

@[simp] theorem formRestriction4_apply (Φ : FormsM) (x : K) :
    W.formRestriction4 K Φ x = (W.formVec 0 Φ.1 x, W.formVec 1 Φ.2.1 x,
      W.formVec 2 Φ.2.2.1 x, W.formVec 3 Φ.2.2.2.1 x, W.formVec 4 Φ.2.2.2.2 x) := rfl

end IndexTheory.Whitney.Data
