import DifferentialGeometry.Tensor.Exterior.Defs
import Mathlib.Analysis.Normed.Module.Alternating.Curry

/-!
# Smooth interior product

Insert a smooth vector field in the first slot of a smooth differential form.
Smoothness is produced by the existing smooth bundle currying theorem followed
by smooth evaluation of a continuous linear-map section.
-/

open Bundle Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace IndexTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Insertion in the first slot, with the output's smoothness proved from the
smooth vector field and smooth form. -/
def interiorProduct {n : ℕ}
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (α : DifferentialGeometry.DifferentialForm I M (n + 1)) :
    DifferentialGeometry.DifferentialForm I M n :=
  ⟨fun x => (α x).curryLeft (X x), by
    apply contMDiffOn_univ.mp
    exact (ContinuousAlternatingMap.contMDiffOn_curryLeft (I := I)
      (F := E) (V := TangentSpace I) (fun x => α x) α.contMDiff.contMDiffOn).clm_bundle_apply
        X.contMDiff.contMDiffOn⟩

theorem interiorProduct_apply {n : ℕ}
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (α : DifferentialGeometry.DifferentialForm I M (n + 1)) (x : M) :
    interiorProduct X α x = (α x).curryLeft (X x) := rfl

theorem interiorProduct_apply_vectors {n : ℕ}
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (α : DifferentialGeometry.DifferentialForm I M (n + 1)) (x : M)
    (v : Fin n → TangentSpace I x) :
    interiorProduct X α x v = α x (Matrix.vecCons (X x) v) := rfl

end IndexTheory
