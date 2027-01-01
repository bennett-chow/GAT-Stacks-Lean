/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.ScalarLowerBound

/-!
# Preservation of an initial scalar lower bound

The sharp Riccati comparison implies preservation of any initial scalar
lower bound on the actual closed Ricci-flow slab, for either sign of the
bound. No nonemptiness assumption is needed for this pointwise conclusion.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- An initial scalar lower bound persists on the entire closed slab.
The initial and final times are included, and the bound may have either sign. -/
theorem scalar_lower_bound_preserved
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b c : ℝ} (hslab : Icc a b ⊆ D.carrier) (hregular : Ioo a b ⊆ D.regular)
    (hinit : ∀ x, c ≤ S.scalar a x) :
    ∀ t ∈ Icc a b, ∀ x, c ≤ S.scalar t x := by
  intro t ht x
  let : Nonempty M := ⟨x⟩
  obtain ⟨hden, hbar⟩ := scalar_lower_bound_slab S hS hslab hregular hinit t ht
  apply le_trans ?_ (hbar x)
  apply (le_div_iff₀ hden).mpr
  have hgap : 0 ≤ t - a := sub_nonneg.mpr ht.1
  calc
    c * (1 - (2 / (Module.finrank ℝ E : ℝ)) * c * (t - a)) =
        c - (2 / (Module.finrank ℝ E : ℝ)) * c ^ 2 * (t - a) := by ring
    _ ≤ c := sub_le_self _ (by positivity)

end DifferentialGeometry.PDE.RicciFlow
