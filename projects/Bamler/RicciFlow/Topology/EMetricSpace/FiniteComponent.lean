/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Isometry
/-! # Ordinary metrics on finite-distance components -/
open Set
open scoped ENNReal
universe u

namespace EMetric
/-- The finite-distance component of a point in an extended metric space. -/
def FiniteComponent {A : Type u} [EMetricSpace A] (p : A) :=
  {q : A // edist p q ≠ ∞}
namespace FiniteComponent
variable {A : Type u} [EMetricSpace A] {p : A}
/-- Finite-distance components carry the ordinary real metric induced by the extended distance. -/
noncomputable instance instMetricSpace : MetricSpace (FiniteComponent p) :=
  @EMetricSpace.toMetricSpace _ (inferInstanceAs (EMetricSpace {q : A // edist p q ≠ ∞}))
    (fun x y => by
      change edist x.val y.val ≠ ∞
      apply ne_top_of_le_ne_top _ (edist_triangle x.val p y.val)
      rw [edist_comm x.val p]
      exact ENNReal.add_ne_top.mpr ⟨x.property, y.property⟩)
/-- The component's extended metric is the original ambient extended metric. -/
theorem edist_val (x y : FiniteComponent p) : edist x.val y.val = edist x y := rfl
/-- The component's real distance is the real value of the ambient extended distance. -/
theorem dist_eq (x y : FiniteComponent p) : dist x y = (edist x.val y.val).toReal := rfl
/-- The inclusion of a finite-distance component preserves extended distances. -/
theorem isometry_val : Isometry (fun x : FiniteComponent p => x.val) :=
  fun _ _ => rfl
end FiniteComponent
end EMetric
