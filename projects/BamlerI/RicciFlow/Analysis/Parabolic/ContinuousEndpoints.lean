/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.DenselyOrdered

/-! # Passing a uniform slab inequality to its included terminal face -/
set_option autoImplicit false
open Set
namespace RicciFlow.Analysis.Parabolic
variable {X : Type*} [TopologicalSpace X]

/-- Joint continuity preserves an inequality at the included terminal time,
with the same spatial points and constants. No future extension is involved. -/
theorem le_on_closed_slab_of_Ico {a b : ℝ} (hab : a < b)
    {u v : ℝ → X → ℝ}
    (hu : ContinuousOn (fun p : ℝ × X => u p.1 p.2) (Icc a b ×ˢ univ))
    (hv : ContinuousOn (fun p : ℝ × X => v p.1 p.2) (Icc a b ×ˢ univ))
    (hbound : ∀ t ∈ Ico a b, ∀ x, u t x ≤ v t x) :
    ∀ t ∈ Icc a b, ∀ x, u t x ≤ v t x := by
  intro t ht x
  have hm : ContinuousOn (fun s : ℝ => (s, x)) (Icc a b) :=
    (continuous_id.prodMk continuous_const).continuousOn
  have hmaps : MapsTo (fun s : ℝ => (s, x)) (Icc a b) (Icc a b ×ˢ univ) :=
    fun s hs => ⟨hs, mem_univ x⟩
  have hu' : ContinuousOn (fun s => u s x) (Icc a b) := hu.comp hm hmaps
  have hv' : ContinuousOn (fun s => v s x) (Icc a b) := hv.comp hm hmaps
  have hcl : closure (Ico a b) = Icc a b := closure_Ico hab.ne
  exact le_on_closure (fun s hs => hbound s hs x) (hcl.symm ▸ hu')
    (hcl.symm ▸ hv') (hcl.symm ▸ ht)

end RicciFlow.Analysis.Parabolic
