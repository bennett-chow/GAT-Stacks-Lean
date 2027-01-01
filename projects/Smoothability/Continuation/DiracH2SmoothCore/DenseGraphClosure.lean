import Mathlib.Topology.DenseEmbedding

/-! A continuous map with closed range carries a dense family to a dense family in its range. -/
open Set Topology
namespace Smoothability.DiracH2SmoothCore

/-- The closed range is exactly the closure of the image of any dense family. -/
theorem range_eq_closure_range_dense {S X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    (e : S → X) (he : DenseRange e) (f : X → Y) (hf : Continuous f)
    (hc : IsClosed (range f)) :
    range f = closure (range (fun s => f (e s))) := by
  apply le_antisymm
  · rintro y ⟨x, rfl⟩
    have hx : ∀ x, f x ∈ closure (range (fun s => f (e s))) :=
      isClosed_property he (isClosed_closure.preimage hf)
        (fun s => subset_closure ⟨s, rfl⟩)
    exact hx x
  · apply closure_minimal _ hc
    rintro y ⟨s, rfl⟩
    exact ⟨e s, rfl⟩

end Smoothability.DiracH2SmoothCore
