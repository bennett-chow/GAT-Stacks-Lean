import Continuation.KirbySiebenmannAtlasHomotopy.Atlas
import Continuation.KirbySiebenmannNeighborhoodTransport.Charts

/-! Comparison of the two actual classifying maps under a whole-neighborhood isomorphism. -/
noncomputable section
open CategoryTheory Opposite Set TopologicalSpace
open scoped Simplicial
namespace Smoothability
open TopologicalHomeomorphismFamily
universe u
variable {B : TopCat.{u}} {X E κ ι μ : Type u} [TopologicalSpace X] [NormedAddCommGroup E]
  {s : C(B, X)} {π : C(X, B)}

/-- Under transport by the same total-space homeomorphism, the two whole-fiber
coordinate changes have exactly the same values on the original common base. -/
private theorem coordinate_change_transport (N T : Opens X) (H : N ≃ₜ T)
    (a b a' b' : TopologicalMicrobundleChart E s π) (ha : a.FillsOverBase N)
    (hb : b.FillsOverBase N) (y : B) (h₁ : y ∈ a.baseSet) (h₂ : y ∈ b.baseSet)
    (h₂' : y ∈ b'.baseSet)
    (he₁ : ∀ v, ∃ z : N, z.val = a.chart.symm (y, v) ∧ a'.chart.symm (y, v) = (H z).val)
    (he₂ : ∀ v, ∃ z : N, z.val = b.chart.symm (y, v) ∧ b'.chart.symm (y, v) = (H z).val)
    (v : E) : a'.chart.symm (y, v) ∈ b'.chart.source ∧
      b.chart (a.chart.symm (y, v)) = b'.chart (a'.chart.symm (y, v)) := by
  let x := a.chart.symm (y, v)
  let w := (b.chart x).2
  have ht : (y, v) ∈ a.chart.target := a.target_eq.symm ▸ ⟨h₁, trivial⟩
  have hx : x ∈ (N : Set X) ∩ π ⁻¹' (a.baseSet : Set B) := ha ▸ a.chart.map_target ht
  have hp : π x = y := a.projection_inverseOnBase a.baseSet le_rfl (⟨y, h₁⟩, v)
  have hy : π x ∈ b.baseSet := hp.symm ▸ h₂
  have hm : x ∈ b.chart.source := hb.symm ▸ ⟨hx.1, hy⟩
  have hc : b.chart x = (y, w) := Prod.ext ((b.chart_fst _ hm).trans hp) rfl
  have hk : b.chart.symm (y, w) = x :=
    (congrArg b.chart.symm hc).symm.trans (b.chart.left_inv hm)
  obtain ⟨z, hz, hnew⟩ := he₁ v
  obtain ⟨u, hu, hnew'⟩ := he₂ w
  have he : z = u := Subtype.ext (hz.trans (hk.symm.trans hu.symm))
  have hv : a'.chart.symm (y, v) = b'.chart.symm (y, w) :=
    hnew.trans ((congrArg (fun q : N => (H q).val) he).trans hnew'.symm)
  have ht' : (y, w) ∈ b'.chart.target := b'.target_eq.symm ▸ ⟨h₂', trivial⟩
  exact ⟨hv.symm ▸ b'.chart.map_target ht',
    hc.trans ((congrArg b'.chart hv).trans (b'.chart.right_inv ht')).symm⟩

/-- For any prescribed base and section preserving neighborhood homeomorphism, the
original atlas classifying maps are simplicially homotopic on every common refinement. -/
theorem nonempty_chartCechBarHomotopy_of_neighborhood_homeomorph
    (W : κ → Opens B) (N T : Opens X) (H : N ≃ₜ T)
    (hπ : ∀ z, π (H z).val = π z.val)
    (hs : ∀ y (hy : s y ∈ N), (H ⟨s y, hy⟩).val = s y)
    (a : ι → TopologicalMicrobundleChart E s π) (b : μ → TopologicalMicrobundleChart E s π)
    (ha : ∀ i, (a i).FillsOverBase N) (hb : ∀ i, (b i).FillsOverBase T)
    (r : κ → ι) (q : κ → μ) (hr : ∀ i, W i ≤ (a (r i)).baseSet)
    (hq : ∀ i, W i ≤ (b (q i)).baseSet) :
    Nonempty (SSet.Homotopy (refinedChartCechBarMap W N a ha r hr)
      (refinedChartCechBarMap W T b hb q hq)) := by
  classical
  choose a' heq hfill hev using fun i => exists_transport_full_neighborhood_chart
    s π N T H hπ hs (a i) (ha i)
  have hr' (i : κ) : W i ≤ (a' (r i)).baseSet := (heq (r i)).symm ▸ hr i
  have he := refinedChartCechBarMap_eq_of_changes W N T a a' ha hfill r r hr hr'
    (fun i j y hi hj v => (coordinate_change_transport N T H (a (r i)) (a (r j))
      (a' (r i)) (a' (r j)) (ha _) (ha _) y (hr i hi) (hr j hj) (hr' j hj)
      (hev (r i) ⟨y, hr i hi⟩) (hev (r j) ⟨y, hr j hj⟩) v).2)
  rw [he]
  exact ⟨chartCechBarHomotopyOnRefinement W T a' b hfill hb r q hr' hq⟩

end Smoothability
