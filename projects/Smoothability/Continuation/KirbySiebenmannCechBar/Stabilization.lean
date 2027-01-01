import Continuation.KirbySiebenmannCechBar.Tangent
import Continuation.KirbySiebenmannClassifyingPair.Inclusion
import Smoothability.Topology.MicrobundleStabilization

/-! Adding a model factor to the actual atlas commutes with its entire Čech bar map. -/
noncomputable section
open CategoryTheory Opposite Set TopologicalSpace
open scoped Simplicial
namespace Smoothability
open TopologicalHomeomorphismFamily
universe u
variable {B : TopCat.{u}} {X E ι : Type u} [TopologicalSpace X] [NormedAddCommGroup E]
  {s : C(B, X)} {π : C(X, B)} (N : Opens X) (V : Type u) [NormedAddCommGroup V]

/-- The stabilized neighborhood uses the whole stabilizing factor of the original total space. -/
def fullStabilizedNeighborhood : Opens (X × V) := ⟨(N : Set X) ×ˢ univ, N.isOpen.prod isOpen_univ⟩

theorem fillsOverBase_stabilize (c : TopologicalMicrobundleChart E s π) (h : c.FillsOverBase N) :
    (c.stabilize V).FillsOverBase (fullStabilizedNeighborhood N V) := by
  unfold TopologicalMicrobundleChart.FillsOverBase at h ⊢
  rw [c.stabilize_source, h]
  ext z
  change ((_ ∧ _) ∧ True) ↔ (_ ∧ True) ∧ _
  tauto

private theorem chartBarStabilization_arrow {n : SimplexCategory} (x : (topBar E).obj (op n))
    (i j : Fin (n.len + 1)) (hij : i ≤ j) (t : SimplexCategory.toTop₀.obj n) (v : E × V) :
    (chartBarArrow ((topBarStabilization E V).app (op n) x) i j hij).homeomorph (t, v) =
      (t, (((chartBarArrow x i j hij).homeomorph (t, v.1)).2, v.2)) := by
  let a := chartBarArrow x i j hij
  change ((a.homeomorph (t, v.1)).1, ((a.homeomorph (t, v.1)).2, v.2)) = _
  rw [a.projection (t, v.1)]

/-- This equality of simplicial maps uses the same cover and the same ambient simplex
for each chart tuple before and after stabilization. -/
theorem chartCechBarMap_stabilization (c : ι → TopologicalMicrobundleChart E s π)
    (hc : ∀ i, (c i).FillsOverBase N) :
    chartCechBarMap N c hc ≫ topBarStabilization E V =
      chartCechBarMap (fullStabilizedNeighborhood N V) (fun i => (c i).stabilize V)
        (fun i => fillsOverBase_stabilize N V (c i) (hc i)) := by
  apply NatTrans.ext
  funext n
  ext x
  apply chartBar_ext
  intro i j hij t v
  have hs := chartBarStabilization_arrow V
    (chartCechBarSimplex N c hc n.unop x) i j hij t v
  have h₁ := chartCechBarSimplex_arrow N c hc n.unop x i j hij t v.1
  have h₂ := chartCechBarSimplex_arrow (fullStabilizedNeighborhood N V)
    (fun i => (c i).stabilize V) (fun i => fillsOverBase_stabilize N V (c i) (hc i))
    n.unop x i j hij t v
  exact hs.trans ((congrArg
    (fun p : SimplexCategory.toTop₀.obj n.unop × E => (t, (p.2, v.2))) h₁).trans h₂.symm)

end Smoothability
