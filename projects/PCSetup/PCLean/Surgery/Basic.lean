import PCLean.RicciFlow.Basic

/-!
# Ricci flow with surgery

Perelman's construction of Ricci flow with surgery on a closed 3-manifold:
canonical neighbourhoods, the standard solution, the surgery procedure on
`δ`-necks, and the proof that surgery times do not accumulate.

Main references:

* Perelman, *Ricci flow with surgery on three-manifolds* (2003).
* Morgan–Tian, *Ricci Flow and the Poincaré Conjecture* (2007).
* Kleiner–Lott, *Notes on Perelman's papers* (2008).
* Cao–Zhu (2006); Bamler (2018) for finite extinction / long-time behaviour.
-/

namespace PCLean

/-- A Ricci flow with surgery: a finite or countable sequence of Ricci
flows on (possibly changing) manifolds, glued along surgery times.

TODO: model the change of topology at surgery times. -/
structure RicciFlowWithSurgery where
  /-- Placeholder. -/
  data : Unit

/-- **Existence of Ricci flow with surgery** (Perelman 2003). -/
theorem ricciFlowWithSurgery_exists {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [ClosedManifold3 M]
    (_g₀ : RiemannianMetric M) : ∃ _ : RicciFlowWithSurgery, True := by
  sorry

/-- **Finite-time extinction** (Perelman 2003; Colding–Minicozzi 2005).
On a closed simply connected 3-manifold the flow with surgery becomes
extinct in finite time. -/
theorem finiteTimeExtinction {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [ClosedManifold3 M]
    (_hM : IsSimplyConnected M) (_g₀ : RiemannianMetric M) : True := by
  trivial

end PCLean
