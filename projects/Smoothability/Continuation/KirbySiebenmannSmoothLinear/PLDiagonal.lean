import Smoothability.Topology.TopologicalDiagonalChart
import TauCeti.Geometry.Manifold.PLGroupoid.Basic
import TauCeti.Topology.PL.Product

/-! Joint PL coordinate germs of the diagonal microbundle of an actual PL manifold. -/
noncomputable section
open Set TauCeti
open scoped Manifold
namespace Smoothability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M]

/-- The two original points with coordinates u and u+v must both belong to the
transition domain. This open contains zero displacement over the full base overlap. -/
def diagonalChangeDomain (D : Set E) : Set (E × E) := {z | z.1 ∈ D ∧ z.1 + z.2 ∈ D}

omit [NormedSpace ℝ E] in
theorem isOpen_diagonalChangeDomain {D : Set E} (hD : IsOpen D) : IsOpen (diagonalChangeDomain D) :=
  (hD.preimage continuous_fst).inter (hD.preimage (continuous_fst.add continuous_snd))

omit [NormedSpace ℝ E] in
theorem mem_diagonalChangeDomain_zero {D : Set E} (u : E) :
    (u, 0) ∈ diagonalChangeDomain D ↔ u ∈ D := by simp [diagonalChangeDomain]

/-- The actual transition of the two diagonal charts, expressed using the first base
chart before the transition and the second base chart after it. -/
def diagonalModelChange (e f : OpenPartialHomeomorph M E) (z : E × E) : E × E :=
  let a := (topologicalDiagonalChart f) ((topologicalDiagonalChart e).symm (e.symm z.1, z.2))
  (f a.1, a.2)

omit [NormedSpace ℝ E] in
/-- The change is defined on its claimed geometric domain and computes the difference
of the two actual point coordinates in the second chart. -/
theorem diagonalModelChange_on (e f : OpenPartialHomeomorph M E) {z : E × E}
    (hz : z ∈ diagonalChangeDomain (e.symm.trans f).source) :
    let τ := e.symm.trans f
    (topologicalDiagonalChart e).symm (e.symm z.1, z.2) ∈ (topologicalDiagonalChart f).source ∧
    diagonalModelChange e f z = (τ z.1, τ (z.1 + z.2) - τ z.1) := by
  have h₀ : z.1 ∈ e.target ∧ e.symm z.1 ∈ f.source := hz.1
  have h₁ : z.1 + z.2 ∈ e.target ∧ e.symm (z.1 + z.2) ∈ f.source := hz.2
  have he := topologicalDiagonalChart_symm_apply e (e.symm z.1) z.2 (e.map_target h₀.1)
  rw [e.right_inv h₀.1] at he
  constructor
  · rw [he, topologicalDiagonalChart_source]
    exact ⟨h₀.2, h₁.2⟩
  · unfold diagonalModelChange
    rw [he, topologicalDiagonalChart_apply f _ _ h₀.2]
    rfl

private theorem isPLOn_diagonal_difference {τ : E → E} {D : Set E} (hτ : IsPLOn τ D) :
    IsPLOn (fun z : E × E => (τ z.1, τ (z.1 + z.2) - τ z.1)) (diagonalChangeDomain D) := by
  let P := ContinuousLinearMap.fst ℝ E E
  let Q := ContinuousLinearMap.snd ℝ E E
  have h₀ : IsPLOn (fun z : E × E => τ z.1) (diagonalChangeDomain D) :=
    hτ.comp (isPLOn_continuousAffineMap P.toContinuousAffineMap _) (fun _ hz => hz.1)
  have h₁ : IsPLOn (fun z : E × E => τ (z.1 + z.2)) (diagonalChangeDomain D) :=
    hτ.comp (isPLOn_continuousAffineMap (P + Q).toContinuousAffineMap _) (fun _ hz => hz.2)
  exact h₀.prodMk ((isPLOn_continuousAffineMap (P - Q).toContinuousAffineMap univ).comp
    (h₁.prodMk h₀) (mapsTo_univ _ _))

/-- PL base transitions yield jointly PL diagonal coordinate changes in base and fiber,
on their actual common domain. -/
theorem isPLOn_diagonalModelChange (e f : OpenPartialHomeomorph M E)
    (h : IsPLOn (e.symm.trans f) (e.symm.trans f).source) :
    IsPLOn (diagonalModelChange e f) (diagonalChangeDomain (e.symm.trans f).source) :=
  (isPLOn_diagonal_difference h).congr fun _ hz => (diagonalModelChange_on e f hz).2

/-- Both directions of this original joint change are PL on their respective true
domains whenever the initial charts are in the original PL atlas. -/
theorem isPLOn_diagonalModelChange_of_atlas [ChartedSpace E M]
    [HasGroupoid M (PLGroupoid 𝓘(ℝ, E))]
    (e f : OpenPartialHomeomorph M E) (he : e ∈ atlas E M) (hf : f ∈ atlas E M) :
    IsPLOn (diagonalModelChange e f) (diagonalChangeDomain (e.symm.trans f).source) ∧
      IsPLOn (diagonalModelChange f e) (diagonalChangeDomain (f.symm.trans e).source) := by
  have one (c d : OpenPartialHomeomorph M E) (hc : c ∈ atlas E M) (hd : d ∈ atlas E M) :
      IsPLOn (c.symm.trans d) (c.symm.trans d).source := by
    have h := ((mem_PLGroupoid_iff 𝓘(ℝ, E)).mp
      ((PLGroupoid 𝓘(ℝ, E)).compatible hc hd)).1
    simpa only [mfld_simps] using h
  exact ⟨isPLOn_diagonalModelChange e f (one e f he hf),
    isPLOn_diagonalModelChange f e (one f e hf he)⟩

end Smoothability
