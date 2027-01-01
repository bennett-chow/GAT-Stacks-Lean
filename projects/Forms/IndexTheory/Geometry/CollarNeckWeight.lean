import IndexTheory.Geometry.CollarNeckPush

/-!
# The neck weight

A cutoff in the collar variable pushed to the manifold along the neck, with its basic support and
value lemmas.
-/
noncomputable section
open Set Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace IndexTheory

namespace Collar

section NeckWeight

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M]
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞)

open Classical in
/-- The collar weight `x ↦ ψ(u(x))`, `u = -s` the inward collar coordinate, extended by `0` off
the neck. -/
def neckWeight (ψ : ℝ → ℝ) (x : M) : ℝ := if x ∈ c.target then ψ (-(c.symm x).2) else 0

theorem neckWeight_apply_of_mem (ψ : ℝ → ℝ) {p : Y × ℝ} (hp : p ∈ c.source) :
    neckWeight c ψ (c p) = ψ (-p.2) := by
  simp only [neckWeight, c.toPartialEquiv.map_source hp, ↓reduceIte]
  show ψ (-(c.symm (c p)).2) = _
  rw [show c.symm (c p) = p from c.toPartialEquiv.left_inv hp]

/-- Off the window `[-R/2, ε]` of the neck the weight vanishes. -/
theorem neckWeight_eq_zero {ψ : ℝ → ℝ} {R ε : ℝ} (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) {x : M}
    (hx : x ∉ c.target ∨ (c.symm x).2 < -R / 2 ∨ ε < (c.symm x).2) : neckWeight c ψ x = 0 := by
  unfold neckWeight
  split_ifs with hxt
  · rcases hx with hx | hx | hx
    · exact absurd hxt hx
    · exact hψ0 _ (by linarith)
    · exact hψε _ (by linarith)
  · rfl

end NeckWeight

end Collar

end IndexTheory
