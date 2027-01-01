import Continuation.SignatureSmoothCupComparison.VertexShift
import Continuation.DeterminantComparison.Topology.SmoothSingularCochains

/-! The real Alexander–Whitney product on the front and back subsimplices. -/

noncomputable section
open Manifold CategoryTheory
open scoped Manifold ContDiff
namespace IndexTheory.DeRham

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The `a`-dimensional sub-simplex of a smooth singular `N`-simplex on the vertices
`v_s, …, v_{s+a}` (for `s + a ≤ N`): the precomposition `σ ∘ vertexShift s`. -/
def SmoothSimplex.sub {N : ℕ} (σ : SmoothSimplex I M N) (s a : ℕ) (h : s + a ≤ N) :
    SmoothSimplex I M a :=
  σ.comp (vertexShift s) (contDiff_vertexShift s) (vertexShift_mapsTo s h)

theorem SmoothSimplex.sub_apply {N : ℕ} (σ : SmoothSimplex I M N) (s a : ℕ) (h : s + a ≤ N)
    (x : stdSimplexAff a) : (σ.sub s a h).1 x = σ.1 ⟨vertexShift s x, vertexShift_mapsTo s h x.2⟩ :=
  rfl

/-- The cup product of a `p`-cochain and a `q`-cochain, with values on `N`-simplices for
`N = p + q`: `σ ↦ f (front p-face of σ) * g (back q-face of σ)`. Keeping the target degree `N`
explicit avoids casts along `p + 1 + q = p + q + 1`; `cup = cupTo (p + q) rfl`. -/
def cupTo (N : ℕ) {p q : ℕ} (hN : p + q = N) :
    SmoothCochain I M p →ₗ[ℝ] SmoothCochain I M q →ₗ[ℝ] SmoothCochain I M N :=
  LinearMap.mk₂ ℝ (fun f g σ => f (σ.sub 0 p (by omega)) * g (σ.sub p q (by omega)))
    (fun f₁ f₂ g => by
      funext σ
      simp only [Pi.add_apply]
      ring)
    (fun c f g => by
      funext σ
      simp only [Pi.smul_apply, smul_eq_mul]
      ring)
    (fun f g₁ g₂ => by
      funext σ
      simp only [Pi.add_apply]
      ring)
    (fun c f g => by
      funext σ
      simp only [Pi.smul_apply, smul_eq_mul]
      ring)

theorem cupTo_apply (N : ℕ) {p q : ℕ} (hN : p + q = N) (f : SmoothCochain I M p)
    (g : SmoothCochain I M q) (σ : SmoothSimplex I M N) :
    cupTo N hN f g σ = f (σ.sub 0 p (by omega)) * g (σ.sub p q (by omega)) :=
  rfl

end IndexTheory.DeRham
