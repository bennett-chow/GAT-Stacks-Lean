/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Geometry.Submanifold.GramEntry
import RicciFlow.Geometry.Submanifold.VolumeElement

/-!
# First variation of the volume density in an arbitrary basis

Let `Φ(t, y)` be a `C²` variation in a flat ambient inner product space `E` of the map
`F = Φ(0, ·) : D → E`, with velocity `V = ∂_t Φ(0, ·)`. Fix vectors `e_1, …, e_n` in `D` and let
`G(t)_{ij} = ⟨∂_{e_i} Φ(t, x), ∂_{e_j} Φ(t, x)⟩` be the Gram matrix of the coordinate tangents
at the point `x`. The volume density at `x` is `√det G(t)`.

If `V` is normal to `F` (along each `e_i` near `x`, and to the whole tangent space at `x`) and
`det G(0) > 0`, then
`∂_t √det G(0) = -√det G(0) · Σ_{i,j} (G(0)⁻¹)_{ij} ⟨V(x), II(e_j, e_i)⟩`,
This is the rate of change of the volume of the parallelepiped spanned by the selected tangent
vectors `∂_{e_i} F`. `det G(0) > 0` makes these vectors independent, but not spanning. **When the
`e_i` form a basis of the parameter space `D`**, the formula is the full first variation
`−⟨V, H⟩ dμ`, with mean curvature `H = Σ_{ij} g^{ij} II(e_i, e_j)`, the trace of the second
fundamental form. No orthonormality of the frame is needed.

For example, `Φ(t, x, y) = (x, y, y²) + t (0, −2y, 1)` has normal velocity everywhere. At the
origin the single vector `e_x` gives `G(t) = (1)` and derivative `0`, while the basis `e_x, e_y`
gives `G(t) = diag(1, (1 − 2t)²)` and derivative `−2`.

Proof: each entry has derivative `G′_{ji} = −2⟨V, II(e_j, e_i)⟩`
(`hasDerivAt_gram_eq_neg_secondFundamentalForm`), and `∂_t √det G = √det G · ½ tr(G⁻¹ G′)`
(`hasDerivAt_sqrt_det`). Expanding the trace gives the double sum; the `½` cancels the `2`.
-/

namespace RicciFlow.Geometry.Submanifold

variable {D : Type*} {E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **First variation of the volume density for selected tangent vectors.**
`∂_t √det G(0) = −√det G(0) · Σ_{i,j} (G(0)⁻¹)_{ij} ⟨V(x), II(e_j, e_i)⟩`. This is the full
variation `−⟨V, H⟩ dμ` when the `e_i` form a basis of the parameter space. -/
theorem hasDerivAt_sqrt_det_gram_eq_neg_inv_secondFundamentalForm [FiniteDimensional ℝ D]
    {n : ℕ} {Φ : ℝ × D → E} {x : D} {e : Fin n → D} (hΦ : ContDiffAt ℝ 2 Φ (0, x))
    (hpos : 0 < (Matrix.of fun i j : Fin n =>
        @inner ℝ E _ (fderiv ℝ Φ (0, x) (0, e i)) (fderiv ℝ Φ (0, x) (0, e j))).det)
    (hN : ∀ i, ∀ᶠ y in nhds x, @inner ℝ E _ (fderiv ℝ Φ (0, y) (1, 0))
      (fderiv ℝ (fun z : D => Φ (0, z)) y (e i)) = 0)
    (hNx : fderiv ℝ Φ (0, x) (1, 0) ∈
      (LinearMap.range (fderiv ℝ (fun z : D => Φ (0, z)) x : D →ₗ[ℝ] E))ᗮ) :
    HasDerivAt (fun t : ℝ => Real.sqrt (Matrix.of fun i j : Fin n =>
        @inner ℝ E _ (fderiv ℝ Φ (t, x) (0, e i)) (fderiv ℝ Φ (t, x) (0, e j))).det)
      (-Real.sqrt (Matrix.of fun i j : Fin n =>
          @inner ℝ E _ (fderiv ℝ Φ (0, x) (0, e i)) (fderiv ℝ Φ (0, x) (0, e j))).det *
        ∑ i, ∑ j, (Matrix.of fun i j : Fin n =>
          @inner ℝ E _ (fderiv ℝ Φ (0, x) (0, e i)) (fderiv ℝ Φ (0, x) (0, e j)))⁻¹ i j *
          @inner ℝ E _ (fderiv ℝ Φ (0, x) (1, 0))
            (secondFundamentalForm (fun z : D => Φ (0, z)) x (e j) (e i))) 0 := by
  set G0 : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j : Fin n =>
    @inner ℝ E _ (fderiv ℝ Φ (0, x) (0, e i)) (fderiv ℝ Φ (0, x) (0, e j)) with hG0
  set II : Fin n → Fin n → E := fun i j =>
    secondFundamentalForm (fun z : D => Φ (0, z)) x (e i) (e j) with hII
  set V0 : E := fderiv ℝ Φ (0, x) (1, 0) with hV0
  -- each Gram entry has derivative `G′_{ij} = −2⟨V, II(e_i, e_j)⟩`
  have hentry : ∀ i j : Fin n, HasDerivAt
      (fun t : ℝ => (Matrix.of fun i j : Fin n =>
        @inner ℝ E _ (fderiv ℝ Φ (t, x) (0, e i)) (fderiv ℝ Φ (t, x) (0, e j))) i j)
      ((Matrix.of fun i j : Fin n => -2 * @inner ℝ E _ V0 (II i j)) i j) 0 := fun i j =>
    hasDerivAt_gram_eq_neg_secondFundamentalForm hΦ (hN i) (hN j) hNx
  have h := hasDerivAt_sqrt_det hentry hpos
  convert h using 1
  -- `√det G₀ · ½ tr(G₀⁻¹ G′)` with `tr(G₀⁻¹ G′) = Σ_i Σ_j (G₀⁻¹)_{ij} G′_{ji}`
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end RicciFlow.Geometry.Submanifold
