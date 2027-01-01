/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt

/-! # Finite-dimensional steps behind the density bound for the Willmore energy

Source page: `geometric-measure-theory/willmore.html` ("Density and the Willmore energy").
For a surface with mean curvature vector `H` (the trace of the second fundamental form) the
Willmore energy is `𝒲 = ¼ ∫ |H|² dμ`. The page (§11) works with a compactly supported
rectifiable `2`-varifold `V` in `ℝ³` with weight `μ`, first variation `δV = −H μ` and normal
mean curvature `H ∈ L²(μ)`. For such `V` it proves the Li–Yau identity
`𝒲/4 − π Θ²(μ, p) = ∫_{x ≠ p} |z^⊥/|z|² + H/4|² dμ(x)` with `z = x − p`, where `Θ²(μ, p)` is
the two-dimensional density of `μ` at `p` (a density, not a square). It deduces
`𝒲(f) ≥ 4π · #f⁻¹(p)` for a smooth immersion `f` of a compact surface **without boundary**,
so `𝒲(f) < 8π` forces an embedding. Without these hypotheses the bound fails: a flat disk
has zero mean curvature and one preimage at its centre (its boundary contributes to the first
variation), and two identical flat disks give a noninjective immersion of zero energy.

This file proves only the elementary algebra and limits used along the way. It does not define
varifolds, densities or the Willmore energy, and it does not prove the Li–Yau identity.

* Two round spheres (paragraph `#sphere` and the display after it, in the section `#meeting`):
  `two_spheres_energy`. For radii `R₁, R₂ > 0`,
  `¼ (2/R₁)² · 4πR₁² + ¼ (2/R₂)² · 4πR₂² = 8π`. The inputs `|H| = 2/R` and area `4πR²` are
  not proved here. The single-sphere value `¼ (2/R)² · 4πR² = 4π` is `round_energy` in the
  the related development (`RoundEqualitySphere.lean`, page `round-equality.html`), not
  imported here.
* Zero remainder on a sphere through `p` (the item `#check`, in the section `#global`):
  `inner_chord_eq` and `sphere_remainder_eq_zero`. With `n = R⁻¹ (x − c)` and `z = x − p`,
  if `|p − c| = |x − c| = R` then `z · n = |z|²/(2R)`; for `x ≠ p` the vector
  `((z · n)/|z|²) n + ¼ (−(2/R) n)` vanishes. For `R > 0`, `n` is the outward unit normal (at
  `R = 0` the identity still holds but `n = 0`; distinct points `x ≠ p` force `R > 0`). The
  algebra holds in any real inner product space; the geometric reading, with `−(2/R) n` the
  mean curvature vector, is for a round two-sphere in a three-dimensional space. That
  `(z · n) n` is the normal projection `z^⊥` and that `−(2/R) n` is the mean curvature vector
  of the sphere are not proved here.
  The unit-sphere chord identity `⟪p − x, −x⟫ = ‖p − x‖²/2` and the chord equation in the
  normalization `⟪p − x, H⟫ = ‖p − x‖² ‖H‖²/4` (`chord_unit_sphere`, `model_sphere`) are
  related open work in the related development; this file states the radius-`R` form of the
  page's `#check` item and does not depend on that branch.
* Averaging the sheets (the item `#average`): `sum_norm_sub_mean_sq`,
  `card_mul_norm_mean_sq_le`, `inner_mean_eq_zero`. For vectors `H₁, …, H_k` with mean
  `H̄ = k⁻¹ ∑ Hᵢ`, `∑ |Hᵢ − H̄|² = ∑ |Hᵢ|² − k |H̄|²`, hence `k |H̄|² ≤ ∑ |Hᵢ|²`, and `H̄` is
  orthogonal to every vector orthogonal to all `Hᵢ`. On the page `H̄` represents the varifold
  mean curvature almost everywhere on the set where the sheets share a tangent plane; that
  identification is not proved here.
* Letting the outer radius tend to infinity (paragraph `#proof` and the paragraph after its
  display, in the section `#global`): `tendsto_mass_div_sq`, `tendsto_two_sqrt_mass_mul`,
  `tendsto_of_abs_le_two_sqrt`. For a constant `m`, `A(b) = m/b² → 0` as `b → ∞`, and
  `2 √(A(b) E) → 0` for a constant `E`; if `|C| ≤ 2 √(A E)` eventually, `A → 0` and `|E|` is
  eventually bounded, then `C → 0`. The bound on `E` is needed: `A(b) = 1/b²`, `E(b) = b²`,
  `C(b) = 2` satisfy the mixed-term bound with equality and `A → 0`, yet `C` stays at `2` (on
  the page `E` is eventually constant).
* Counting preimages (the figure `#multiplicity` and the paragraph after the fold-out holding
  `#average`, in the section `#immersion`): `preimages_le_one`. If `4πk ≤ W < 8π` for `k : ℕ`,
  then `k ≤ 1`. Two touching unit spheres show the strict inequality is needed: `W = 8π = 4π · 2`.
-/

namespace RicciFlow.MeasureTheory.WillmoreDensityAlgebra

open Filter Topology

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **Energy of two round spheres.** A round sphere of radius `R > 0` has mean curvature
vector of length `2/R` (trace convention) and area `4πR²`, so its Willmore energy
`¼ |H|² · area` is `¼ (2/R)² · 4πR² = 4π`, whatever `R` is. Counting two parameter spheres
separately therefore gives `8π` at every separation. Both radii must be positive: at `R = 0`
the expression is `0` in Lean. The curvature and area inputs are not proved here. -/
theorem two_spheres_energy {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) :
    (1 / 4) * (2 / R₁) ^ 2 * (4 * Real.pi * R₁ ^ 2)
      + (1 / 4) * (2 / R₂) ^ 2 * (4 * Real.pi * R₂ ^ 2) = 8 * Real.pi := by
  have h : ∀ R : ℝ, 0 < R → (1 / 4) * (2 / R) ^ 2 * (4 * Real.pi * R ^ 2) = 4 * Real.pi := by
    intro R hR
    field_simp
    ring
  rw [h R₁ hR₁, h R₂ hR₂]
  ring

/-- **The chord identity on a sphere of radius `R`.** Let `c` be a centre and let `p` and `x`
lie on the sphere of radius `R` about `c`, that is `‖p − c‖ = R` and `‖x − c‖ = R`. Put
`z = x − p` and `n = R⁻¹ (x − c)`, for `R > 0` the outward unit normal at `x`. Then
`⟪z, n⟫ = ‖z‖² / (2R)`.

Proof: `p − c = (x − c) − z`, so `R² = R² − 2⟪x − c, z⟫ + ‖z‖²` (`norm_sub_sq_real`); cancel
`R²` and divide by `2R`. No sign condition on `R` is needed: if `R = 0` then `z = 0` and both
sides are `0` (Lean's `0⁻¹ = 0`). -/
theorem inner_chord_eq {c p x : F} {R : ℝ} (hp : ‖p - c‖ = R) (hx : ‖x - c‖ = R) :
    inner ℝ (x - p) (R⁻¹ • (x - c)) = ‖x - p‖ ^ 2 / (2 * R) := by
  have h1 : ‖p - c‖ ^ 2 = ‖x - c‖ ^ 2 - 2 * inner ℝ (x - c) (x - p) + ‖x - p‖ ^ 2 := by
    have e : p - c = (x - c) - (x - p) := by abel
    rw [e, norm_sub_sq_real]
  rw [hp, hx] at h1
  have h2 : inner ℝ (x - p) (x - c) = ‖x - p‖ ^ 2 / 2 := by
    rw [real_inner_comm]
    linarith
  rw [real_inner_smul_right, h2]
  ring

/-- **Zero remainder on a sphere through `p`.** With `c`, `p`, `x`, `R`, `z = x − p` and
`n = R⁻¹ (x − c)` as in `inner_chord_eq`, and `x ≠ p`, the vector
`(⟪z, n⟫ / ‖z‖²) n + ¼ (−(2/R) n)` is zero. On the page `(⟪z, n⟫ / ‖z‖²) n` is `z^⊥/|z|²` and
`−(2/R) n` is the mean curvature vector `H` of the sphere (trace convention, pointing inward),
so the integrand `|z^⊥/|z|² + H/4|²` of the Li–Yau remainder vanishes away from `p`; those
two identifications are not proved here.

The hypothesis `x ≠ p` makes `‖z‖² ≠ 0`, so the quotient equals `1/(2R)` by `inner_chord_eq`;
then `1/(2R) − ¼ · 2/R = 0`. Positivity of `R` is not needed (it follows from the hypotheses,
and the algebra holds for every `R`). -/
theorem sphere_remainder_eq_zero {c p x : F} {R : ℝ} (hp : ‖p - c‖ = R) (hx : ‖x - c‖ = R)
    (hxp : x ≠ p) :
    (inner ℝ (x - p) (R⁻¹ • (x - c)) / ‖x - p‖ ^ 2) • (R⁻¹ • (x - c))
      + (1 / 4 : ℝ) • ((-(2 / R)) • (R⁻¹ • (x - c))) = 0 := by
  have hz : ‖x - p‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxp))
  rw [inner_chord_eq hp hx, div_right_comm, div_self hz, smul_smul (1 / 4 : ℝ),
    ← add_smul]
  have h0 : 1 / (2 * R) + 1 / 4 * -(2 / R) = 0 := by ring
  rw [h0, zero_smul]

/-- **Averaging identity.** For vectors `H 0, …, H (k − 1)` in a real inner product space with
mean `H̄ = k⁻¹ ∑ⱼ H j`,
`∑ᵢ ‖H i − H̄‖² = ∑ᵢ ‖H i‖² − k ‖H̄‖²`.

Expanding the square, the cross terms give `−2⟪∑ᵢ H i, H̄⟫ = −2k ‖H̄‖²` and the last terms add
back `k ‖H̄‖²`. No hypothesis on `k` is needed: for `k = 0` both sides are `0`. -/
theorem sum_norm_sub_mean_sq {k : ℕ} (H : Fin k → F) :
    (∑ i, ‖H i - (k : ℝ)⁻¹ • ∑ j, H j‖ ^ 2)
      = (∑ i, ‖H i‖ ^ 2) - k * ‖(k : ℝ)⁻¹ • ∑ j, H j‖ ^ 2 := by
  set S := ∑ j, H j with hS
  have key : inner ℝ S ((k : ℝ)⁻¹ • S) = (k : ℝ) * ‖(k : ℝ)⁻¹ • S‖ ^ 2 := by
    rcases eq_or_ne (k : ℝ) 0 with h | h
    · simp [h]
    · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs]
      field_simp
  simp_rw [norm_sub_sq_real]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sum_inner, ← hS, key,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Averaging does not increase the energy density.** With `H̄ = k⁻¹ ∑ⱼ H j`,
`k ‖H̄‖² ≤ ∑ᵢ ‖H i‖²`. This is the pointwise inequality behind `𝒲(V) ≤ 𝒲(f)` on the page: the
varifold of an immersion with `k` sheets through a point carries the mean `H̄` with weight
`k`. It follows from `sum_norm_sub_mean_sq` because the left side there is a sum of squares. -/
theorem card_mul_norm_mean_sq_le {k : ℕ} (H : Fin k → F) :
    (k : ℝ) * ‖(k : ℝ)⁻¹ • ∑ j, H j‖ ^ 2 ≤ ∑ i, ‖H i‖ ^ 2 := by
  have h0 : 0 ≤ ∑ i, ‖H i - (k : ℝ)⁻¹ • ∑ j, H j‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith [sum_norm_sub_mean_sq H]

/-- **The mean of normal vectors is normal.** If every `H i` is orthogonal to `v`, so is the
mean `k⁻¹ ∑ⱼ H j`. On the page `v` ranges over a common tangent plane, so the averaged
curvature vector is normal to it. -/
theorem inner_mean_eq_zero {k : ℕ} (H : Fin k → F) {v : F} (hv : ∀ i, inner ℝ (H i) v = 0) :
    inner ℝ ((k : ℝ)⁻¹ • ∑ j, H j) v = 0 := by
  simp [real_inner_smul_left, sum_inner, hv]

/-- **The area ratio at large radius tends to zero.** For a constant `m` (on the page the total
mass `μ(ℝⁿ)`), `A(b) = m / b² → 0` as `b → ∞`. No sign condition on `m` is needed. -/
theorem tendsto_mass_div_sq (m : ℝ) : Tendsto (fun b : ℝ => m / b ^ 2) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)

/-- **The mixed-term bound tends to zero.** For constants `m` and `E` (on the page the mass and
`E(b) = 𝒲/4` once the ball contains the support), `2 √((m / b²) E) → 0` as `b → ∞`. Here
`Real.sqrt` is `0` on negative numbers, so no sign condition is needed. -/
theorem tendsto_two_sqrt_mass_mul (m E : ℝ) :
    Tendsto (fun b : ℝ => 2 * Real.sqrt (m / b ^ 2 * E)) atTop (𝓝 0) := by
  simpa using (((tendsto_mass_div_sq m).mul_const E).sqrt).const_mul 2

/-- **Squeezing the mixed term.** Along any filter `l`, if `A → 0`, `|E|` is eventually bounded
by a constant `M`, and eventually `|C| ≤ 2 √(A E)`, then `C → 0`. On the page this is
`|C(b)| ≤ 2 √(A(b) E(b)) → 0` as the outer radius `b → ∞`. The boundedness of `E` is used to
get `A E → 0`; then `√` is continuous at `0`. -/
theorem tendsto_of_abs_le_two_sqrt {α : Type*} {l : Filter α} {A C E : α → ℝ}
    (hA : Tendsto A l (𝓝 0)) (hE : ∃ M, ∀ᶠ b in l, |E b| ≤ M)
    (hC : ∀ᶠ b in l, |C b| ≤ 2 * Real.sqrt (A b * E b)) : Tendsto C l (𝓝 0) := by
  obtain ⟨M, hM⟩ := hE
  have hAE : Tendsto (fun b => A b * E b) l (𝓝 0) :=
    hA.zero_mul_isBoundedUnder_le
      (isBoundedUnder_of_eventually_le (a := M)
        (hM.mono fun b hb => (Real.norm_eq_abs (E b)).trans_le hb))
  have h2 : Tendsto (fun b => 2 * Real.sqrt (A b * E b)) l (𝓝 0) := by
    simpa using hAE.sqrt.const_mul 2
  exact squeeze_zero_norm' (hC.mono fun b hb => (Real.norm_eq_abs (C b)).trans_le hb) h2

/-- **Energy below `8π` allows at most one preimage.** If `k : ℕ` and `W : ℝ` satisfy
`4πk ≤ W` (on the page `4π · #f⁻¹(p) ≤ 𝒲(f)`) and `W < 8π`, then `k ≤ 1`. The strict inequality
is needed: two touching unit spheres have `W = 8π = 4π · 2` and a point with two preimages. -/
theorem preimages_le_one {W : ℝ} {k : ℕ} (hk : 4 * Real.pi * k ≤ W) (hW : W < 8 * Real.pi) :
    k ≤ 1 := by
  by_contra h
  have h2 : (2 : ℝ) ≤ k := by exact_mod_cast (not_le.mp h : 1 < k)
  nlinarith [Real.pi_pos]

end RicciFlow.MeasureTheory.WillmoreDensityAlgebra
