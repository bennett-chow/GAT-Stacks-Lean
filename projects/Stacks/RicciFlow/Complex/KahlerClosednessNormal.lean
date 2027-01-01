/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Derivation.Lie

/-! # The Kähler closedness test and the quadratic normal-coordinate change

Source: Differential Geometry Stacks Project, complex geometry, Kähler geometry,
`kahler-condition.html`, sections `#coordinate-condition`, `#closedness-coordinate-terms`,
`#koszul-calculations`, `#normal-coordinate-adjustment` and `#chern-and-normal`.

**Closedness test.** Let `ω = i Σ g_{jk̄} dz^j ∧ dz̄^k` be the fundamental form of a Hermitian
metric with coefficient matrix `g_{jk̄}`. The page shows that `dω = 0` if and only if
`Z_a g_{jk̄} = Z_j g_{ak̄}` for all `a, j, k`, where `Z_a = ∂/∂z^a`. We treat the coefficients
as polynomials in the four independent variables `z¹, z̄¹, z², z̄²` (indices `0, 1, 2, 3` of
`MvPolynomial (Fin 4) ℂ`), write `∂` for `MvPolynomial.pderiv`, and prove:

* a metric with a potential, `g_{jk̄} = ∂_j ∂_{k̄} φ`, passes the test, because partial
  derivatives commute (`closednessTest_potential`);
* the page's metric `diag(½, b/2)` with `b = 1 + z¹ z̄¹` fails it: the test value for
  `(a, j, k) = (1, 2, 2)` (indices `0, 1, 1` here) is `z̄¹/2`, which equals `1/2` at
  `z¹ = z̄¹ = 1` (`closednessTest_pageMetric`).

The equivalence of the test with `dω = 0` and the Koszul formula
`2 g(∇_{Z̄₂} Z₁, Z₂) = Z₁ g_{22̄} − Z₂ g_{12̄}` are not proved here; the second theorem
computes the right-hand side of that formula, which is the same expression as the test.

**Quadratic coordinate change.** Let `Γ` be a symmetric bounded bilinear map on a normed space
`V` over `𝕜 = ℝ` or `ℂ` (the Christoffel symbols at `p` in a chart with `z(p) = 0`). The new
coordinates are `w = φ(z) = z + ½ Γ(z, z)`; the map `ψ(w) = w − ½ Γ(w, w)` inverts `φ` up to
cubic order. We prove the exact identity
`φ(ψ(w)) − w = −½ Γ(w, Γ(w, w)) + ⅛ Γ(Γ(w, w), Γ(w, w))`, the bound
`‖φ(ψ(w)) − w‖ ≤ ½ ‖Γ‖² ‖w‖³ + ⅛ ‖Γ‖³ ‖w‖⁴`, that `φ` and `ψ` have derivative the identity at
`0`, and that the second derivative of `ψ` at `0` is `−Γ`. Hence, in the transformation law
`∇_{∂_{w_a}} ∂_{w_b}(p) = Σ_ℓ (∂_{w_a} ∂_{w_b} z^ℓ(p) + Γ^ℓ_{ab}(p)) ∂_{z^ℓ}` (not proved here;
at `p` the first derivatives `∂z/∂w` are the identity), the two terms cancel, and metric
compatibility then makes the first derivatives of the metric vanish at `p`.
-/

namespace RicciFlow.Complex.KahlerClosednessNormal

open MvPolynomial

/-- The unbarred index map: `z¹ ↦ 0`, `z² ↦ 2` among the variables `z¹, z̄¹, z², z̄²`. -/
def u : Fin 2 → Fin 4 := ![0, 2]

/-- The barred index map: `z̄¹ ↦ 1`, `z̄² ↦ 3` among the variables `z¹, z̄¹, z², z̄²`. -/
def v : Fin 2 → Fin 4 := ![1, 3]

/-- The closedness test `Z_a g_{jk̄} − Z_j g_{ak̄}` for a coefficient matrix `g j k = g_{jk̄}`
whose entries are polynomials in `z¹, z̄¹, z², z̄²` treated as independent variables. Here
`Z_a = ∂/∂z^a` is the formal partial derivative in the unbarred variable `u a`. The page
shows `dω = 0` exactly when this vanishes for all `a, j, k` (not proved here). -/
noncomputable def closednessTest (g : Fin 2 → Fin 2 → MvPolynomial (Fin 4) ℂ) (a j k : Fin 2) :
    MvPolynomial (Fin 4) ℂ :=
  pderiv (u a) (g j k) - pderiv (u j) (g a k)

/-- The page's Hermitian metric `diag(½, b/2)` with `b = 1 + |z¹|² = 1 + z¹ z̄¹`, as a
coefficient matrix: `g_{11̄} = ½`, `g_{12̄} = g_{21̄} = 0`, `g_{22̄} = ½ (1 + z¹ z̄¹)`. -/
noncomputable def pageMetric : Fin 2 → Fin 2 → MvPolynomial (Fin 4) ℂ :=
  ![![C (1 / 2), 0], ![0, C (1 / 2) * (1 + X 0 * X 1)]]

/-- Formal partial derivatives of polynomials commute: `∂_i ∂_j p = ∂_j ∂_i p`. The
commutator of two derivations is a derivation, and it vanishes on each variable `X k`
because `∂_j (X k)` is a constant. -/
theorem pderiv_comm (i j : Fin 4) (p : MvPolynomial (Fin 4) ℂ) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  have hX : ∀ (k a b : Fin 4), pderiv a (pderiv b (X k : MvPolynomial (Fin 4) ℂ)) = 0 := by
    intro k a b
    rcases eq_or_ne k b with rfl | h
    · simp
    · simp [pderiv_X_of_ne h]
  have h : ⁅pderiv (R := ℂ) i, pderiv (R := ℂ) j⁆ = 0 := by
    refine derivation_ext fun k => ?_
    rw [Derivation.commutator_apply, hX, hX, sub_zero, Derivation.zero_apply]
  have hp := congrArg (fun D : Derivation ℂ (MvPolynomial (Fin 4) ℂ) (MvPolynomial (Fin 4) ℂ) =>
    D p) h
  simp only [Derivation.commutator_apply, Derivation.zero_apply] at hp
  exact sub_eq_zero.mp hp

/-- **A potential metric passes the closedness test.** If `g_{jk̄} = ∂_j ∂_{k̄} φ` for a
polynomial potential `φ` in `z¹, z̄¹, z², z̄²`, then `Z_a g_{jk̄} = Z_j g_{ak̄}` for all
`a, j, k`, because `∂_a ∂_j ∂_{k̄} φ = ∂_j ∂_a ∂_{k̄} φ` (`pderiv_comm`). No positivity of
`g` is assumed or needed. -/
theorem closednessTest_potential (φ : MvPolynomial (Fin 4) ℂ) (a j k : Fin 2) :
    closednessTest (fun j k => pderiv (u j) (pderiv (v k) φ)) a j k = 0 := by
  simp only [closednessTest]
  rw [pderiv_comm (u a) (u j), sub_self]

/-- **The page's metric fails the closedness test.** For `g = diag(½, b/2)` with
`b = 1 + z¹ z̄¹`, the test with `(a, j, k) = (1, 2, 2)` (indices `0, 1, 1`) is
`Z₁ g_{22̄} − Z₂ g_{12̄} = ∂(b/2)/∂z¹ − 0 = z̄¹/2`, and at `z¹ = z̄¹ = 1`, `z² = z̄² = 0` its
value is `1/2 ≠ 0`. The same expression is the page's Koszul value `2 g(∇_{Z̄₂} Z₁, Z₂)`
(the Koszul formula itself is not proved here). -/
theorem closednessTest_pageMetric :
    closednessTest pageMetric 0 1 1 = C (1 / 2) * X 1 ∧
      eval ![1, 1, 0, 0] (closednessTest pageMetric 0 1 1) = 1 / 2 := by
  have h : closednessTest pageMetric 0 1 1 = C (1 / 2) * X 1 := by
    have h01 : (1 : Fin 4) ≠ 0 := by decide
    simp [closednessTest, pageMetric, u, pderiv_X_of_ne h01]
  refine ⟨h, ?_⟩
  rw [h]
  simp

section Chart

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- The quadratic coordinate change `φ(z) = z + ½ Γ(z, z)` defining holomorphic (or, over `ℝ`,
Riemannian) normal coordinates `w = φ(z)` from a chart `z` centred at `p`, where
`Γ(x, y) = Γ^ℓ_{ij}(p) x^i y^j e_ℓ` collects the Christoffel symbols at `p`. -/
def normalChart (Γ : V →L[𝕜] V →L[𝕜] V) (z : V) : V := z + (1 / 2 : 𝕜) • Γ z z

/-- The approximate inverse `ψ(w) = w − ½ Γ(w, w)` of `normalChart Γ`; it inverts it up to
cubic order (`normalChart_normalChartInv_sub`). -/
def normalChartInv (Γ : V →L[𝕜] V →L[𝕜] V) (w : V) : V := w - (1 / 2 : 𝕜) • Γ w w

/-- **Exact composition error.** For a symmetric bilinear `Γ`,
`φ(ψ(w)) − w = −½ Γ(w, Γ(w, w)) + ⅛ Γ(Γ(w, w), Γ(w, w))`. Writing `q = Γ(w, w)`,
`Γ(w − ½q, w − ½q) = q − ½ Γ(w, q) − ½ Γ(q, w) + ¼ Γ(q, q)`; symmetry `Γ(q, w) = Γ(w, q)`
merges the middle terms, and the quadratic terms `−½q + ½q` cancel. -/
theorem normalChart_normalChartInv_sub (Γ : V →L[𝕜] V →L[𝕜] V) (hΓ : ∀ x y, Γ x y = Γ y x)
    (w : V) :
    normalChart Γ (normalChartInv Γ w) - w =
      -((1 / 2 : 𝕜) • Γ w (Γ w w)) + (1 / 8 : 𝕜) • Γ (Γ w w) (Γ w w) := by
  simp only [normalChart, normalChartInv, map_sub, map_smul]
  simp only [_root_.sub_apply, _root_.smul_apply]
  rw [hΓ (Γ w w) w]
  module

/-- **Cubic bound on the composition error.** For a symmetric bilinear `Γ`,
`‖φ(ψ(w)) − w‖ ≤ ½ ‖Γ‖² ‖w‖³ + ⅛ ‖Γ‖³ ‖w‖⁴`. It follows from the exact identity
`normalChart_normalChartInv_sub` and `‖Γ(x, y)‖ ≤ ‖Γ‖ ‖x‖ ‖y‖`, applied first to
`q = Γ(w, w)` (giving `‖q‖ ≤ ‖Γ‖ ‖w‖²`) and then to `Γ(w, q)` and `Γ(q, q)`. -/
theorem norm_normalChart_normalChartInv_sub_le (Γ : V →L[𝕜] V →L[𝕜] V)
    (hΓ : ∀ x y, Γ x y = Γ y x) (w : V) :
    ‖normalChart Γ (normalChartInv Γ w) - w‖ ≤
      1 / 2 * ‖Γ‖ ^ 2 * ‖w‖ ^ 3 + 1 / 8 * ‖Γ‖ ^ 3 * ‖w‖ ^ 4 := by
  rw [normalChart_normalChartInv_sub Γ hΓ w]
  have hq : ‖Γ w w‖ ≤ ‖Γ‖ * ‖w‖ ^ 2 :=
    (Γ.le_opNorm₂ w w).trans_eq (by ring)
  have hA : ‖Γ w (Γ w w)‖ ≤ ‖Γ‖ ^ 2 * ‖w‖ ^ 3 := by
    calc ‖Γ w (Γ w w)‖ ≤ ‖Γ‖ * ‖w‖ * ‖Γ w w‖ := Γ.le_opNorm₂ w _
      _ ≤ ‖Γ‖ * ‖w‖ * (‖Γ‖ * ‖w‖ ^ 2) := by gcongr
      _ = ‖Γ‖ ^ 2 * ‖w‖ ^ 3 := by ring
  have hB : ‖Γ (Γ w w) (Γ w w)‖ ≤ ‖Γ‖ ^ 3 * ‖w‖ ^ 4 := by
    calc ‖Γ (Γ w w) (Γ w w)‖ ≤ ‖Γ‖ * ‖Γ w w‖ * ‖Γ w w‖ := Γ.le_opNorm₂ _ _
      _ ≤ ‖Γ‖ * (‖Γ‖ * ‖w‖ ^ 2) * (‖Γ‖ * ‖w‖ ^ 2) := by gcongr
      _ = ‖Γ‖ ^ 3 * ‖w‖ ^ 4 := by ring
  have h2 : ‖(1 / 2 : 𝕜)‖ = 1 / 2 := by rw [norm_div, norm_one, RCLike.norm_ofNat]
  have h8 : ‖(1 / 8 : 𝕜)‖ = 1 / 8 := by rw [norm_div, norm_one, RCLike.norm_ofNat]
  calc ‖-((1 / 2 : 𝕜) • Γ w (Γ w w)) + (1 / 8 : 𝕜) • Γ (Γ w w) (Γ w w)‖
      ≤ ‖-((1 / 2 : 𝕜) • Γ w (Γ w w))‖ + ‖(1 / 8 : 𝕜) • Γ (Γ w w) (Γ w w)‖ := norm_add_le _ _
    _ = 1 / 2 * ‖Γ w (Γ w w)‖ + 1 / 8 * ‖Γ (Γ w w) (Γ w w)‖ := by
      rw [norm_neg, norm_smul, norm_smul, h2, h8]
    _ ≤ 1 / 2 * ‖Γ‖ ^ 2 * ‖w‖ ^ 3 + 1 / 8 * ‖Γ‖ ^ 3 * ‖w‖ ^ 4 := by linarith

/-- The derivative of `φ(z) = z + ½ Γ(z, z)` at any point `z` is
`h ↦ h + ½ (Γ(z, h) + Γ(h, z))`; no symmetry is needed. -/
theorem hasFDerivAt_normalChart_at (Γ : V →L[𝕜] V →L[𝕜] V) (z : V) :
    HasFDerivAt (normalChart Γ)
      (ContinuousLinearMap.id 𝕜 V + (1 / 2 : 𝕜) • (Γ z + Γ.flip z)) z := by
  have h := HasFDerivAt.add (hasFDerivAt_id z)
    (HasFDerivAt.const_smul (Γ.hasFDerivAt_of_bilinear (hasFDerivAt_id z) (hasFDerivAt_id z))
      (1 / 2 : 𝕜))
  have hf : normalChart Γ = id + (1 / 2 : 𝕜) • fun y => Γ (id y) (id y) := by
    funext y
    simp [normalChart]
  rw [hf]
  convert h using 1
  ext x
  simp

/-- The derivative of `ψ(w) = w − ½ Γ(w, w)` at any point `w` is
`h ↦ h − ½ (Γ(w, h) + Γ(h, w))`; no symmetry is needed. -/
theorem hasFDerivAt_normalChartInv_at (Γ : V →L[𝕜] V →L[𝕜] V) (w : V) :
    HasFDerivAt (normalChartInv Γ)
      (ContinuousLinearMap.id 𝕜 V - (1 / 2 : 𝕜) • (Γ w + Γ.flip w)) w := by
  have h := HasFDerivAt.sub (hasFDerivAt_id w)
    (HasFDerivAt.const_smul (Γ.hasFDerivAt_of_bilinear (hasFDerivAt_id w) (hasFDerivAt_id w))
      (1 / 2 : 𝕜))
  have hf : normalChartInv Γ = id - (1 / 2 : 𝕜) • fun y => Γ (id y) (id y) := by
    funext y
    simp [normalChartInv]
  rw [hf]
  convert h using 1
  ext x
  simp

/-- **First derivative of `φ` at the centre.** `φ(z) = z + ½ Γ(z, z)` has derivative the
identity at `0`, since the quadratic term has zero derivative there. Hence `w = φ(z)` is a
chart near `p` with `∂w/∂z(p) = id`. -/
theorem hasFDerivAt_normalChart (Γ : V →L[𝕜] V →L[𝕜] V) :
    HasFDerivAt (normalChart Γ) (ContinuousLinearMap.id 𝕜 V) 0 := by
  simpa using hasFDerivAt_normalChart_at Γ 0

/-- **First derivative of `ψ` at the centre.** `ψ(w) = w − ½ Γ(w, w)` has derivative the
identity at `0`; this is the fact `∂z/∂w(p) = id` used in the transformation law. -/
theorem hasFDerivAt_normalChartInv (Γ : V →L[𝕜] V →L[𝕜] V) :
    HasFDerivAt (normalChartInv Γ) (ContinuousLinearMap.id 𝕜 V) 0 := by
  simpa using hasFDerivAt_normalChartInv_at Γ 0

/-- For symmetric `Γ` the derivative of `ψ` at `w` is `id − Γ(w, ·)`. -/
theorem fderiv_normalChartInv (Γ : V →L[𝕜] V →L[𝕜] V) (hΓ : ∀ x y, Γ x y = Γ y x) :
    fderiv 𝕜 (normalChartInv Γ) = fun w => ContinuousLinearMap.id 𝕜 V - Γ w := by
  funext w
  rw [(hasFDerivAt_normalChartInv_at Γ w).fderiv]
  ext x
  simp [hΓ x w]
  module

/-- **Second derivative of `ψ` at the centre.** For symmetric `Γ`,
`D²ψ(0)(x, y) = −Γ(x, y)`, i.e. `∂_{w_a} ∂_{w_b} z^ℓ(p) = −Γ^ℓ_{ab}(p)`. Symmetry is used to
write `Dψ(w) = id − Γ(w, ·)`; without it the second derivative would be `−½(Γ(x, y) + Γ(y, x))`
(not proved here). -/
theorem fderiv_fderiv_normalChartInv (Γ : V →L[𝕜] V →L[𝕜] V) (hΓ : ∀ x y, Γ x y = Γ y x)
    (x y : V) :
    fderiv 𝕜 (fderiv 𝕜 (normalChartInv Γ)) 0 x y = -Γ x y := by
  rw [fderiv_normalChartInv Γ hΓ]
  have h : HasFDerivAt (fun w => ContinuousLinearMap.id 𝕜 V - Γ w) (0 - Γ) 0 :=
    HasFDerivAt.sub (hasFDerivAt_const _ _) Γ.hasFDerivAt
  rw [h.fderiv]
  simp

/-- **Cancellation in the transformation law.** For symmetric `Γ`,
`D²ψ(0)(x, y) + Γ(x, y) = 0`: in
`∇_{∂_{w_a}} ∂_{w_b}(p) = Σ_ℓ (∂_{w_a} ∂_{w_b} z^ℓ(p) + Γ^ℓ_{ab}(p)) ∂_{z^ℓ}` the two terms
cancel, so the connection coefficients in the `w` coordinates vanish at `p`. (The
transformation law itself is not proved here.) -/
theorem fderiv_fderiv_normalChartInv_add (Γ : V →L[𝕜] V →L[𝕜] V) (hΓ : ∀ x y, Γ x y = Γ y x)
    (x y : V) :
    fderiv 𝕜 (fderiv 𝕜 (normalChartInv Γ)) 0 x y + Γ x y = 0 := by
  rw [fderiv_fderiv_normalChartInv Γ hΓ, neg_add_cancel]

/-- **First derivatives of the metric vanish at the centre.** Suppose `D x y z` is the
derivative of the metric `g` at `p` in the `w` coordinates, and metric compatibility gives
`D x y z = g(∇_x y, z) + g(y, ∇_x z)` with the connection coefficient at `p` equal to
`∇_x y = D²ψ(0)(x, y) + Γ(x, y)` (both supplied as the hypothesis `hD`; the compatibility law is
not proved here). If `g` vanishes when either argument is `0` (`hg₁`, `hg₂`, true for any
bilinear or sesquilinear form), then `D = 0`, because the connection coefficients vanish by
`fderiv_fderiv_normalChartInv_add` (which uses the symmetry `hΓ`). -/
theorem metricDeriv_eq_zero (Γ : V →L[𝕜] V →L[𝕜] V) (hΓ : ∀ x y, Γ x y = Γ y x)
    (g : V → V → 𝕜) (hg₁ : ∀ y, g 0 y = 0) (hg₂ : ∀ y, g y 0 = 0) (D : V → V → V → 𝕜)
    (hD : ∀ x y z, D x y z =
      g (fderiv 𝕜 (fderiv 𝕜 (normalChartInv Γ)) 0 x y + Γ x y) z +
        g y (fderiv 𝕜 (fderiv 𝕜 (normalChartInv Γ)) 0 x z + Γ x z))
    (x y z : V) : D x y z = 0 := by
  rw [hD, fderiv_fderiv_normalChartInv_add Γ hΓ, fderiv_fderiv_normalChartInv_add Γ hΓ, hg₁,
    hg₂, add_zero]

end Chart

end RicciFlow.Complex.KahlerClosednessNormal
