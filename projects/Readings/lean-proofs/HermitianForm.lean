/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Analysis.Complex.Basic

/-! # Hermitian metrics and positive (1,1)-forms at one point

Source: Differential Geometry Stacks, `hermitian-metrics.html`, sections `#hermitian`,
`#kahler-condition`, `#recover-from-positive-form`.

Let `V` be a real vector space with a linear complex structure `J`, so `J (J u) = -u`.
Let `g` be a symmetric real bilinear form with `g (J u) (J v) = g u v`.

* (a) The fundamental form `ω u v = g (J u) v` is alternating, `ω u (J v) = g u v`, and
  `ω (J u) (J v) = ω u v`.
* (b) For any inner product `g₀`, the average `½ (g₀ u v + g₀ (J u) (J v))` is a
  `J`-invariant inner product.
* (c) Conversely, an alternating `J`-invariant form `η` with `η u (J u) > 0` for `u ≠ 0`
  gives the `J`-invariant inner product `g_η u v = η u (J v)`, whose fundamental form is
  `η`; the two constructions are inverse.
* (d) `h = g - i ω` is complex linear in the first slot for `(a + i b) • u = a u + b J u`,
  conjugate linear in the second, and conjugate symmetric. If `g` is also positive
  definite, then `h u u = g u u > 0` for `u ≠ 0`. Symmetry and `J`-invariance alone do not
  give this: on `ℝ²` with the quarter turn, `g = -⟨·,·⟩` has `h u u = -|u|²`.

Sign convention: `ω u v = g (J u) v`, so `ω u (J u) = g u u`; on `ℂ` with `J = i` and the
Euclidean metric, `ω` is the standard area form `dx ∧ dy`.
-/

namespace RicciFlow.Complex.HermitianForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The fundamental form `ω u v = g (J u) v` of a bilinear form `g` and an endomorphism `J`. -/
def kahlerForm (g : LinearMap.BilinForm ℝ V) (J : V →ₗ[ℝ] V) : LinearMap.BilinForm ℝ V :=
  g ∘ₗ J

/-- The `J`-average `½ (g₀ u v + g₀ (J u) (J v))` of a bilinear form `g₀`. -/
noncomputable def averageMetric (g₀ : LinearMap.BilinForm ℝ V) (J : V →ₗ[ℝ] V) :
    LinearMap.BilinForm ℝ V :=
  (1 / 2 : ℝ) • (g₀ + g₀.compl₁₂ J J)

/-- The bilinear form `g_η u v = η u (J v)` recovered from a two-form `η`. -/
def metricOfForm (η : LinearMap.BilinForm ℝ V) (J : V →ₗ[ℝ] V) : LinearMap.BilinForm ℝ V :=
  η.compl₂ J

/-- The complex-valued form `h u v = g u v - i ω u v`, where `ω u v = g (J u) v`. -/
noncomputable def hermitianForm (g : LinearMap.BilinForm ℝ V) (J : V →ₗ[ℝ] V) (u v : V) : ℂ :=
  (g u v : ℂ) - Complex.I * (g (J u) v)

theorem kahlerForm_apply (g : LinearMap.BilinForm ℝ V) (J : V →ₗ[ℝ] V) (u v : V) :
    kahlerForm g J u v = g (J u) v := rfl

theorem averageMetric_apply (g₀ : LinearMap.BilinForm ℝ V) (J : V →ₗ[ℝ] V) (u v : V) :
    averageMetric g₀ J u v = (g₀ u v + g₀ (J u) (J v)) / 2 := by
  simp [averageMetric, LinearMap.compl₁₂_apply]
  ring

theorem metricOfForm_apply (η : LinearMap.BilinForm ℝ V) (J : V →ₗ[ℝ] V) (u v : V) :
    metricOfForm η J u v = η u (J v) := rfl

/-- For a symmetric `J`-invariant `g`, `g u (J v) = - g (J u) v`: `J` is `g`-skew. -/
theorem apply_J_right {J : V →ₗ[ℝ] V} (hJ : ∀ u, J (J u) = -u) {g : LinearMap.BilinForm ℝ V}
    (hinv : ∀ u v, g (J u) (J v) = g u v) (u v : V) : g u (J v) = - g (J u) v := by
  have h := hinv u (J v)
  rw [hJ, map_neg] at h
  linarith

/-- An alternating form is skew: `η u v = - η v u`. -/
theorem skew_of_alt {η : LinearMap.BilinForm ℝ V} (halt : ∀ u, η u u = 0) (u v : V) :
    η u v = - η v u := by
  have h := halt (u + v)
  simp only [map_add, LinearMap.add_apply, halt u, halt v] at h
  linarith

/-- (a) For a symmetric `g` with `g (J u) (J v) = g u v`, the fundamental form
`ω u v = g (J u) v` is alternating (uses symmetry and `J² = -1`), satisfies
`ω u (J v) = g u v` (uses invariance), and is `J`-invariant (uses `J² = -1`). -/
theorem kahlerForm_identities (J : V →ₗ[ℝ] V) (hJ : ∀ u, J (J u) = -u)
    (g : LinearMap.BilinForm ℝ V) (hsymm : ∀ u v, g u v = g v u)
    (hinv : ∀ u v, g (J u) (J v) = g u v) :
    (∀ u, kahlerForm g J u u = 0) ∧ (∀ u v, kahlerForm g J u (J v) = g u v) ∧
      (∀ u v, kahlerForm g J (J u) (J v) = kahlerForm g J u v) := by
  refine ⟨fun u => ?_, fun u v => ?_, fun u v => ?_⟩
  · rw [kahlerForm_apply]
    have h := apply_J_right hJ hinv u u
    rw [hsymm u (J u)] at h
    linarith
  · rw [kahlerForm_apply, hinv]
  · rw [kahlerForm_apply, kahlerForm_apply, hJ, map_neg, LinearMap.neg_apply,
      apply_J_right hJ hinv, neg_neg]

/-- (b) Averaging an inner product `g₀` over `J` gives a `J`-invariant inner product:
`½ (g₀ u v + g₀ (J u) (J v))` is symmetric (from symmetry of `g₀`), positive definite (from
positivity of `g₀` at `u`, and `g₀ (J u) (J u) ≥ 0`), and `J`-invariant (from `J² = -1`). -/
theorem averageMetric_compatible (J : V →ₗ[ℝ] V) (hJ : ∀ u, J (J u) = -u)
    (g₀ : LinearMap.BilinForm ℝ V) (hsymm : ∀ u v, g₀ u v = g₀ v u)
    (hpos : ∀ u, u ≠ 0 → 0 < g₀ u u) :
    (∀ u v, averageMetric g₀ J u v = averageMetric g₀ J v u) ∧
      (∀ u, u ≠ 0 → 0 < averageMetric g₀ J u u) ∧
      (∀ u v, averageMetric g₀ J (J u) (J v) = averageMetric g₀ J u v) := by
  refine ⟨fun u v => ?_, fun u hu => ?_, fun u v => ?_⟩
  · rw [averageMetric_apply, averageMetric_apply, hsymm u v, hsymm (J u) (J v)]
  · rw [averageMetric_apply]
    have h1 := hpos u hu
    have h2 : 0 ≤ g₀ (J u) (J u) := by
      by_cases h : J u = 0
      · simp [h]
      · exact (hpos _ h).le
    linarith
  · rw [averageMetric_apply, averageMetric_apply, hJ, hJ]
    simp only [map_neg, LinearMap.neg_apply, neg_neg]
    ring

/-- (c) An alternating `J`-invariant form `η` with `η u (J u) > 0` for `u ≠ 0` gives the
inner product `g_η u v = η u (J v)`. It is symmetric (alternation, invariance, `J² = -1`),
positive definite (the positivity hypothesis), `J`-invariant (invariance of `η`), and its
fundamental form `g_η (J u) v` is `η` again (invariance of `η`). -/
theorem metricOfForm_compatible (J : V →ₗ[ℝ] V) (hJ : ∀ u, J (J u) = -u)
    (η : LinearMap.BilinForm ℝ V) (halt : ∀ u, η u u = 0)
    (hinv : ∀ u v, η (J u) (J v) = η u v) (hpos : ∀ u, u ≠ 0 → 0 < η u (J u)) :
    (∀ u v, metricOfForm η J u v = metricOfForm η J v u) ∧
      (∀ u, u ≠ 0 → 0 < metricOfForm η J u u) ∧
      (∀ u v, metricOfForm η J (J u) (J v) = metricOfForm η J u v) ∧
      kahlerForm (metricOfForm η J) J = η := by
  refine ⟨fun u v => ?_, fun u hu => hpos u hu, fun u v => ?_, ?_⟩
  · rw [metricOfForm_apply, metricOfForm_apply, skew_of_alt halt v (J u), ← hinv (J u) v, hJ,
      map_neg, LinearMap.neg_apply, neg_neg]
  · rw [metricOfForm_apply, metricOfForm_apply, hinv]
  · refine LinearMap.ext fun u => LinearMap.ext fun v => ?_
    rw [kahlerForm_apply, metricOfForm_apply, hinv]

/-- (c, converse) For a `J`-invariant `g`, recovering a metric from the fundamental form
`ω u v = g (J u) v` returns `g`: `ω u (J v) = g (J u) (J v) = g u v`. -/
theorem metricOfForm_kahlerForm (J : V →ₗ[ℝ] V) (g : LinearMap.BilinForm ℝ V)
    (hinv : ∀ u v, g (J u) (J v) = g u v) : metricOfForm (kahlerForm g J) J = g := by
  refine LinearMap.ext fun u => LinearMap.ext fun v => ?_
  rw [metricOfForm_apply, kahlerForm_apply, hinv]

/-- (d) For a `J`-invariant inner product `g`, `h = g - i ω` with `ω u v = g (J u) v` is a
positive Hermitian form for the complex structure `(a + i b) • u = a u + b J u`: additive,
complex linear in the first slot, conjugate linear in the second, conjugate symmetric, and
`h u u = g u u` is real and positive for `u ≠ 0` (only here is positivity of `g` used). -/
theorem hermitianForm_positive (J : V →ₗ[ℝ] V) (hJ : ∀ u, J (J u) = -u)
    (g : LinearMap.BilinForm ℝ V) (hsymm : ∀ u v, g u v = g v u)
    (hinv : ∀ u v, g (J u) (J v) = g u v) (hpos : ∀ u, u ≠ 0 → 0 < g u u) :
    (∀ u u' v, hermitianForm g J (u + u') v = hermitianForm g J u v + hermitianForm g J u' v) ∧
      (∀ (a b : ℝ) u v, hermitianForm g J (a • u + b • J u) v =
        (↑a + ↑b * Complex.I) * hermitianForm g J u v) ∧
      (∀ (a b : ℝ) u v, hermitianForm g J u (a • v + b • J v) =
        (↑a - ↑b * Complex.I) * hermitianForm g J u v) ∧
      (∀ u v, hermitianForm g J v u = (starRingEnd ℂ) (hermitianForm g J u v)) ∧
      (∀ u, u ≠ 0 → (hermitianForm g J u u).im = 0 ∧ 0 < (hermitianForm g J u u).re) := by
  have hskew := apply_J_right hJ hinv
  have halt : ∀ u, g (J u) u = 0 := fun u => by
    have h := hskew u u
    rw [hsymm u (J u)] at h
    linarith
  refine ⟨fun u u' v => ?_, fun a b u v => ?_, fun a b u v => ?_, fun u v => ?_,
    fun u hu => ?_⟩
  · simp only [hermitianForm, map_add, LinearMap.add_apply]
    push_cast
    ring
  · apply Complex.ext <;>
      simp [hermitianForm, map_add, map_smul, hJ]
    ring
  · apply Complex.ext <;>
      simp [hermitianForm, map_add, map_smul, hskew, hJ] <;> ring
  · apply Complex.ext <;>
      simp [hermitianForm, hsymm v u, hsymm (J v) u, hskew]
  · simp [hermitianForm, halt, hpos u hu]

end RicciFlow.Complex.HermitianForm
