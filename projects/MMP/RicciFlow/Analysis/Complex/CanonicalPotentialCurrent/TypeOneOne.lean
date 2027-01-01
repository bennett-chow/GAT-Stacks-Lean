/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Air Fable, Claude-assisted)
-/
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.Support
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Output 2(b): the canonical potential current has type (1,1)

Parent unit L1b (project review; parent-owned L1 material).

* `det_canonicalJ`: the real determinant of `Jₓ = i·` is `1`, because it equals
  `Algebra.norm ℝ (det_ℂ (i·)) = |i^d|² = 1`.
* `jPullback_eq_self_of_basis`: `J^*` is the identity on top-degree forms (`det J = 1`).
* `jPullback_eq_self_of_isClosedReal11`: `J^*θ = θ` for a `J`-invariant 2-form.
* `formDdc_jPullback`: `ddᶜ` commutes with `J^*`. This follows from the S5 core
  `jPullback_exteriorDerivative_twist` and `J^*J^* = (-1)^k`.
* `currentValue_jPullback`: the Output 2(b) clause `T(J^*η) = T(η)`. Both integrands are top-degree
  `J^*`-images: `θ ∧ J^*η = J^*(θ ∧ η)` and `ddᶜ(J^*η) = J^*(ddᶜη)`.
-/

noncomputable section

open Set Filter MeasureTheory Bundle IsManifold ContinuousAlternatingMap
open scoped Manifold ContDiff Topology

namespace ComplexManifold.PotentialCurrent

open DifferentialGeometry
open DifferentialGeometry.DifferentialForm (exteriorDerivative wedge)

universe uE uM

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

attribute [local instance] ComplexManifold.realIsManifold

variable (hJ : JPullbackSmoothStatement (E := E) (M := M))

/-- The canonical complex structure at `x`, as a real linear endomorphism of the model `E`. -/
def jLin (x : M) : E →ₗ[ℝ] E := ((show E →L[ℝ] E from J (E := E) (M := M) x) : E →ₗ[ℝ] E)

/-- The real determinant of the canonical complex structure is `1`. -/
theorem det_canonicalJ [FiniteDimensional ℂ E] (x : M) :
    LinearMap.det (jLin (E := E) (M := M) x) = 1 := by
  have hJ0 : jLin (E := E) (M := M) x =
      (Complex.I • LinearMap.id : E →ₗ[ℂ] E).restrictScalars ℝ := by
    ext v
    simp only [LinearMap.restrictScalars_apply, LinearMap.smul_apply, LinearMap.id_apply]
    exact canonicalJ_isComplexI x v
  rw [hJ0, LinearMap.det_restrictScalars, LinearMap.det_smul, LinearMap.det_id, mul_one, map_pow,
    Algebra.norm_complex_apply, Complex.normSq_I, one_pow]

/-- On the model, a top-degree alternating map is invariant under any `f` with `det f = 1`. -/
theorem alternating_top_comp_of_det_one {N : ℕ} (b : Module.Basis (Fin N) ℝ E)
    (A : E [⋀^Fin N]→ₗ[ℝ] ℝ) (f : E →ₗ[ℝ] E) (hf : LinearMap.det f = 1) (w : Fin N → E) :
    A (f ∘ w) = A w := by
  rw [AlternatingMap.eq_smul_basis_det (e := b) (f := A), AlternatingMap.smul_apply,
    AlternatingMap.smul_apply, Module.Basis.det_comp, hf, one_mul]

/-- `J^*` is the identity on forms of top degree. -/
theorem jPullback_eq_self_of_basis [FiniteDimensional ℂ E] {N : ℕ}
    (b : Module.Basis (Fin N) ℝ E) (τ : Form E M N) : jPullback hJ τ = τ := by
  apply ContMDiffSection.ext
  intro x
  ext v
  exact alternating_top_comp_of_det_one b (τ x : E [⋀^Fin N]→L[ℝ] ℝ).toAlternatingMap
    (jLin (E := E) (M := M) x) (det_canonicalJ x) v

/-- `J^*θ = θ` for a `J`-invariant 2-form. -/
theorem jPullback_eq_self_of_isClosedReal11 {θ : Form E M 2} (hθ : IsClosedReal11 θ) :
    jPullback hJ θ = θ := by
  apply ContMDiffSection.ext
  intro x
  ext v
  have hv : v = ![v 0, v 1] := by
    funext i
    fin_cases i <;> rfl
  have hJv : (fun i => J (E := E) (M := M) x (v i)) = ![J x (v 0), J x (v 1)] := by
    funext i
    fin_cases i <;> rfl
  change θ x (fun i => J (E := E) (M := M) x (v i)) = θ x v
  rw [hJv, hθ.2 x (v 0) (v 1), ← hv]

/-- `ddᶜ` commutes with `J^*`. -/
theorem formDdc_jPullback {k : ℕ} (η : Form E M k) :
    formDdc hJ (jPullback hJ η) = jPullback hJ (formDdc hJ η) := by
  have htw := jPullback_exteriorDerivative_twist hJ (jPullback hJ η)
  simp only [formDdc, formDc, jPullback_smul, DifferentialForm.exteriorDerivative_smul,
    jPullback_jPullback, htw]

/-- **Output 2(b).** The current has type (1,1): `T(J^*η) = T(η)`. -/
theorem currentValue_jPullback [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    {n m : ℕ}
    (b : Module.Basis (Fin (n * 2)) ℝ E) (hm : m + 2 = n * 2) {θ : Form E M 2}
    (hθ : IsClosedReal11 θ) (φ : M → ℝ) (η : Form E M m) :
    currentValue hJ b hm θ φ (jPullback hJ η) = currentValue hJ b hm θ φ η := by
  have h1 : castForm (by omega : 2 + m = n * 2) (wedge θ (jPullback hJ η)) =
      castForm (by omega : 2 + m = n * 2) (wedge θ η) := by
    conv_lhs => rw [← jPullback_eq_self_of_isClosedReal11 hJ hθ]
    rw [← jPullback_wedge, ← jPullback_castForm, jPullback_eq_self_of_basis hJ b]
  have h2 : castForm hm (formDdc hJ (jPullback hJ η)) = castForm hm (formDdc hJ η) := by
    rw [formDdc_jPullback, ← jPullback_castForm, jPullback_eq_self_of_basis hJ b]
  unfold currentValue
  rw [h1, h2]

end ComplexManifold.PotentialCurrent
