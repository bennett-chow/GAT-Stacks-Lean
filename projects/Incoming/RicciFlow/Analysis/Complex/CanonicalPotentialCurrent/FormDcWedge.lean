/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Air Fable, Claude-assisted)
-/
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.TypeOneOne

/-!
# `dᶜ` against smooth functions: the two top-degree wedge identities (parent L1b R13, R14)

* R14 `castForm_wedge_manifoldDdc_jPullback`: `ddᶜφ` is `J`-invariant. By `formDdc_ofFunction`,
  `formDdc_jPullback` and `J^*` being trivial in degree `0`, `ddᶜφ ∧ J^*η` is the top-degree form
  `J^*(ddᶜφ ∧ η)`, so it equals `ddᶜφ ∧ η`.
* R13 `castForm_differentialWedge_formDc`: the transpose identity at top degree
  `dφ ∧ dᶜη = -dᶜφ ∧ d(J^*η)`. Its ingredients:
  - `dᶜη = c • J^* d J^*η` with `c = (-1)^(m+1)/2`;
  - `dφ = -J^*J^*dφ` on 1-forms;
  - `J^*` is trivial at top degree;
  - `dᶜφ = -(1/2) • J^*dφ`;
  - `m` is even.
-/

noncomputable section

open Set Filter MeasureTheory Bundle IsManifold ContinuousAlternatingMap
open scoped Manifold ContDiff Topology

namespace ComplexManifold.PotentialCurrent

open DifferentialGeometry
open DifferentialGeometry.DifferentialForm (exteriorDerivative wedge)
open DifferentialGeometry.ComplexDifferential (manifoldDc manifoldDdc)

universe uE uM

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

attribute [local instance] ComplexManifold.realIsManifold

variable (hJ : JPullbackSmoothStatement (E := E) (M := M))

/-- `ddᶜφ` is `J`-invariant. -/
theorem jPullback_manifoldDdc [FiniteDimensional ℂ E] (φ : M → ℝ)
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ φ) :
    jPullback hJ (manifoldDdc (J (E := E) (M := M)) φ hφ) =
      manifoldDdc (J (E := E) (M := M)) φ hφ := by
  rw [← formDdc_ofFunction hJ φ hφ, ← formDdc_jPullback, jPullback_zero_degree]

/-- R14: at top degree, `ddᶜφ ∧ J^*η = ddᶜφ ∧ η`. -/
theorem castForm_wedge_manifoldDdc_jPullback [FiniteDimensional ℂ E] {n m : ℕ}
    (b : Module.Basis (Fin (n * 2)) ℝ E) (h : 2 + m = n * 2) (φ : M → ℝ)
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ φ) (η : Form E M m) :
    castForm h (wedge (manifoldDdc (J (E := E) (M := M)) φ hφ) (jPullback hJ η)) =
      castForm h (wedge (manifoldDdc (J (E := E) (M := M)) φ hφ) η) := by
  conv_lhs => rw [← jPullback_manifoldDdc hJ φ hφ]
  rw [← jPullback_wedge, ← jPullback_castForm, jPullback_eq_self_of_basis hJ b]

/-- `dᶜφ = -(1/2) • J^* dφ` (production `manifoldDc` through `formDc_ofFunction`). -/
theorem manifoldDc_eq_smul_jPullback [FiniteDimensional ℂ E] (φ : M → ℝ)
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ φ) :
    manifoldDc (J (E := E) (M := M)) φ hφ =
      (-(1 / 2 : ℝ)) • jPullback hJ (exteriorDerivative (DifferentialForm.ofFunction φ hφ)) := by
  rw [← formDc_ofFunction hJ φ hφ]
  unfold formDc
  rw [jPullback_zero_degree]
  norm_num

/-- R13: at top degree, `dφ ∧ dᶜη = -(dᶜφ ∧ d(J^*η))`. -/
theorem castForm_differentialWedge_formDc [FiniteDimensional ℂ E] {n m : ℕ}
    (b : Module.Basis (Fin (n * 2)) ℝ E) (hm : m + 2 = n * 2) (φ : M → ℝ)
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ φ) (η : Form E M m) :
    castForm (by omega : m + 1 + 1 = n * 2)
        (DifferentialForm.differentialWedge (⟨φ, hφ⟩ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (formDc hJ η)) =
      -castForm (by omega : 1 + (m + 1) = n * 2)
        (wedge (manifoldDc (J (E := E) (M := M)) φ hφ) (exteriorDerivative (jPullback hJ η))) := by
  set du := exteriorDerivative (DifferentialForm.ofFunction φ hφ) with hdu
  set β := exteriorDerivative (jPullback hJ η) with hβ
  have hev : (-1 : ℝ) ^ (m + 1) = -1 := by
    have : Even m := ⟨n - 1, by omega⟩
    rw [pow_succ, this.neg_one_pow, one_mul]
  -- unfold `differentialWedge` (a `finCongr` reindex, i.e. a cast) and `formDc`
  have hL : castForm (by omega : m + 1 + 1 = n * 2)
        (DifferentialForm.differentialWedge (⟨φ, hφ⟩ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (formDc hJ η)) =
      castForm (by omega : 0 + 1 + (m + 1) = n * 2)
        ((((-1 : ℝ) ^ (m + 1)) / 2) • wedge du (jPullback hJ β)) := by
    change castForm _ (castForm (by omega : 0 + 1 + (m + 1) = m + 1 + 1)
      (wedge du ((((-1 : ℝ) ^ (m + 1)) / 2) • jPullback hJ β))) = _
    rw [castForm_castForm, DifferentialForm.wedge_smul]
  -- `du = -J^*J^* du`, then `du ∧ J^*β = -J^*(J^*du ∧ β)`, trivial at top degree
  have hJJ : wedge du (jPullback hJ β) = -jPullback hJ (wedge (jPullback hJ du) β) := by
    rw [jPullback_wedge, jPullback_jPullback, DifferentialForm.smul_wedge]
    simp
  have htop : castForm (by omega : 0 + 1 + (m + 1) = n * 2)
        (jPullback hJ (wedge (jPullback hJ du) β)) =
      castForm (by omega : 0 + 1 + (m + 1) = n * 2) (wedge (jPullback hJ du) β) := by
    rw [← jPullback_castForm, jPullback_eq_self_of_basis hJ b]
  rw [hL, hJJ, smul_neg, castForm_neg, castForm_smul, htop, manifoldDc_eq_smul_jPullback hJ φ hφ,
    DifferentialForm.smul_wedge, castForm_smul, hev]
  norm_num
  rfl

end ComplexManifold.PotentialCurrent
