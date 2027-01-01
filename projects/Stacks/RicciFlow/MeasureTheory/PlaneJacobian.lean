/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic


/-! # The Jacobian of a linear map along a plane, and its measurability in the plane

Source: Differential Geometry Stacks Project, Geometric Measure Theory, `plane-jacobian#first`
and `plane-jacobian#valid`.

Let `E` be a finite-dimensional real inner product space, `P ⊆ E` a linear subspace of
dimension `m`, and `A : E → E` linear. The *`m`-dimensional Jacobian* `J_P(A)` is the factor by
which `A` multiplies `m`-dimensional area on `P`:
`J_P(A) = normDet(A ∘ ι_P) = √det(⟨A eᵢ, A eⱼ⟩)` for any orthonormal basis `e` of `P`, where
`ι_P : P → E` is the inclusion. This is the factor in Mathlib's linear area formula
`LinearMap.hausdorffMeasure_image`. Let `Q = π_P` be the orthogonal projection of `E` onto `P`,
viewed as a map `E → E`, and `A*` the adjoint. We prove:

* **Projection formula.** `J_P(A)² = det(Q A*A Q + 1 - Q)`. In the splitting `E = P ⊕ P^⊥` the
  map `Q A*A Q + 1 - Q` is block diagonal, equal to the compression `π_P A*A ι_P` on `P` and to
  the identity on `P^⊥`; its determinant is `det(π_P A*A ι_P) = det((A ι_P)*(A ι_P)) = J_P(A)²`.
* **Continuity.** `(Q, A) ↦ √det(Q A*A Q + 1 - Q)` is continuous on pairs of operators, since
  it is the square root of a polynomial in the entries of `Q`, `A` and `A*`. Hence
  `J_P(A)` is jointly continuous in `(π_P, A)`.
* **Measurability on the Grassmannian.** Topologize `Gr_m = {P : dim P = m}` by pulling back the
  operator topology along `P ↦ π_P`. Then `P ↦ J_P(A)` is continuous, hence Borel measurable.
  In the first variation of a varifold this applies with `A = 1 + s DX(x)`.
* **Values.** `J_P(1) = 1`; `J_E(A) = |det A|` when `P = E`; `J_P(A) = 1` when `A` is a linear
  isometry (for example a rotation).

The first-variation derivative itself (`plane-jacobian#first`) is not proved here.
-/

namespace RicciFlow.MeasureTheory.PlaneJacobian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The `m`-dimensional Jacobian `J_P(A)` of a linear map `A : E → E` along a subspace `P`,
`m = dim P`: the area factor `normDet(A ∘ ι_P) = √det(⟨A eᵢ, A eⱼ⟩)`, computed with any
orthonormal basis `e` of `P`. It is nonnegative and vanishes exactly when `A` is not injective
on `P`. -/
noncomputable def planeJacobian (P : Submodule ℝ E) (A : E →L[ℝ] E) : ℝ :=
  LinearMap.normDet ((A : E →ₗ[ℝ] E) ∘ₗ P.subtype)

/-- The Jacobian written through an operator `Q` in place of the projection:
`√det(Q A*A Q + 1 - Q)`, with `A*` the adjoint of `A`. For `Q = π_P` this is `J_P(A)`
(`planeJacobian_eq_projJacobian`). It is defined for every pair of operators, so that its
continuity can be stated on the whole operator space. -/
noncomputable def projJacobian (Q A : E →L[ℝ] E) : ℝ :=
  √(Q ∘L (ContinuousLinearMap.adjoint A ∘L A) ∘L Q + 1 - Q).det

/-- Block determinant. For an operator `B` on `E` and a subspace `P` with projection `Q = π_P`,
`det_E(Q B Q + 1 - Q) = det_P(π_P B ι_P)`. Under `E ≅ P × P^⊥` the left operator becomes
`(π_P B ι_P) × id`, since `Q` fixes `P` and kills `P^⊥`. -/
theorem det_compression (P : Submodule ℝ E) (B : E →L[ℝ] E) :
    (P.starProjection ∘L B ∘L P.starProjection + 1 - P.starProjection).det =
      LinearMap.det ((P.orthogonalProjectionOnto ∘L B ∘L P.subtypeL : P →L[ℝ] P) :
        P →ₗ[ℝ] P) := by
  set T : E →L[ℝ] E := P.starProjection ∘L B ∘L P.starProjection + 1 - P.starProjection
  set f : P →ₗ[ℝ] P := ((P.orthogonalProjectionOnto ∘L B ∘L P.subtypeL : P →L[ℝ] P) :
    P →ₗ[ℝ] P)
  set e := P.prodEquivOfIsCompl Pᗮ P.isCompl_orthogonal
  have h : (T : E →ₗ[ℝ] E) ∘ₗ (e : P × Pᗮ →ₗ[ℝ] E) =
      (e : P × Pᗮ →ₗ[ℝ] E) ∘ₗ LinearMap.prodMap f LinearMap.id := by
    apply LinearMap.prod_ext
    · ext p
      simp [T, f, e, Submodule.starProjection_mem_subspace_eq_self]
    · ext q
      have hq : P.starProjection (q : E) = 0 :=
        (Submodule.starProjection_apply_eq_zero_iff P).mpr q.2
      simp [T, f, e, hq]
  have key : (T : E →ₗ[ℝ] E) =
      (e : P × Pᗮ →ₗ[ℝ] E) ∘ₗ LinearMap.prodMap f LinearMap.id ∘ₗ (e.symm : E →ₗ[ℝ] P × Pᗮ) := by
    ext x
    have := LinearMap.congr_fun h (e.symm x)
    simpa using this
  rw [ContinuousLinearMap.det, key, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id,
    mul_one]

/-- **Projection formula** (`plane-jacobian#valid`). With `Q = π_P` and `A*` the adjoint,
`J_P(A)² = det(Q A*A Q + 1 - Q)`. The proof combines Mathlib's
`J_P(A)² = det((A ι_P)*(A ι_P))`, the adjoint identity `ι_P* = π_P`, and `det_compression`. -/
theorem planeJacobian_sq (P : Submodule ℝ E) (A : E →L[ℝ] E) :
    planeJacobian P A ^ 2 =
      (P.starProjection ∘L (ContinuousLinearMap.adjoint A ∘L A) ∘L P.starProjection + 1
        - P.starProjection).det := by
  rw [det_compression]
  have h := ContinuousLinearMap.normDet_sq (A ∘L P.subtypeL)
  rw [ContinuousLinearMap.adjoint_comp, Submodule.adjoint_subtypeL] at h
  simp only [RCLike.ofReal_real_eq_id, id_eq] at h
  change (↑(A ∘L P.subtypeL) : P →ₗ[ℝ] E).normDet ^ 2 = _
  rw [h]
  rfl

/-- `J_P(A) = √det(π_P A*A π_P + 1 - π_P)`. This uses `J_P(A) ≥ 0` to take the square root of
`planeJacobian_sq`. -/
theorem planeJacobian_eq_projJacobian (P : Submodule ℝ E) (A : E →L[ℝ] E) :
    planeJacobian P A = projJacobian P.starProjection A := by
  have h0 : 0 ≤ planeJacobian P A := LinearMap.normDet_nonneg _
  rw [projJacobian, ← planeJacobian_sq, Real.sqrt_sq h0]

/-- **Continuity.** `(Q, A) ↦ √det(Q A*A Q + 1 - Q)` is jointly continuous. Composition,
the adjoint (an isometry of the operator space) and the determinant (finite dimension) are
continuous, and so is the square root. -/
theorem continuous_projJacobian :
    Continuous fun p : (E →L[ℝ] E) × (E →L[ℝ] E) => projJacobian p.1 p.2 := by
  have h2 : Continuous fun p : (E →L[ℝ] E) × (E →L[ℝ] E) => ContinuousLinearMap.adjoint p.2 :=
    (ContinuousLinearMap.adjoint : (E →L[ℝ] E) ≃ₗᵢ⋆[ℝ] (E →L[ℝ] E)).continuous.comp
      continuous_snd
  have hT : Continuous fun p : (E →L[ℝ] E) × (E →L[ℝ] E) =>
      p.1 ∘L (ContinuousLinearMap.adjoint p.2 ∘L p.2) ∘L p.1 + 1 - p.1 :=
    ((continuous_fst.clm_comp ((h2.clm_comp continuous_snd).clm_comp continuous_fst)).add
      continuous_const).sub continuous_fst
  exact (ContinuousLinearMap.continuous_det.comp hT).sqrt

/-- For a family of planes `q x` whose projections `π_{q x}` depend continuously on `x`, and
continuous operators `A x`, the Jacobian `x ↦ J_{q x}(A x)` is continuous. -/
theorem continuous_planeJacobian_comp {X : Type*} [TopologicalSpace X] (q : X → Submodule ℝ E)
    (A : X → E →L[ℝ] E) (hq : Continuous fun x => (q x).starProjection) (hA : Continuous A) :
    Continuous fun x => planeJacobian (q x) (A x) := by
  have h : (fun x => planeJacobian (q x) (A x)) =
      (fun p : (E →L[ℝ] E) × (E →L[ℝ] E) => projJacobian p.1 p.2) ∘
        (fun x => ((q x).starProjection, A x)) :=
    funext fun x => planeJacobian_eq_projJacobian (q x) (A x)
  rw [h]
  exact Continuous.comp (g := fun p : (E →L[ℝ] E) × (E →L[ℝ] E) => projJacobian p.1 p.2)
    continuous_projJacobian (hq.prodMk hA)

/-- **Measurability on the Grassmannian** (`plane-jacobian#valid`). On
`Gr_m = {P : dim P = m}`, with the topology pulled back by `P ↦ π_P` and its Borel
`σ`-algebra, the map `P ↦ J_P(A)` is measurable (indeed continuous). -/
theorem measurable_planeJacobian_grassmannian (m : ℕ) (A : E →L[ℝ] E) :
    @Measurable {P : Submodule ℝ E // Module.finrank ℝ P = m} ℝ
      (@borel _ (TopologicalSpace.induced (fun P => (P.1.starProjection : E →L[ℝ] E))
        inferInstance)) _
      fun P => planeJacobian P.1 A := by
  let _ : TopologicalSpace {P : Submodule ℝ E // Module.finrank ℝ P = m} :=
    TopologicalSpace.induced (fun P => (P.1.starProjection : E →L[ℝ] E)) inferInstance
  let _ : MeasurableSpace {P : Submodule ℝ E // Module.finrank ℝ P = m} := borel _
  have _ : BorelSpace {P : Submodule ℝ E // Module.finrank ℝ P = m} := ⟨rfl⟩
  exact (continuous_planeJacobian_comp
    (fun P : {P : Submodule ℝ E // Module.finrank ℝ P = m} => P.1)
    (fun _ => A) continuous_induced_dom
    continuous_const).measurable

/-- The identity preserves area on every plane: `J_P(1) = 1`. -/
theorem planeJacobian_one (P : Submodule ℝ E) : planeJacobian P 1 = 1 := by
  rw [planeJacobian]
  exact LinearMap.normDet_subtype P

/-- In full dimension, `P = E`, the Jacobian is `|det A|`. -/
theorem planeJacobian_top (A : E →L[ℝ] E) : planeJacobian ⊤ A = |A.det| := by
  rw [planeJacobian, LinearMap.normDet_comp_of_finrank_eq _ _ (finrank_top ℝ E),
    LinearMap.normDet_subtype, mul_one, LinearMap.normDet_eq_abs_det]

/-- A linear isometry `A` (for example a rotation) has `J_P(A) = 1` on every plane `P`. -/
theorem planeJacobian_linearIsometry (P : Submodule ℝ E) (A : E →ₗᵢ[ℝ] E) :
    planeJacobian P A.toContinuousLinearMap = 1 :=
  (A.comp P.subtypeₗᵢ).normDet_eq_one

end RicciFlow.MeasureTheory.PlaneJacobian
