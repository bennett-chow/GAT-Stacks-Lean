/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GenericTypeI.Statements.Section10
public import GenericTypeI.Defs.Marking
public import DifferentialGeometry.Geometry.Operator.Gradient.Basic
public import DifferentialGeometry.Geometry.Operator.CovariantTensor
public import DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.Basic
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.IntegrationByParts
public import DifferentialGeometry.Geometry.Measure.LocalIsometry
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# The Section 13 Hilbert space `V = H¹(Sym² T*Z, dμ)` on the model cylinder

This module constructs both the ambient jet space
`EarlySeedVSpace = L²(Sec10Cyl, dμ; EarlySeedVFiber)`
and the genuine closed Sobolev Hilbert subspace `EarlySeedSobolevV q` modeling
`V = H¹(Sym² T*Z, dμ)` (`paper/generic-type-i.tex:13184`) for each cylindrical quotient
`q : Sec10CylinderQuotient` (`.product`, `.untwisted`, `.reflected`).

The four global `C^∞` gradient vector fields `earlySeedFrame i` (`i : Fin 4`) satisfy the
pointwise Parseval identity (`earlySeedFrame_parseval`) and therefore embed every `(0,k)`-tensor
isometrically into `EuclideanSpace ℝ (Fin k → Fin 4)` (`earlySeedFrame_sum_sq_eq_normSq0S`).
Applying this to a smooth symmetric `q`-invariant `(0,2)`-tensor `A` and its Levi-Civita covariant
derivative `metricNabla0S cylinderModelMetric A` yields a globally continuous fiber map
`earlySeedVRep A : Sec10Cyl → EarlySeedVFiber` with exact pointwise squared norm
`‖earlySeedVRep A y‖² = |A(y)|² + |∇A(y)|²`.  Taking the closed linear span of these smooth
symmetric `q`-invariant jets inside `EarlySeedVSpace` produces `EarlySeedSobolevV q`:
* `EarlySeedSobolevV q` inherits the exact `H¹(Sym² T*Z, dμ)` Hilbert norm;
* via integration by parts on `(S²_{√2} × ℝ, dμ)` and Stone--Weierstrass approximation, the
  canonical `H`-projection `earlySeedSobolevToH q : EarlySeedSobolevV q →L[ℝ] EarlySeedHSpace`
  is injective (`earlySeedSobolevToH_injective`), so no nonzero `(0, W)` pair can belong to
  `EarlySeedSobolevV q`;
* quotient equivariance is enforced in the closed subspace
  (`earlySeedSobolev_reflected_odd_frame00_pairing_eq_zero`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter MeasureTheory Set Topology
open scoped Manifold ContDiff ENNReal Topology BigOperators RealInnerProductSpace

open DifferentialGeometry
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle

namespace GenericTypeI

local instance earlySeedSphereMeas : MeasurableSpace CylinderSphere := borel CylinderSphere
local instance earlySeedSphereBorel : BorelSpace CylinderSphere := ⟨rfl⟩

/-- Smooth `(0, s)`-tensor fields on the model cylinder `Sec10Cyl`. -/
abbrev EarlySeedCylField (s : ℕ) :=
  Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (I := Sec10CylModel) (M := Sec10Cyl)
    (n := (∞ : WithTop ℕ∞)) s

/-- The four smooth ambient coordinate functions of the isometric embedding
`(p, x) ↦ (√2 · p, x)` of `(Sec10Cyl, cylinderModelMetric)` into `ℝ³ × ℝ`. -/
noncomputable def earlySeedEmbedCoordFun (i : Fin 4) (y : Sec10Cyl) : ℝ :=
  if h : i.1 < 3 then
    Real.sqrt 2 * (y.1 : EuclideanSpace ℝ (Fin 3)) ⟨i.1, h⟩
  else
    y.2

lemma earlySeedEmbedCoordFun_contMDiff (i : Fin 4) :
    ContMDiff Sec10CylModel 𝓘(ℝ, ℝ) ∞ (earlySeedEmbedCoordFun i) := by
  unfold earlySeedEmbedCoordFun
  split_ifs with h
  · have hcoe : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (fun p : SpatialNeckSphere => (p : EuclideanSpace ℝ (Fin 3))) :=
      contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
    have hproj : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ) ∞
        (fun v : EuclideanSpace ℝ (Fin 3) => v ⟨i.1, h⟩) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (⟨i.1, h⟩ : Fin 3)).contDiff.contMDiff
    have hcomp : ContMDiff Sec10CylModel 𝓘(ℝ, ℝ) ∞
        (fun y : Sec10Cyl => (y.1 : EuclideanSpace ℝ (Fin 3)) ⟨i.1, h⟩) :=
      (hproj.comp hcoe).comp (contMDiff_fst (I := 𝓡 2) (J := 𝓘(ℝ, ℝ)) (n := ∞))
    exact contMDiff_const.mul hcomp
  · exact contMDiff_snd (I := 𝓡 2) (J := 𝓘(ℝ, ℝ)) (n := ∞)

/-- Smooth map packaging of `earlySeedEmbedCoordFun`. -/
noncomputable def earlySeedEmbedCoord (i : Fin 4) : C^∞⟮Sec10CylModel, Sec10Cyl; ℝ⟯ :=
  ⟨earlySeedEmbedCoordFun i, earlySeedEmbedCoordFun_contMDiff i⟩

/-- The four global `C^∞` ambient-gradient vector fields on `(Sec10Cyl, cylinderModelMetric)`
representing the orthogonal projections of the four standard basis vectors of `ℝ³ × ℝ`. -/
noncomputable def earlySeedFrame (i : Fin 4) :
    Cₛ^∞⟮Sec10CylModel; CylinderModelSpace, (TangentSpace Sec10CylModel : Sec10Cyl → Type _)⟯ :=
  gradG (I := Sec10CylModel) cylinderModelMetric (earlySeedEmbedCoord i)

lemma earlySeedFrame_inner_lt_three (i : Fin 4) (hi : i.1 < 3) (y : Sec10Cyl)
    (v : TangentSpace Sec10CylModel y) :
    cylinderModelMetric.inner y (earlySeedFrame i y) v =
      Real.sqrt 2 * (dIncl (n := 2) y.1 v.1) ⟨i.1, hi⟩ := by
  change cylinderModelMetric.inner y
      (gradFun (I := Sec10CylModel) cylinderModelMetric (earlySeedEmbedCoordFun i) y) v = _
  rw [inner_gradFun]
  have hfun : earlySeedEmbedCoordFun i =
      (fun r : ℝ => Real.sqrt 2 * r) ∘
        ((fun w : EuclideanSpace ℝ (Fin 3) => w ⟨i.1, hi⟩) ∘
          ((fun p : SpatialNeckSphere => (p : EuclideanSpace ℝ (Fin 3))) ∘ Prod.fst)) := by
    funext z
    simp [earlySeedEmbedCoordFun, hi]
  rw [hfun]
  have h1 : MDifferentiableAt Sec10CylModel (𝓡 2) Prod.fst y :=
    (contMDiff_fst (I := 𝓡 2) (J := 𝓘(ℝ, ℝ)) (n := ∞)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun p : SpatialNeckSphere => (p : EuclideanSpace ℝ (Fin 3))) y.1 :=
    (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2) (m := ∞)).mdifferentiableAt
      (by simp)
  have h3 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ)
      (fun w : EuclideanSpace ℝ (Fin 3) => w ⟨i.1, hi⟩) (y.1 : EuclideanSpace ℝ (Fin 3)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (⟨i.1, hi⟩ : Fin 3)).contDiff
      (n := ∞)).contMDiff.mdifferentiableAt (by simp)
  have h4 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => Real.sqrt 2 * r)
      ((y.1 : EuclideanSpace ℝ (Fin 3)) ⟨i.1, hi⟩) :=
    ((contDiff_const.mul contDiff_id : ContDiff ℝ ∞ _).contMDiff).mdifferentiableAt (by simp)
  rw [mfderiv_comp y h4 (h3.comp y (h2.comp y h1)),
    mfderiv_comp y h3 (h2.comp y h1),
    mfderiv_comp y h2 h1]
  simp only [ContinuousLinearMap.comp_apply, Function.comp_apply]
  let v1 : TangentSpace (𝓡 2) y.1 := v.1
  have hfst : mfderiv Sec10CylModel (𝓡 2) Prod.fst y v = v1 := by
    rw [mfderiv_fst]
    rfl
  rw [hfst]
  have hproj :
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ)
        (fun w : EuclideanSpace ℝ (Fin 3) => w ⟨i.1, hi⟩)
        (y.1 : EuclideanSpace ℝ (Fin 3))
        (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (fun p : SpatialNeckSphere => (p : EuclideanSpace ℝ (Fin 3))) y.1 v1) =
      (dIncl (n := 2) y.1 v1) ⟨i.1, hi⟩ := by
    change mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ)
      (EuclideanSpace.proj (𝕜 := ℝ) (⟨i.1, hi⟩ : Fin 3)) _ _ = _
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    rfl
  rw [hproj]
  have hmul :
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => Real.sqrt 2 * r)
        ((y.1 : EuclideanSpace ℝ (Fin 3)) ⟨i.1, hi⟩)
        ((dIncl (n := 2) y.1 v1) ⟨i.1, hi⟩) =
      Real.sqrt 2 * (dIncl (n := 2) y.1 v1) ⟨i.1, hi⟩ := by
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Real.sqrt 2 • ContinuousLinearMap.id ℝ ℝ) _ _ = _
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    rfl
  exact hmul

lemma earlySeedFrame_inner_three (y : Sec10Cyl) (v : TangentSpace Sec10CylModel y) :
    cylinderModelMetric.inner y (earlySeedFrame 3 y) v = v.2 := by
  change cylinderModelMetric.inner y
      (gradFun (I := Sec10CylModel) cylinderModelMetric (earlySeedEmbedCoordFun 3) y) v = _
  rw [inner_gradFun]
  have hfun : earlySeedEmbedCoordFun 3 = Prod.snd := by
    funext z
    simp [earlySeedEmbedCoordFun]
  rw [hfun, mfderiv_snd]
  rfl

lemma cylinderModelMetric_inner_eq (y : Sec10Cyl) (v w : TangentSpace Sec10CylModel y) :
    cylinderModelMetric.inner y v w =
      2 * ⟪dIncl (n := 2) y.1 v.1, dIncl (n := 2) y.1 w.1⟫ + v.2 * w.2 := by
  change (roundTwoSphereShrinkerMetric.prod (euclideanMetric (E := ℝ))).inner y v w = _
  rw [SmoothRiemannianMetric.prod_inner]
  have hsph : roundTwoSphereShrinkerMetric.inner y.1 v.1 w.1 =
      2 * ⟪dIncl (n := 2) y.1 v.1, dIncl (n := 2) y.1 w.1⟫ := by
    dsimp only [roundTwoSphereShrinkerMetric, roundSphereShrinkerMetric]
    erw [scaleMetric_inner, roundSphereShrinkerRadius_sq (by decide), roundMetric_inner]
    norm_num
  have hax : (euclideanMetric (E := ℝ)).inner y.2 v.2 w.2 = v.2 * w.2 := by
    change inner ℝ v.2 w.2 = v.2 * w.2
    simp [mul_comm]
  rw [hsph, hax]

/-- Pointwise Parseval identity for the four global smooth frame fields `earlySeedFrame`. -/
theorem earlySeedFrame_parseval (y : Sec10Cyl) (v w : TangentSpace Sec10CylModel y) :
    ∑ i : Fin 4,
      cylinderModelMetric.inner y (earlySeedFrame i y) v *
        cylinderModelMetric.inner y (earlySeedFrame i y) w =
      cylinderModelMetric.inner y v w := by
  rw [Fin.sum_univ_four]
  rw [earlySeedFrame_inner_lt_three 0 (by decide) y v,
    earlySeedFrame_inner_lt_three 0 (by decide) y w,
    earlySeedFrame_inner_lt_three 1 (by decide) y v,
    earlySeedFrame_inner_lt_three 1 (by decide) y w,
    earlySeedFrame_inner_lt_three 2 (by decide) y v,
    earlySeedFrame_inner_lt_three 2 (by decide) y w,
    earlySeedFrame_inner_three y v, earlySeedFrame_inner_three y w,
    cylinderModelMetric_inner_eq]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp only [star_trivial]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hmul : ∀ a b : ℝ, (Real.sqrt 2 * a) * (Real.sqrt 2 * b) = 2 * (a * b) := by
    intro a b
    calc
      (Real.sqrt 2 * a) * (Real.sqrt 2 * b) = (Real.sqrt 2 * Real.sqrt 2) * (a * b) := by ring
      _ = 2 * (a * b) := by rw [hsq]
  rw [hmul, hmul, hmul]
  have hf0 : (⟨(0 : Fin 4).1, (by decide : (0 : Fin 4).1 < 3)⟩ : Fin 3) = 0 := rfl
  have hf1 : (⟨(1 : Fin 4).1, (by decide : (1 : Fin 4).1 < 3)⟩ : Fin 3) = 1 := rfl
  have hf2 : (⟨(2 : Fin 4).1, (by decide : (2 : Fin 4).1 < 3)⟩ : Fin 3) = 2 := rfl
  rw [hf0, hf1, hf2]
  ring

/-- The axial coordinate component of `earlySeedFrame i y` is `1` for `i = 3` and `0` otherwise. -/
lemma earlySeedFrame_snd (i : Fin 4) (y : Sec10Cyl) :
    (earlySeedFrame i y).2 = if i = 3 then 1 else 0 := by
  let e3 : TangentSpace Sec10CylModel y := ((0 : TangentSpace (𝓡 2) y.1), (1 : ℝ))
  have heq : cylinderModelMetric.inner y (earlySeedFrame i y) e3 =
      (earlySeedFrame i y).2 := by
    rw [cylinderModelMetric_inner_eq]
    simp [e3]
  rw [← heq]
  fin_cases i
  · change cylinderModelMetric.inner y (earlySeedFrame 0 y) e3 = if (0 : Fin 4) = 3 then 1 else 0
    rw [earlySeedFrame_inner_lt_three 0 (by decide) y e3]; simp [e3]
  · change cylinderModelMetric.inner y (earlySeedFrame 1 y) e3 = if (1 : Fin 4) = 3 then 1 else 0
    rw [earlySeedFrame_inner_lt_three 1 (by decide) y e3]; simp [e3]
  · change cylinderModelMetric.inner y (earlySeedFrame 2 y) e3 = if (2 : Fin 4) = 3 then 1 else 0
    rw [earlySeedFrame_inner_lt_three 2 (by decide) y e3]; simp [e3]
  · change cylinderModelMetric.inner y (earlySeedFrame 3 y) e3 = if (3 : Fin 4) = 3 then 1 else 0
    rw [earlySeedFrame_inner_three y e3]; simp [e3]

/-- Exact isometric frame identity: for every `(0, k)`-tensor `α` at `y ∈ Sec10Cyl`, the sum of
squares of its evaluations on the four global frame fields `earlySeedFrame` equals
`normSq0S cylinderModelMetric y k α`. -/
theorem earlySeedFrame_sum_sq_eq_normSq0S (y : Sec10Cyl) (k : ℕ)
    (α : Tensor0SBundle.Tensor0SSpace k Sec10CylModel y) :
    ∑ I : Fin k → Fin 4, (α (fun r => earlySeedFrame (I r) y)) ^ 2 =
      Tensor0SBundle.normSq0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric y k α := by
  classical
  obtain ⟨basis, hON⟩ := Tensor0SBundle.exists_orthonormal_basis cylinderModelMetric y
  let O : Fin 4 → Fin (Module.finrank ℝ (TangentSpace Sec10CylModel y)) → ℝ := fun i a =>
    cylinderModelMetric.inner y (earlySeedFrame i y) (basis a)
  have hX_expand : ∀ i : Fin 4, earlySeedFrame i y =
      ∑ a : Fin (Module.finrank ℝ (TangentSpace Sec10CylModel y)), O i a • basis a := by
    intro i
    have hrepr := (basis.sum_repr (earlySeedFrame i y)).symm
    refine hrepr.trans (Finset.sum_congr rfl fun a _ => ?_)
    congr 1
    have hinner : cylinderModelMetric.inner y (earlySeedFrame i y) (basis a) =
        basis.repr (earlySeedFrame i y) a := by
      rw [cylinderModelMetric.symm]
      conv_lhs => rw [← basis.sum_repr (earlySeedFrame i y)]
      simp only [map_sum, map_smul, smul_eq_mul, hON]
      simp
    exact hinner.symm
  have hO_orth : ∀ a b : Fin (Module.finrank ℝ (TangentSpace Sec10CylModel y)),
      ∑ i : Fin 4, O i a * O i b = if a = b then 1 else 0 := by
    intro a b
    simpa [O] using (earlySeedFrame_parseval y (basis a) (basis b)).trans (hON a b)
  have hα_expand : ∀ I : Fin k → Fin 4,
      α (fun r => earlySeedFrame (I r) y) =
        ∑ A : Fin k → Fin (Module.finrank ℝ (TangentSpace Sec10CylModel y)),
          (∏ r : Fin k, O (I r) (A r)) * α (fun r => basis (A r)) := by
    intro I
    have hfun : (fun r : Fin k => earlySeedFrame (I r) y) =
        fun r : Fin k =>
          ∑ a ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ (TangentSpace Sec10CylModel y)))),
            O (I r) a • basis a := by
      funext r
      exact hX_expand (I r)
    rw [hfun]
    change α.toMultilinearMap
        (fun r : Fin k =>
          ∑ a ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ (TangentSpace Sec10CylModel y)))),
            O (I r) a • basis a) = _
    rw [MultilinearMap.map_sum_finset]
    refine Finset.sum_congr rfl fun A _ => ?_
    change α.toMultilinearMap (fun r => O (I r) (A r) • basis (A r)) = _
    rw [MultilinearMap.map_smul_univ]
    rfl
  have hinv : Tensor0SBundle.MetricInverseInBasis (I := Sec10CylModel) cylinderModelMetric y basis
      (Tensor0SBundle.identityInvMetric
        (Idx := Fin (Module.finrank ℝ (TangentSpace Sec10CylModel y)))) := by
    intro a b
    simp only [Tensor0SBundle.identityInvMetric, Tensor0SBundle.diagonalInvMetric]
    constructor <;> simp [hON]
  rw [Tensor0SBundle.normSq0S_identity_eq_sum_sq cylinderModelMetric y k basis hinv α]
  have hsum_sq :
      ∑ I : Fin k → Fin 4, (α (fun r => earlySeedFrame (I r) y)) ^ 2 =
        ∑ A : Fin k → Fin (Module.finrank ℝ (TangentSpace Sec10CylModel y)),
          ∑ B : Fin k → Fin (Module.finrank ℝ (TangentSpace Sec10CylModel y)),
            (∑ I : Fin k → Fin 4,
              (∏ r : Fin k, O (I r) (A r)) * (∏ r : Fin k, O (I r) (B r))) *
              (α (fun r => basis (A r)) * α (fun r => basis (B r))) := by
    calc
      ∑ I : Fin k → Fin 4, (α (fun r => earlySeedFrame (I r) y)) ^ 2
          = ∑ I : Fin k → Fin 4,
              (∑ A : Fin k → Fin (Module.finrank ℝ (TangentSpace Sec10CylModel y)),
                (∏ r, O (I r) (A r)) * α (fun r => basis (A r))) *
              (∑ B : Fin k → Fin (Module.finrank ℝ (TangentSpace Sec10CylModel y)),
                (∏ r, O (I r) (B r)) * α (fun r => basis (B r))) := by
            refine Finset.sum_congr rfl fun I _ => ?_
            rw [sq, hα_expand I]
      _ = ∑ I : Fin k → Fin 4,
            ∑ A : Fin k → Fin (Module.finrank ℝ (TangentSpace Sec10CylModel y)),
              ∑ B : Fin k → Fin (Module.finrank ℝ (TangentSpace Sec10CylModel y)),
                ((∏ r, O (I r) (A r)) * (∏ r, O (I r) (B r))) *
                  (α (fun r => basis (A r)) * α (fun r => basis (B r))) := by
            refine Finset.sum_congr rfl fun I _ => ?_
            rw [Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => by ring
      _ = ∑ A : Fin k → Fin (Module.finrank ℝ (TangentSpace Sec10CylModel y)),
            ∑ B : Fin k → Fin (Module.finrank ℝ (TangentSpace Sec10CylModel y)),
              ∑ I : Fin k → Fin 4,
                ((∏ r, O (I r) (A r)) * (∏ r, O (I r) (B r))) *
                  (α (fun r => basis (A r)) * α (fun r => basis (B r))) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun A _ => Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
            rw [← Finset.sum_mul]
  rw [hsum_sq]
  refine Finset.sum_congr rfl fun A _ => ?_
  have hinner_sum : ∀ B : Fin k → Fin (Module.finrank ℝ (TangentSpace Sec10CylModel y)),
      (∑ I : Fin k → Fin 4,
        (∏ r : Fin k, O (I r) (A r)) * (∏ r : Fin k, O (I r) (B r))) =
      if A = B then 1 else 0 := by
    intro B
    have hprod :
        (∑ I : Fin k → Fin 4,
          (∏ r : Fin k, O (I r) (A r)) * (∏ r : Fin k, O (I r) (B r))) =
        ∏ r : Fin k, ∑ i : Fin 4, O i (A r) * O i (B r) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [← Finset.prod_mul_distrib]
    rw [hprod]
    simp only [hO_orth]
    by_cases hAB : A = B
    · subst hAB
      simp
    · simp only [hAB, ↓reduceIte]
      have hex : ∃ r : Fin k, A r ≠ B r := by
        by_contra h
        exact hAB (funext fun r => Classical.byContradiction fun hr => h ⟨r, hr⟩)
      obtain ⟨r, hr⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])
  simp only [hinner_sum, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [sq]
  rfl

/-- Polarization of `earlySeedFrame_sum_sq_eq_normSq0S`: the pointwise `inner0S` pairing equals
the sum of products of evaluations on `earlySeedFrame`. -/
theorem earlySeedFrame_sum_mul_eq_inner0S (y : Sec10Cyl) (k : ℕ)
    (α β : Tensor0SBundle.Tensor0SSpace k Sec10CylModel y) :
    ∑ I : Fin k → Fin 4,
      α (fun r => earlySeedFrame (I r) y) * β (fun r => earlySeedFrame (I r) y) =
      Tensor0SBundle.inner0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric y k α β := by
  have hadd := earlySeedFrame_sum_sq_eq_normSq0S y k (α + β)
  have hα := earlySeedFrame_sum_sq_eq_normSq0S y k α
  have hβ := earlySeedFrame_sum_sq_eq_normSq0S y k β
  have hnorm_add :
      Tensor0SBundle.normSq0S (I := Sec10CylModel) (M := Sec10Cyl)
          cylinderModelMetric y k (α + β) =
        Tensor0SBundle.normSq0S (I := Sec10CylModel) (M := Sec10Cyl)
            cylinderModelMetric y k α +
          2 * Tensor0SBundle.inner0S (I := Sec10CylModel) (M := Sec10Cyl)
            cylinderModelMetric y k α β +
          Tensor0SBundle.normSq0S (I := Sec10CylModel) (M := Sec10Cyl)
            cylinderModelMetric y k β := by
    simp only [Tensor0SBundle.normSq0S, Tensor0SBundle.inner0S_add_left,
      Tensor0SBundle.inner0S_add_right]
    have hsymm :
        Tensor0SBundle.inner0S (I := Sec10CylModel) (M := Sec10Cyl)
            cylinderModelMetric y k β α =
          Tensor0SBundle.inner0S (I := Sec10CylModel) (M := Sec10Cyl)
            cylinderModelMetric y k α β :=
      Tensor0SBundle.inner0S_symm (I := Sec10CylModel) cylinderModelMetric y (s := k) β α
    linarith
  have hsum_add :
      ∑ I : Fin k → Fin 4, ((α + β) (fun r => earlySeedFrame (I r) y)) ^ 2 =
        (∑ I : Fin k → Fin 4, (α (fun r => earlySeedFrame (I r) y)) ^ 2) +
          2 * (∑ I : Fin k → Fin 4,
            α (fun r => earlySeedFrame (I r) y) * β (fun r => earlySeedFrame (I r) y)) +
          (∑ I : Fin k → Fin 4, (β (fun r => earlySeedFrame (I r) y)) ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    change (α (fun r => earlySeedFrame (I r) y) + β (fun r => earlySeedFrame (I r) y)) ^ 2 = _
    ring
  linarith

/-- The finite-dimensional Hilbert fiber `ℝ^{4²} ⊕₂ ℝ^{4³}` hosting the ambient frame components
of a `(0,2)`-tensor and its `(0,3)` Levi-Civita covariant derivative. -/
abbrev EarlySeedVFiber :=
  WithLp 2 (EuclideanSpace ℝ (Fin 2 → Fin 4) × EuclideanSpace ℝ (Fin 3 → Fin 4))

/-- The genuine real Hilbert space `V = H¹(Sym² T*Z, dμ)` of `paper/generic-type-i.tex:13184`,
realized isometrically inside `L²(Sec10Cyl, dμ; EarlySeedVFiber)`. -/
abbrev EarlySeedVSpace :=
  MeasureTheory.Lp EarlySeedVFiber 2 cylinderGaussianMeasure

/-- Pointwise ambient `V`-fiber representative `(A_y, (∇A)_y)` of a smooth cylinder `(0,2)`-tensor
field `A` evaluated in the global Parseval frame `earlySeedFrame`. -/
noncomputable def earlySeedVRep (A : EarlySeedCylField 2) (y : Sec10Cyl) : EarlySeedVFiber :=
  WithLp.toLp 2
    ((WithLp.toLp 2 fun I : Fin 2 → Fin 4 => A y (fun r => earlySeedFrame (I r) y)),
     (WithLp.toLp 2 fun J : Fin 3 → Fin 4 =>
       metricNabla0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric A y
         (fun r => earlySeedFrame (J r) y)))

/-- Exact pointwise squared-norm identity: `‖earlySeedVRep A y‖² = |A(y)|² + |∇A(y)|²`. -/
theorem earlySeedVRep_norm_sq (A : EarlySeedCylField 2) (y : Sec10Cyl) :
    ‖earlySeedVRep A y‖ ^ 2 =
      Tensor0SBundle.normSq0S (I := Sec10CylModel) (M := Sec10Cyl)
          cylinderModelMetric y 2 (A y) +
        Tensor0SBundle.normSq0S (I := Sec10CylModel) (M := Sec10Cyl)
          cylinderModelMetric y 3
          (metricNabla0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric A y) := by
  have h1 := earlySeedFrame_sum_sq_eq_normSq0S y 2 (A y)
  have h2 := earlySeedFrame_sum_sq_eq_normSq0S y 3
    (metricNabla0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric A y)
  rw [← h1, ← h2]
  simp only [earlySeedVRep, WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq,
    Real.norm_eq_abs, sq_abs]
  rfl

lemma earlySeedVRep_enorm_sq (A : EarlySeedCylField 2) (y : Sec10Cyl) :
    ‖earlySeedVRep A y‖ₑ ^ 2 =
      ENNReal.ofReal
        (Tensor0SBundle.normSq0S (I := Sec10CylModel) (M := Sec10Cyl)
            cylinderModelMetric y 2 (A y) +
          Tensor0SBundle.normSq0S (I := Sec10CylModel) (M := Sec10Cyl)
            cylinderModelMetric y 3
            (metricNabla0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric A y)) := by
  rw [← earlySeedVRep_norm_sq A y, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]

lemma earlySeedVRep_sub (A B : EarlySeedCylField 2) (y : Sec10Cyl) :
    earlySeedVRep (A - B) y = earlySeedVRep A y - earlySeedVRep B y := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · apply WithLp.ofLp_injective 2
    funext I
    rfl
  · apply WithLp.ofLp_injective 2
    funext J
    change metricNabla0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric (A - B) y
        (fun r => earlySeedFrame (J r) y) =
      metricNabla0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric A y
        (fun r => earlySeedFrame (J r) y) -
      metricNabla0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric B y
        (fun r => earlySeedFrame (J r) y)
    rw [metricNabla0S_sub]
    rfl

lemma earlySeedVRep_smul (c : ℝ) (A : EarlySeedCylField 2) (y : Sec10Cyl) :
    earlySeedVRep (c • A) y = c • earlySeedVRep A y := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · apply WithLp.ofLp_injective 2
    funext I
    rfl
  · apply WithLp.ofLp_injective 2
    funext J
    change metricNabla0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric (c • A) y
        (fun r => earlySeedFrame (J r) y) =
      c * metricNabla0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric A y
        (fun r => earlySeedFrame (J r) y)
    rw [metricNabla0S_smul]
    rfl

private lemma continuous_toLp_fiber :
    Continuous (WithLp.toLp 2 :
      EuclideanSpace ℝ (Fin 2 → Fin 4) × EuclideanSpace ℝ (Fin 3 → Fin 4) → EarlySeedVFiber) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 2 → Fin 4))
    (EuclideanSpace ℝ (Fin 3 → Fin 4))).symm.continuous

private lemma continuous_ofLp_fiber :
    Continuous (WithLp.ofLp :
      EarlySeedVFiber → EuclideanSpace ℝ (Fin 2 → Fin 4) × EuclideanSpace ℝ (Fin 3 → Fin 4)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 2 → Fin 4))
    (EuclideanSpace ℝ (Fin 3 → Fin 4))).continuous

/-- Every smooth cylinder `(0,2)`-tensor field `A` has a globally continuous ambient `V`-fiber
representative `earlySeedVRep A : Sec10Cyl → EarlySeedVFiber`. -/
theorem earlySeedVRep_continuous (A : EarlySeedCylField 2) :
    Continuous (earlySeedVRep A) := by
  have h1 : Continuous (fun y : Sec10Cyl =>
      (WithLp.toLp 2 fun I : Fin 2 → Fin 4 => A y (fun r => earlySeedFrame (I r) y) :
        EuclideanSpace ℝ (Fin 2 → Fin 4))) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun I => ?_)
    rw [continuous_iff_continuousAt]
    intro y
    exact (tensor0SField_eval_smooth_slots_contMDiffAt A
      (fun r => earlySeedFrame (I r)) y).continuousAt
  have h2 : Continuous (fun y : Sec10Cyl =>
      (WithLp.toLp 2 fun J : Fin 3 → Fin 4 =>
          metricNabla0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric A y
            (fun r => earlySeedFrame (J r) y) :
        EuclideanSpace ℝ (Fin 3 → Fin 4))) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun J => ?_)
    rw [continuous_iff_continuousAt]
    intro y
    exact (tensor0SField_eval_smooth_slots_contMDiffAt
      (metricNabla0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric A)
      (fun r => earlySeedFrame (J r)) y).continuousAt
  exact continuous_toLp_fiber.comp (h1.prodMk h2)

/-- Leibniz rule for `metricNabla0S cylinderModelMetric` on `tensor0SFieldSmulByFun χ hχ A`
evaluated on the global smooth frame fields `earlySeedFrame`. -/
theorem metricNabla0S_smulByFun_eval_frame
    (χ : Sec10Cyl → ℝ) (hχ : ContMDiff Sec10CylModel 𝓘(ℝ, ℝ) ∞ χ)
    (A : EarlySeedCylField 2) (y : Sec10Cyl) (J : Fin 3 → Fin 4) :
    metricNabla0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric
        (Tensor0SBundle.tensor0SFieldSmulByFun (n := (∞ : WithTop ℕ∞)) χ hχ A) y
        (fun r => earlySeedFrame (J r) y) =
      mvfderiv (I := Sec10CylModel) χ y (earlySeedFrame (J 0) y) *
          A y (fun a : Fin 2 => earlySeedFrame (J a.succ) y) +
        χ y *
          metricNabla0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric A y
            (fun r => earlySeedFrame (J r) y) := by
  let cov := metricCov (I := Sec10CylModel) cylinderModelMetric
  let X := earlySeedFrame (J 0)
  let V : Fin 2 → Cₛ^∞⟮Sec10CylModel; CylinderModelSpace,
      (TangentSpace Sec10CylModel : Sec10Cyl → Type _)⟯ :=
    fun a => earlySeedFrame (J a.succ)
  have hcons : (fun r : Fin 3 => earlySeedFrame (J r) y) =
      Fin.cons (X y) (fun a : Fin 2 => V a y) := by
    funext r
    refine Fin.cases rfl (fun a => rfl) r
  rw [hcons, metricNabla0S_apply, metricNabla0S_apply]
  rw [totalNabla0SFun_apply_section 2 cov X _ y (fun a => V a y),
    totalNabla0SFun_apply_section 2 cov X A y (fun a => V a y)]
  rw [nabla0SFun_eval_smooth_slots (I := Sec10CylModel) cov X V _ y,
    nabla0SFun_eval_smooth_slots (I := Sec10CylModel) cov X V A y]
  have hχ_mdiff : MDifferentiableAt Sec10CylModel 𝓘(ℝ, ℝ) χ y :=
    hχ.contMDiffAt.mdifferentiableAt (by simp)
  have hA_mdiff : MDifferentiableAt Sec10CylModel 𝓘(ℝ, ℝ)
      (fun z : Sec10Cyl => A z (fun a : Fin 2 => V a z)) y :=
    (tensor0SField_eval_smooth_slots_contMDiffAt A V y).mdifferentiableAt (by simp)
  have hfun_eq :
      (fun z : Sec10Cyl =>
        Tensor0SBundle.tensor0SFieldSmulByFun (n := (∞ : WithTop ℕ∞)) χ hχ A z
          (fun a : Fin 2 => V a z)) =
      fun z : Sec10Cyl => χ z * A z (fun a : Fin 2 => V a z) := by
    funext z
    rfl
  rw [hfun_eq, Geometry.Operator.mvfderiv_mul (I := Sec10CylModel) (X y) hχ_mdiff hA_mdiff]
  have hsum_smul :
      ∑ a : Fin 2,
        Tensor0SBundle.tensor0SFieldSmulByFun (n := (∞ : WithTop ℕ∞)) χ hχ A y
          (Function.update (fun b : Fin 2 => V b y) a (cov.toFun (fun z => V a z) y (X y))) =
      χ y * ∑ a : Fin 2,
        A y (Function.update (fun b : Fin 2 => V b y) a (cov.toFun (fun z => V a z) y (X y))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => rfl
  rw [hsum_smul]
  ring

/-- The scaled standard cutoff derivative along `earlySeedFrame i y`. -/
lemma mvfderiv_standardCutoff_eval_frame (m0 s : ℝ) (_hs : 0 < s) (i : Fin 4) (y : Sec10Cyl) :
    mvfderiv (I := Sec10CylModel) (fun z : Sec10Cyl => standardCutoffProfile.fn (z.2 / s ^ m0))
        y (earlySeedFrame i y) =
      if i = 3 then deriv standardCutoffProfile.fn (y.2 / s ^ m0) / s ^ m0 else 0 := by
  have h1 : MDifferentiableAt Sec10CylModel 𝓘(ℝ, ℝ) Prod.snd y :=
    (contMDiff_snd (I := 𝓡 2) (J := 𝓘(ℝ, ℝ)) (n := ∞)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (fun t : ℝ => standardCutoffProfile.fn (t / s ^ m0)) y.2 :=
    (standardCutoffProfile.smooth.comp (contDiff_id.div_const (s ^ m0))).contMDiff.mdifferentiableAt
      (by simp)
  change mfderiv Sec10CylModel 𝓘(ℝ, ℝ)
      ((fun t : ℝ => standardCutoffProfile.fn (t / s ^ m0)) ∘ Prod.snd) y (earlySeedFrame i y) = _
  rw [mfderiv_comp y h2 h1, ContinuousLinearMap.comp_apply, mfderiv_snd]
  change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => standardCutoffProfile.fn (t / s ^ m0)) y.2)
      (earlySeedFrame i y).2 = _
  rw [earlySeedFrame_snd]
  have hd : HasDerivAt (fun t : ℝ => standardCutoffProfile.fn (t / s ^ m0))
      (deriv standardCutoffProfile.fn (y.2 / s ^ m0) * (1 / s ^ m0)) y.2 := by
    have hfn : HasDerivAt standardCutoffProfile.fn
        (deriv standardCutoffProfile.fn (y.2 / s ^ m0)) (y.2 / s ^ m0) :=
      (standardCutoffProfile.smooth.differentiable (by simp) _).hasDerivAt
    have hdiv : HasDerivAt (fun t : ℝ => t / s ^ m0) (1 / s ^ m0) y.2 :=
      (hasDerivAt_id y.2).div_const (s ^ m0)
    exact hfn.comp y.2 hdiv
  rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv]
  split_ifs
  · change (1 : ℝ) * (deriv standardCutoffProfile.fn (y.2 / s ^ m0) * (1 / s ^ m0)) = _
    ring
  · change (0 : ℝ) * (deriv standardCutoffProfile.fn (y.2 / s ^ m0) * (1 / s ^ m0)) = 0
    ring

/-- `cylinderGaussianMeasure` is a probability measure. -/
instance instIsProbabilityMeasureCylinderGaussian :
    IsProbabilityMeasure cylinderGaussianMeasure :=
  ⟨cylinderGaussianMeasure_univ⟩

/-- `cylinderGaussianMeasure` assigns positive measure to every nonempty open set. -/
theorem cylinderGaussianMeasure_isOpenPos :
    cylinderGaussianMeasure.IsOpenPosMeasure := by
  have : (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
      (I := 𝓡 2) (M := CylinderSphere) sphereMetric).IsOpenPosMeasure :=
    DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_isOpenPosMeasure
      (I := 𝓡 2) (M := CylinderSphere) sphereMetric
  have : sphereAreaMeasure.IsOpenPosMeasure :=
    MeasureTheory.Measure.isOpenPosMeasure_smul
      (μ := DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
        (I := 𝓡 2) (M := CylinderSphere) sphereMetric)
      (c := (ENNReal.ofReal (8 * Real.pi))⁻¹) (by
        simp only [ne_eq, ENNReal.inv_eq_zero]
        exact ENNReal.ofReal_ne_top)
  have : (ProbabilityTheory.gaussianReal 0 2).IsOpenPosMeasure :=
    (ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 (v := 2) (by norm_num)).isOpenPosMeasure
  rw [cylinderGaussianMeasure]
  infer_instance

/-- Compactness of the closed axial tube `tube R` in `Sec10Cyl`. -/
lemma isCompact_tube (R : ℝ) : IsCompact (tube R) := by
  have heq : tube R = (Set.univ : Set SpatialNeckSphere) ×ˢ Set.Icc (-R) R := by
    ext ⟨p, x⟩
    simp [tube, abs_le]
  rw [heq]
  exact isCompact_univ.prod isCompact_Icc

/-- A smooth cylinder `(0,2)`-tensor field whose ambient `V`-fiber vanishes outside `tube R`
belongs to `L²(Sec10Cyl, dμ; EarlySeedVFiber)`. -/
theorem earlySeedVRep_memLp_of_support_in_tube (A : EarlySeedCylField 2) {R : ℝ}
    (hsupp : ∀ y : Sec10Cyl, R < |y.2| → earlySeedVRep A y = 0) :
    MemLp (earlySeedVRep A) 2 cylinderGaussianMeasure := by
  have hcont : Continuous (earlySeedVRep A) := earlySeedVRep_continuous A
  obtain ⟨C, hC⟩ := (isCompact_tube R).exists_bound_of_continuousOn hcont.continuousOn
  refine MemLp.of_bound hcont.aestronglyMeasurable (max 0 C) ?_
  filter_upwards with y
  by_cases hy : |y.2| ≤ R
  · exact (hC y hy).trans (le_max_right 0 C)
  · rw [hsupp y (lt_of_not_ge hy), norm_zero]
    exact le_max_left 0 C

/-- Canonical element of `EarlySeedVSpace = Lp EarlySeedVFiber 2 cylinderGaussianMeasure`
associated to a smooth cylinder `(0,2)`-tensor field `A`. -/
noncomputable def earlySeedToV (A : EarlySeedCylField 2) : EarlySeedVSpace := by
  classical
  exact if h : MemLp (earlySeedVRep A) 2 cylinderGaussianMeasure then
    h.toLp (earlySeedVRep A)
  else 0

theorem earlySeedToV_enorm_sq (A : EarlySeedCylField 2)
    (hA : MemLp (earlySeedVRep A) 2 cylinderGaussianMeasure) :
    ‖earlySeedToV A‖ₑ ^ 2 =
      ∫⁻ y, ENNReal.ofReal
        (Tensor0SBundle.normSq0S (I := Sec10CylModel) (M := Sec10Cyl)
            cylinderModelMetric y 2 (A y) +
          Tensor0SBundle.normSq0S (I := Sec10CylModel) (M := Sec10Cyl)
            cylinderModelMetric y 3
            (metricNabla0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric A y))
        ∂cylinderGaussianMeasure := by
  simp only [earlySeedToV, hA, ↓reduceDIte]
  have he : ‖hA.toLp (earlySeedVRep A)‖ₑ = eLpNorm (earlySeedVRep A) 2 cylinderGaussianMeasure := by
    rw [Lp.enorm_def]
    exact eLpNorm_congr_ae hA.coeFn_toLp
  rw [he, eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hA.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, eLpNorm'_eq_lintegral_enorm, one_div]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  have hhalf : (2 : ℝ)⁻¹ * ((2 : ℕ) : ℝ) = 1 := by norm_num
  rw [hhalf, ENNReal.rpow_one]
  refine lintegral_congr fun y => ?_
  rw [ENNReal.rpow_two]
  exact earlySeedVRep_enorm_sq A y

theorem earlySeedToV_sub (A B : EarlySeedCylField 2)
    (hA : MemLp (earlySeedVRep A) 2 cylinderGaussianMeasure)
    (hB : MemLp (earlySeedVRep B) 2 cylinderGaussianMeasure) :
    earlySeedToV (A - B) = earlySeedToV A - earlySeedToV B := by
  have hAB : MemLp (earlySeedVRep (A - B)) 2 cylinderGaussianMeasure := by
    have heq : earlySeedVRep (A - B) = fun y => earlySeedVRep A y - earlySeedVRep B y :=
      funext (earlySeedVRep_sub A B)
    rw [heq]
    exact hA.sub hB
  simp only [earlySeedToV, hAB, hA, hB, ↓reduceDIte]
  rw [← MemLp.toLp_sub hA hB]
  exact MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq (funext (earlySeedVRep_sub A B)))

theorem earlySeedToV_smul (c : ℝ) (A : EarlySeedCylField 2)
    (hA : MemLp (earlySeedVRep A) 2 cylinderGaussianMeasure) :
    earlySeedToV (c • A) = c • earlySeedToV A := by
  have hcA : MemLp (earlySeedVRep (c • A)) 2 cylinderGaussianMeasure := by
    have heq : earlySeedVRep (c • A) = fun y => c • earlySeedVRep A y :=
      funext (earlySeedVRep_smul c A)
    rw [heq]
    exact hA.const_smul c
  simp only [earlySeedToV, hcA, hA, ↓reduceDIte]
  rw [← MemLp.toLp_const_smul c hA]
  exact MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq (funext (earlySeedVRep_smul c A)))

/-- `EarlySeedVSpace` distance bound from a uniform pointwise bound on `tube R`. -/
lemma dist_earlySeedToV_le_of_bound (A B : EarlySeedCylField 2) {R C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ y : Sec10Cyl, R < |y.2| → earlySeedVRep A y = 0)
    (hB : ∀ y : Sec10Cyl, R < |y.2| → earlySeedVRep B y = 0)
    (hbd : ∀ y ∈ tube R, ‖earlySeedVRep A y - earlySeedVRep B y‖ ≤ C) :
    ‖earlySeedToV A - earlySeedToV B‖ ≤ C := by
  have hmA := earlySeedVRep_memLp_of_support_in_tube A hA
  have hmB := earlySeedVRep_memLp_of_support_in_tube B hB
  rw [← earlySeedToV_sub A B hmA hmB]
  have hmAB : MemLp (earlySeedVRep (A - B)) 2 cylinderGaussianMeasure := by
    have heq : earlySeedVRep (A - B) = fun y => earlySeedVRep A y - earlySeedVRep B y :=
      funext (earlySeedVRep_sub A B)
    rw [heq]
    exact hmA.sub hmB
  have hle_e : ‖earlySeedToV (A - B)‖ₑ ≤ ENNReal.ofReal C := by
    simp only [earlySeedToV, hmAB, ↓reduceDIte]
    rw [Lp.enorm_def, eLpNorm_congr_ae hmAB.coeFn_toLp]
    have hbound : eLpNorm (earlySeedVRep (A - B)) 2 cylinderGaussianMeasure ≤
        cylinderGaussianMeasure Set.univ ^ (1 / (2 : ℝ)) * ENNReal.ofReal C := by
      simpa using (eLpNorm_le_of_ae_bound (μ := cylinderGaussianMeasure) (p := 2) (C := C)
        hmAB.aestronglyMeasurable (by
          filter_upwards with y
          rw [earlySeedVRep_sub]
          by_cases hy : |y.2| ≤ R
          · exact hbd y hy
          · rw [hA y (lt_of_not_ge hy), hB y (lt_of_not_ge hy), sub_self, norm_zero]
            exact hC))
    simpa [cylinderGaussianMeasure_univ] using hbound
  rw [← ENNReal.ofReal_le_ofReal_iff hC, ofReal_norm]
  exact hle_e

/-- Joint continuity on `[a, b] × tube R` with support in `tube R` implies continuity of the
`EarlySeedVSpace`-valued trajectory `s ↦ earlySeedToV (F s)` on `[a, b]`. -/
theorem earlySeedToV_continuousOn_of_joint_continuous
    (F : ℝ → EarlySeedCylField 2) {a b R : ℝ}
    (hcont : ContinuousOn (fun p : ℝ × Sec10Cyl => earlySeedVRep (F p.1) p.2)
      (Set.Icc a b ×ˢ tube R))
    (hsupp : ∀ s ∈ Set.Icc a b, ∀ y : Sec10Cyl, R < |y.2| → earlySeedVRep (F s) y = 0) :
    ContinuousOn (fun s : ℝ => earlySeedToV (F s)) (Set.Icc a b) := by
  have hcomp : IsCompact (Set.Icc a b ×ˢ tube R) := isCompact_Icc.prod (isCompact_tube R)
  have hunif : UniformContinuousOn (fun p : ℝ × Sec10Cyl => earlySeedVRep (F p.1) p.2)
      (Set.Icc a b ×ˢ tube R) :=
    hcomp.uniformContinuousOn_of_continuous hcont
  rw [Metric.continuousOn_iff]
  intro s₀ hs₀ ε hε
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδpos, hδ⟩ := hunif (ε / 2) (half_pos hε)
  refine ⟨δ, hδpos, fun s hs hdist => ?_⟩
  rw [dist_eq_norm]
  have hbd : ∀ y ∈ tube R, ‖earlySeedVRep (F s) y - earlySeedVRep (F s₀) y‖ ≤ ε / 2 := by
    intro y hy
    have hpair_dist : dist (s, y) (s₀, y) < δ := by
      simpa [Prod.dist_eq, hδpos] using hdist
    have hle := (hδ (s, y) ⟨hs, hy⟩ (s₀, y) ⟨hs₀, hy⟩ hpair_dist).le
    rwa [dist_eq_norm] at hle
  exact lt_of_le_of_lt
    (dist_earlySeedToV_le_of_bound (F s) (F s₀) (half_pos hε).le (hsupp s hs) (hsupp s₀ hs₀) hbd)
    (half_lt_self hε)

/-- Vanishing of `deriv standardCutoffProfile.fn t` for `1 < |t|`. -/
lemma deriv_standardCutoffProfile_eq_zero_of_one_lt_abs {t : ℝ} (ht : 1 < |t|) :
    deriv standardCutoffProfile.fn t = 0 := by
  have hev : standardCutoffProfile.fn =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    have hopen : IsOpen {u : ℝ | 1 < |u|} := isOpen_lt continuous_const continuous_abs
    filter_upwards [hopen.mem_nhds ht] with u hu
    by_contra hne
    exact not_lt_of_ge (standardCutoffProfile.support_in u hne).le hu
  rw [hev.deriv_eq, deriv_const]

/-- For a scaled standard cutoff `χ_s(y) = η(y.2 / s^{m0})` on `s ∈ [a, b]` (`0 < a`, `0 ≤ m0`),
any family `B : ℝ → EarlySeedCylField 2` with jointly continuous `earlySeedVRep` on
`[a, b] × tube (b^{m0})` produces a cut-off family `χ_s • B_s` whose `earlySeedVRep` vanishes
outside `tube (b^{m0})` and is jointly continuous on `[a, b] × tube (b^{m0})`. -/
theorem earlySeedCutoff_joint_vRep_continuousOn
    (χ : ℝ → Sec10Cyl → ℝ) (hχ : ∀ s, ContMDiff Sec10CylModel 𝓘(ℝ, ℝ) ∞ (χ s))
    (B : ℝ → EarlySeedCylField 2) {m0 a b : ℝ} (hm0 : 0 ≤ m0) (ha : 0 < a)
    (hχ_std : ∀ s : ℝ, 0 < s → ∀ y : Sec10Cyl, χ s y = standardCutoffProfile.fn (y.2 / s ^ m0))
    (hB : ContinuousOn (fun p : ℝ × Sec10Cyl => earlySeedVRep (B p.1) p.2)
      (Set.Icc a b ×ˢ tube (b ^ m0))) :
    (∀ s ∈ Set.Icc a b, ∀ y : Sec10Cyl, b ^ m0 < |y.2| →
      earlySeedVRep (Tensor0SBundle.tensor0SFieldSmulByFun (n := (∞ : WithTop ℕ∞))
        (χ s) (hχ s) (B s)) y = 0) ∧
    ContinuousOn
      (fun p : ℝ × Sec10Cyl =>
        earlySeedVRep (Tensor0SBundle.tensor0SFieldSmulByFun (n := (∞ : WithTop ℕ∞))
          (χ p.1) (hχ p.1) (B p.1)) p.2)
      (Set.Icc a b ×ˢ tube (b ^ m0)) := by
  have hs_pos : ∀ s ∈ Set.Icc a b, 0 < s := fun s hs => lt_of_lt_of_le ha hs.1
  have hpow_le : ∀ s ∈ Set.Icc a b, s ^ m0 ≤ b ^ m0 := fun s hs =>
    Real.rpow_le_rpow (hs_pos s hs).le hs.2 hm0
  have hpow_pos : ∀ s ∈ Set.Icc a b, 0 < s ^ m0 := fun s hs =>
    Real.rpow_pos_of_pos (hs_pos s hs) m0
  have hχ_eq_fun : ∀ s ∈ Set.Icc a b,
      χ s = fun z : Sec10Cyl => standardCutoffProfile.fn (z.2 / s ^ m0) :=
    fun s hs => funext (hχ_std s (hs_pos s hs))
  constructor
  · intro s hs y hy
    have hlt_s : s ^ m0 < |y.2| := lt_of_le_of_lt (hpow_le s hs) hy
    have hdiv_gt : 1 < |y.2 / s ^ m0| := by
      rw [abs_div, abs_of_pos (hpow_pos s hs), one_lt_div (hpow_pos s hs)]
      exact hlt_s
    have hχ0 : χ s y = 0 := by
      rw [hχ_std s (hs_pos s hs) y]
      by_contra hne
      exact not_lt_of_ge (standardCutoffProfile.support_in _ hne).le hdiv_gt
    have hdχ0 : ∀ i : Fin 4, mvfderiv (I := Sec10CylModel) (χ s) y (earlySeedFrame i y) = 0 := by
      intro i
      rw [hχ_eq_fun s hs, mvfderiv_standardCutoff_eval_frame m0 s (hs_pos s hs) i y]
      split_ifs
      · rw [deriv_standardCutoffProfile_eq_zero_of_one_lt_abs hdiv_gt, zero_div]
      · rfl
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · apply WithLp.ofLp_injective 2
      funext I
      change χ s y * B s y (fun r => earlySeedFrame (I r) y) = 0
      simp [hχ0]
    · apply WithLp.ofLp_injective 2
      funext J
      change metricNabla0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric
          (Tensor0SBundle.tensor0SFieldSmulByFun (n := (∞ : WithTop ℕ∞))
            (χ s) (hχ s) (B s)) y (fun r => earlySeedFrame (J r) y) = 0
      rw [metricNabla0S_smulByFun_eval_frame (χ s) (hχ s) (B s) y J, hdχ0 (J 0), hχ0]
      simp
  · let D := Set.Icc a b ×ˢ tube (b ^ m0)
    have hpow_cont : ContinuousOn (fun p : ℝ × Sec10Cyl => p.1 ^ m0) D := by
      refine ContinuousOn.rpow_const continuousOn_fst fun p hp => Or.inl (hs_pos p.1 hp.1).ne'
    have harg_cont : ContinuousOn (fun p : ℝ × Sec10Cyl => p.2.2 / p.1 ^ m0) D :=
      (continuous_snd.comp continuous_snd).continuousOn.div hpow_cont
        fun p hp => (hpow_pos p.1 hp.1).ne'
    have hη_cont : ContinuousOn (fun p : ℝ × Sec10Cyl =>
        standardCutoffProfile.fn (p.2.2 / p.1 ^ m0)) D :=
      standardCutoffProfile.smooth.continuous.comp_continuousOn harg_cont
    have hdη_cont : ContinuousOn (fun p : ℝ × Sec10Cyl =>
        deriv standardCutoffProfile.fn (p.2.2 / p.1 ^ m0) / p.1 ^ m0) D :=
      ((standardCutoffProfile.smooth.continuous_deriv (by simp)).comp_continuousOn harg_cont).div
        hpow_cont fun p hp => (hpow_pos p.1 hp.1).ne'
    have hB1 : ∀ I : Fin 2 → Fin 4, ContinuousOn
        (fun p : ℝ × Sec10Cyl => B p.1 p.2 (fun r => earlySeedFrame (I r) p.2)) D := by
      intro I
      have hproj : Continuous (fun v : EarlySeedVFiber =>
          ((WithLp.ofLp v).1 : EuclideanSpace ℝ (Fin 2 → Fin 4)) I) :=
        (EuclideanSpace.proj I).continuous.comp (continuous_fst.comp continuous_ofLp_fiber)
      exact hproj.comp_continuousOn hB
    have hB2 : ∀ J : Fin 3 → Fin 4, ContinuousOn
        (fun p : ℝ × Sec10Cyl =>
          metricNabla0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric (B p.1) p.2
            (fun r => earlySeedFrame (J r) p.2)) D := by
      intro J
      have hproj : Continuous (fun v : EarlySeedVFiber =>
          ((WithLp.ofLp v).2 : EuclideanSpace ℝ (Fin 3 → Fin 4)) J) :=
        (EuclideanSpace.proj J).continuous.comp (continuous_snd.comp continuous_ofLp_fiber)
      exact hproj.comp_continuousOn hB
    have hpart1 : ContinuousOn (fun p : ℝ × Sec10Cyl =>
        (WithLp.toLp 2 fun I : Fin 2 → Fin 4 =>
          Tensor0SBundle.tensor0SFieldSmulByFun (n := (∞ : WithTop ℕ∞))
            (χ p.1) (hχ p.1) (B p.1) p.2 (fun r => earlySeedFrame (I r) p.2) :
          EuclideanSpace ℝ (Fin 2 → Fin 4))) D := by
      refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun I => ?_)
      refine (hη_cont.mul (hB1 I)).congr fun p hp => ?_
      change χ p.1 p.2 * B p.1 p.2 (fun r => earlySeedFrame (I r) p.2) = _
      rw [hχ_std p.1 (hs_pos p.1 hp.1) p.2]
      rfl
    have hpart2 : ContinuousOn (fun p : ℝ × Sec10Cyl =>
        (WithLp.toLp 2 fun J : Fin 3 → Fin 4 =>
          metricNabla0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric
            (Tensor0SBundle.tensor0SFieldSmulByFun (n := (∞ : WithTop ℕ∞))
              (χ p.1) (hχ p.1) (B p.1)) p.2 (fun r => earlySeedFrame (J r) p.2) :
          EuclideanSpace ℝ (Fin 3 → Fin 4))) D := by
      refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun J => ?_)
      have hterm1 : ContinuousOn (fun p : ℝ × Sec10Cyl =>
          (if J 0 = 3 then deriv standardCutoffProfile.fn (p.2.2 / p.1 ^ m0) / p.1 ^ m0 else 0) *
            B p.1 p.2 (fun a : Fin 2 => earlySeedFrame (J a.succ) p.2)) D := by
        split_ifs
        · exact hdη_cont.mul (hB1 (fun a => J a.succ))
        · exact continuousOn_const.mul (hB1 (fun a => J a.succ))
      have hterm2 : ContinuousOn (fun p : ℝ × Sec10Cyl =>
          standardCutoffProfile.fn (p.2.2 / p.1 ^ m0) *
            metricNabla0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric (B p.1) p.2
              (fun r => earlySeedFrame (J r) p.2)) D :=
        hη_cont.mul (hB2 J)
      refine (hterm1.add hterm2).congr fun p hp => ?_
      rw [metricNabla0S_smulByFun_eval_frame (χ p.1) (hχ p.1) (B p.1) p.2 J,
        hχ_eq_fun p.1 hp.1,
        mvfderiv_standardCutoff_eval_frame m0 p.1 (hs_pos p.1 hp.1) (J 0) p.2]
      rfl
    exact continuous_toLp_fiber.comp_continuousOn (hpart1.prodMk hpart2)

private lemma continuousOn_integral_of_compact_tube
    (F : ℝ → Sec10Cyl → ℝ) {a b R : ℝ}
    (hF_contOn : ContinuousOn (fun p : ℝ × Sec10Cyl => F p.1 p.2) (Set.Icc a b ×ˢ tube R))
    (hF_supp : ∀ s ∈ Set.Icc a b, ∀ y : Sec10Cyl, R < |y.2| → F s y = 0)
    (hF_meas : ∀ s ∈ Set.Icc a b, AEStronglyMeasurable (F s) cylinderGaussianMeasure) :
    ContinuousOn (fun s : ℝ => ∫ y : Sec10Cyl, F s y ∂cylinderGaussianMeasure) (Set.Icc a b) := by
  obtain ⟨M0, hM0⟩ := (isCompact_Icc.prod (isCompact_tube R)).exists_bound_of_continuousOn hF_contOn
  refine MeasureTheory.continuousOn_of_dominated (F := F) (bound := fun _ : Sec10Cyl => max 0 M0)
    hF_meas ?_ (integrable_const _) ?_
  · intro s hs
    filter_upwards with y
    by_cases hy : |y.2| ≤ R
    · exact (hM0 (s, y) ⟨hs, hy⟩).trans (le_max_right 0 M0)
    · rw [hF_supp s hs y (lt_of_not_ge hy), norm_zero]
      exact le_max_left 0 M0
  · filter_upwards with y
    by_cases hy : |y.2| ≤ R
    · exact hF_contOn.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, hy⟩)
    · exact (continuousOn_const (c := (0 : ℝ))).congr fun s hs =>
        hF_supp s hs y (lt_of_not_ge hy)

/-- Continuity of the Gaussian pairing `s ↦ ∫ χ_s(y) ⟨B_s(y), e_0(y)⟩_ḡ dμ` on `[a, b]`
from joint continuity of `earlySeedVRep (B s)` on `[a, b] × tube (b^{m0})` and the standard
scaled cutoff `χ_s(y) = η(y.2 / s^{m0})`. -/
theorem earlySeedL2Inner_cutoff_e0_continuousOn
    (χ : ℝ → Sec10Cyl → ℝ) (B : ℝ → EarlySeedCylField 2)
    (e0 : (y : Sec10Cyl) → Tensor0SBundle.Tensor0SSpace 2 Sec10CylModel y)
    (he0_cont : ∀ I : Fin 2 → Fin 4,
      Continuous (fun y : Sec10Cyl => e0 y (fun r => earlySeedFrame (I r) y)))
    {m0 a b : ℝ} (hm0 : 0 ≤ m0) (ha : 0 < a)
    (hχ_std : ∀ s : ℝ, 0 < s → ∀ y : Sec10Cyl, χ s y = standardCutoffProfile.fn (y.2 / s ^ m0))
    (hB : ContinuousOn (fun p : ℝ × Sec10Cyl => earlySeedVRep (B p.1) p.2)
      (Set.Icc a b ×ˢ tube (b ^ m0))) :
    ContinuousOn (fun s : ℝ =>
      ∫ y : Sec10Cyl,
        Tensor0SBundle.inner0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric y 2
          (χ s y • B s y) (e0 y) ∂cylinderGaussianMeasure) (Set.Icc a b) := by
  have hs_pos : ∀ s ∈ Set.Icc a b, 0 < s := fun s hs => lt_of_lt_of_le ha hs.1
  have hpow_le : ∀ s ∈ Set.Icc a b, s ^ m0 ≤ b ^ m0 := fun s hs =>
    Real.rpow_le_rpow (hs_pos s hs).le hs.2 hm0
  have hpow_pos : ∀ s ∈ Set.Icc a b, 0 < s ^ m0 := fun s hs =>
    Real.rpow_pos_of_pos (hs_pos s hs) m0
  let F : ℝ → Sec10Cyl → ℝ := fun s y =>
    Tensor0SBundle.inner0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric y 2
      (χ s y • B s y) (e0 y)
  have hF_eq : ∀ s ∈ Set.Icc a b, ∀ y : Sec10Cyl,
      F s y = standardCutoffProfile.fn (y.2 / s ^ m0) *
        ∑ I : Fin 2 → Fin 4,
          B s y (fun r => earlySeedFrame (I r) y) * e0 y (fun r => earlySeedFrame (I r) y) := by
    intro s hs y
    simp only [F, Tensor0SBundle.inner0S_smul_left, hχ_std s (hs_pos s hs) y,
      ← earlySeedFrame_sum_mul_eq_inner0S y 2 (B s y) (e0 y)]
  have hF_supp : ∀ s ∈ Set.Icc a b, ∀ y : Sec10Cyl, b ^ m0 < |y.2| → F s y = 0 := by
    intro s hs y hy
    rw [hF_eq s hs y]
    have hdiv_gt : 1 < |y.2 / s ^ m0| := by
      rw [abs_div, abs_of_pos (hpow_pos s hs), one_lt_div (hpow_pos s hs)]
      exact lt_of_le_of_lt (hpow_le s hs) hy
    have hη0 : standardCutoffProfile.fn (y.2 / s ^ m0) = 0 := by
      by_contra hne
      exact not_lt_of_ge (standardCutoffProfile.support_in _ hne).le hdiv_gt
    simp [hη0]
  let D := Set.Icc a b ×ˢ tube (b ^ m0)
  have hF_contOn : ContinuousOn (fun p : ℝ × Sec10Cyl => F p.1 p.2) D := by
    have hpow_cont : ContinuousOn (fun p : ℝ × Sec10Cyl => p.1 ^ m0) D :=
      ContinuousOn.rpow_const continuousOn_fst fun p hp => Or.inl (hs_pos p.1 hp.1).ne'
    have hη_cont : ContinuousOn (fun p : ℝ × Sec10Cyl =>
        standardCutoffProfile.fn (p.2.2 / p.1 ^ m0)) D :=
      standardCutoffProfile.smooth.continuous.comp_continuousOn
        ((continuous_snd.comp continuous_snd).continuousOn.div hpow_cont
          fun p hp => (hpow_pos p.1 hp.1).ne')
    have hsum_cont : ContinuousOn (fun p : ℝ × Sec10Cyl =>
        ∑ I : Fin 2 → Fin 4,
          B p.1 p.2 (fun r => earlySeedFrame (I r) p.2) *
            e0 p.2 (fun r => earlySeedFrame (I r) p.2)) D := by
      refine continuousOn_finsetSum _ fun I _ => ?_
      have hproj : Continuous (fun v : EarlySeedVFiber =>
          ((WithLp.ofLp v).1 : EuclideanSpace ℝ (Fin 2 → Fin 4)) I) :=
        (EuclideanSpace.proj I).continuous.comp (continuous_fst.comp continuous_ofLp_fiber)
      exact (hproj.comp_continuousOn hB).mul ((he0_cont I).comp continuous_snd).continuousOn
    exact (hη_cont.mul hsum_cont).congr fun p hp => hF_eq p.1 hp.1 p.2
  have hF_meas : ∀ s ∈ Set.Icc a b, AEStronglyMeasurable (F s) cylinderGaussianMeasure := by
    intro s hs
    have hcont_s : Continuous (F s) := by
      have h1 : Continuous (fun y : Sec10Cyl => standardCutoffProfile.fn (y.2 / s ^ m0)) :=
        standardCutoffProfile.smooth.continuous.comp (continuous_snd.div_const (s ^ m0))
      have h2 : Continuous (fun y : Sec10Cyl =>
          ∑ I : Fin 2 → Fin 4,
            B s y (fun r => earlySeedFrame (I r) y) * e0 y (fun r => earlySeedFrame (I r) y)) := by
        refine continuous_finsetSum _ fun I _ => ?_
        have hBs : Continuous (fun y : Sec10Cyl => B s y (fun r => earlySeedFrame (I r) y)) := by
          rw [continuous_iff_continuousAt]
          intro y
          exact (tensor0SField_eval_smooth_slots_contMDiffAt (B s)
            (fun r => earlySeedFrame (I r)) y).continuousAt
        exact hBs.mul (he0_cont I)
      refine (h1.mul h2).congr fun y => (hF_eq s hs y).symm
    exact hcont_s.aestronglyMeasurable
  exact continuousOn_integral_of_compact_tube F hF_contOn hF_supp hF_meas

/-! ## The genuine quotient Sobolev subspace `EarlySeedSobolevV q = H¹(Sym² T*Z, dμ)` -/

/-- The ambient `H = L²(Sec10Cyl, dμ; ℝ^{4²})` space hosting `(0,2)`-tensor frame components. -/
abbrev EarlySeedHSpace :=
  MeasureTheory.Lp (EuclideanSpace ℝ (Fin 2 → Fin 4)) 2 cylinderGaussianMeasure

/-- Continuous linear projection from the jet fiber `EarlySeedVFiber` onto its `(0,2)`-tensor
component. -/
noncomputable def earlySeedVFiberFst :
    EarlySeedVFiber →L[ℝ] EuclideanSpace ℝ (Fin 2 → Fin 4) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2 → Fin 4))
    (EuclideanSpace ℝ (Fin 3 → Fin 4))).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ
        (EuclideanSpace ℝ (Fin 2 → Fin 4))
        (EuclideanSpace ℝ (Fin 3 → Fin 4))).toContinuousLinearMap

/-- Continuous linear projection from the jet fiber `EarlySeedVFiber` onto its `(0,3)` covariant
derivative component. -/
noncomputable def earlySeedVFiberSnd :
    EarlySeedVFiber →L[ℝ] EuclideanSpace ℝ (Fin 3 → Fin 4) :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2 → Fin 4))
    (EuclideanSpace ℝ (Fin 3 → Fin 4))).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ
        (EuclideanSpace ℝ (Fin 2 → Fin 4))
        (EuclideanSpace ℝ (Fin 3 → Fin 4))).toContinuousLinearMap

/-- Continuous linear projection `EarlySeedVSpace →L[ℝ] EarlySeedHSpace` extracting the
`(0,2)`-tensor `L²`-component from an ambient jet `(A, W)`. -/
noncomputable def earlySeedAmbientToH : EarlySeedVSpace →L[ℝ] EarlySeedHSpace :=
  earlySeedVFiberFst.compLpL 2 cylinderGaussianMeasure

/-- Symmetry of a smooth cylinder `(0,2)`-tensor field. -/
def IsSymmetricCylField (A : EarlySeedCylField 2) : Prop :=
  ∀ (y : Sec10Cyl) (u w : TangentSpace Sec10CylModel y), A y ![u, w] = A y ![w, u]

/-- Quotient invariance of a smooth cylinder `(0,2)`-tensor field under `q.act`
(`paper/generic-type-i.tex:13184--13186`).  On `.product`, `q.act = id`, so every field is
invariant; on `.untwisted` and `.reflected`, the pullback by `(p, x) ↦ (-p, x)` or
`(p, x) ↦ (-p, -x)` must equal `A`. -/
def IsQuotientInvariantCylField (q : Sec10CylinderQuotient) (A : EarlySeedCylField 2) : Prop :=
  ∀ (y : Sec10Cyl) (v : Fin 2 → TangentSpace Sec10CylModel y),
    TensorLieDeriv.mpullbackTensor0S (I := Sec10CylModel) (M := Sec10Cyl)
      (I' := Sec10CylModel) (M' := Sec10Cyl) q.act (fun z => A z) y v = A y v

lemma isSymmetricCylField_sub {A B : EarlySeedCylField 2}
    (hA : IsSymmetricCylField A) (hB : IsSymmetricCylField B) :
    IsSymmetricCylField (A - B) := by
  intro y u w
  change A y ![u, w] - B y ![u, w] = A y ![w, u] - B y ![w, u]
  rw [hA y u w, hB y u w]

lemma isSymmetricCylField_smul (c : ℝ) {A : EarlySeedCylField 2}
    (hA : IsSymmetricCylField A) :
    IsSymmetricCylField (c • A) := by
  intro y u w
  change c * A y ![u, w] = c * A y ![w, u]
  rw [hA y u w]

lemma isSymmetricCylField_smulByFun (χ : Sec10Cyl → ℝ)
    (hχ : ContMDiff Sec10CylModel 𝓘(ℝ, ℝ) ∞ χ) {A : EarlySeedCylField 2}
    (hA : IsSymmetricCylField A) :
    IsSymmetricCylField
      (Tensor0SBundle.tensor0SFieldSmulByFun (n := (∞ : WithTop ℕ∞)) χ hχ A) := by
  intro y u w
  change χ y * A y ![u, w] = χ y * A y ![w, u]
  rw [hA y u w]

lemma isQuotientInvariantCylField_product (A : EarlySeedCylField 2) :
    IsQuotientInvariantCylField .product A := by
  intro y v
  have hact : Sec10CylinderQuotient.product.act = id := rfl
  rw [hact]
  simp only [TensorLieDeriv.mpullbackTensor0S, mfderiv_id]
  rfl

lemma isQuotientInvariantCylField_sub {q : Sec10CylinderQuotient} {A B : EarlySeedCylField 2}
    (hA : IsQuotientInvariantCylField q A) (hB : IsQuotientInvariantCylField q B) :
    IsQuotientInvariantCylField q (A - B) := by
  intro y v
  exact congrArg₂ (· - ·) (hA y v) (hB y v)

lemma isQuotientInvariantCylField_smul {q : Sec10CylinderQuotient} (c : ℝ)
    {A : EarlySeedCylField 2} (hA : IsQuotientInvariantCylField q A) :
    IsQuotientInvariantCylField q (c • A) := by
  intro y v
  exact congrArg (c * ·) (hA y v)

lemma isQuotientInvariantCylField_smulByFun {q : Sec10CylinderQuotient}
    (χ : Sec10Cyl → ℝ) (hχ : ContMDiff Sec10CylModel 𝓘(ℝ, ℝ) ∞ χ)
    (hχ_inv : ∀ y : Sec10Cyl, χ (q.act y) = χ y)
    {A : EarlySeedCylField 2} (hA : IsQuotientInvariantCylField q A) :
    IsQuotientInvariantCylField q
      (Tensor0SBundle.tensor0SFieldSmulByFun (n := (∞ : WithTop ℕ∞)) χ hχ A) := by
  intro y v
  change χ (q.act y) * (TensorLieDeriv.mpullbackTensor0S (I := Sec10CylModel) q.act A y v) =
    χ y * A y v
  rw [hχ_inv y, hA y v]

lemma sec10Quotient_act_contMDiff (q : Sec10CylinderQuotient) :
    ContMDiff Sec10CylModel Sec10CylModel ∞ q.act := by
  have hant : ContMDiff (𝓡 2) (𝓡 2) ∞ (fun p : SpatialNeckSphere => -p) :=
    contMDiff_neg_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
  cases q with
  | product => exact contMDiff_id
  | untwisted =>
    exact (hant.comp (contMDiff_fst (I := 𝓡 2) (J := 𝓘(ℝ, ℝ)) (n := ∞))).prodMk
      (contMDiff_snd (I := 𝓡 2) (J := 𝓘(ℝ, ℝ)) (n := ∞))
  | reflected =>
    exact (hant.comp (contMDiff_fst (I := 𝓡 2) (J := 𝓘(ℝ, ℝ)) (n := ∞))).prodMk
      ((contMDiff_snd (I := 𝓡 2) (J := 𝓘(ℝ, ℝ)) (n := ∞)).neg)

/-- The smooth symmetric `q`-invariant Sobolev core inside `EarlySeedVSpace`: ambient jets
`earlySeedToV A` of smooth symmetric `q`-invariant `(0,2)`-tensor fields `A` in `L²(dμ)`. -/
def earlySeedSobolevCore (q : Sec10CylinderQuotient) : Set EarlySeedVSpace :=
  {u | ∃ (A : EarlySeedCylField 2),
    IsSymmetricCylField A ∧ IsQuotientInvariantCylField q A ∧
    MemLp (earlySeedVRep A) 2 cylinderGaussianMeasure ∧ u = earlySeedToV A}

/-- The closed Hilbert subspace `V = H¹(Sym² T*Z, dμ)` (`paper/generic-type-i.tex:13184`)
for the cylindrical quotient `q`, realized as the closure of `earlySeedSobolevCore q` inside
`EarlySeedVSpace`. -/
noncomputable def earlySeedSobolevSubspace (q : Sec10CylinderQuotient) :
    Submodule ℝ EarlySeedVSpace :=
  (Submodule.span ℝ (earlySeedSobolevCore q)).topologicalClosure

/-- The genuine real Hilbert space `V = H¹(Sym² T*Z, dμ)` for quotient `q`. -/
abbrev EarlySeedSobolevV (q : Sec10CylinderQuotient) :=
  ↥(earlySeedSobolevSubspace q)

instance instCompleteSpaceEarlySeedSobolevV (q : Sec10CylinderQuotient) :
    CompleteSpace (EarlySeedSobolevV q) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- Isometric continuous linear inclusion `EarlySeedSobolevV q →L[ℝ] EarlySeedVSpace`. -/
noncomputable def earlySeedSobolevIncl (q : Sec10CylinderQuotient) :
    EarlySeedSobolevV q →L[ℝ] EarlySeedVSpace :=
  (earlySeedSobolevSubspace q).subtypeL

/-- Continuous linear projection `EarlySeedSobolevV q →L[ℝ] EarlySeedHSpace` onto the `L²`
tensor component (proved injective below by `earlySeedSobolevToH_injective`). -/
noncomputable def earlySeedSobolevToH (q : Sec10CylinderQuotient) :
    EarlySeedSobolevV q →L[ℝ] EarlySeedHSpace :=
  earlySeedAmbientToH.comp (earlySeedSobolevIncl q)

/-- Canonical element of `EarlySeedSobolevV q` associated to a smooth symmetric `q`-invariant
cylinder `(0,2)`-tensor field `A` with finite `H¹(dμ)` norm. -/
noncomputable def earlySeedToSobolevV (q : Sec10CylinderQuotient)
    (A : EarlySeedCylField 2) : EarlySeedSobolevV q := by
  classical
  exact if h : IsSymmetricCylField A ∧ IsQuotientInvariantCylField q A ∧
      MemLp (earlySeedVRep A) 2 cylinderGaussianMeasure then
    ⟨earlySeedToV A,
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨A, h.1, h.2.1, h.2.2, rfl⟩)⟩
  else 0

theorem earlySeedToSobolevV_coe (q : Sec10CylinderQuotient) (A : EarlySeedCylField 2)
    (hS : IsSymmetricCylField A) (hI : IsQuotientInvariantCylField q A)
    (hM : MemLp (earlySeedVRep A) 2 cylinderGaussianMeasure) :
    (earlySeedToSobolevV q A : EarlySeedVSpace) = earlySeedToV A := by
  simp only [earlySeedToSobolevV, hS, hI, hM, and_self, ↓reduceDIte]

/-- Exact `H¹(Sym² T*Z, dμ)` norm identity for `EarlySeedSobolevV q`. -/
theorem earlySeedToSobolevV_enorm_sq (q : Sec10CylinderQuotient) (A : EarlySeedCylField 2)
    (hS : IsSymmetricCylField A) (hI : IsQuotientInvariantCylField q A)
    (hM : MemLp (earlySeedVRep A) 2 cylinderGaussianMeasure) :
    ‖earlySeedToSobolevV q A‖ₑ ^ 2 =
      ∫⁻ y, ENNReal.ofReal
        (Tensor0SBundle.normSq0S (I := Sec10CylModel) (M := Sec10Cyl)
            cylinderModelMetric y 2 (A y) +
          Tensor0SBundle.normSq0S (I := Sec10CylModel) (M := Sec10Cyl)
            cylinderModelMetric y 3
            (metricNabla0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric A y))
        ∂cylinderGaussianMeasure := by
  have hcoe : ‖earlySeedToSobolevV q A‖ₑ = ‖(earlySeedToSobolevV q A : EarlySeedVSpace)‖ₑ := rfl
  rw [hcoe, earlySeedToSobolevV_coe q A hS hI hM, earlySeedToV_enorm_sq A hM]

theorem earlySeedToSobolevV_sub (q : Sec10CylinderQuotient) (A B : EarlySeedCylField 2)
    (hSA : IsSymmetricCylField A) (hIA : IsQuotientInvariantCylField q A)
    (hMA : MemLp (earlySeedVRep A) 2 cylinderGaussianMeasure)
    (hSB : IsSymmetricCylField B) (hIB : IsQuotientInvariantCylField q B)
    (hMB : MemLp (earlySeedVRep B) 2 cylinderGaussianMeasure) :
    earlySeedToSobolevV q (A - B) =
      earlySeedToSobolevV q A - earlySeedToSobolevV q B := by
  apply Subtype.ext
  have hMAB : MemLp (earlySeedVRep (A - B)) 2 cylinderGaussianMeasure := by
    rw [show earlySeedVRep (A - B) = fun y => earlySeedVRep A y - earlySeedVRep B y from
      funext (earlySeedVRep_sub A B)]
    exact hMA.sub hMB
  rw [earlySeedToSobolevV_coe q (A - B) (isSymmetricCylField_sub hSA hSB)
      (isQuotientInvariantCylField_sub hIA hIB) hMAB,
    Submodule.coe_sub, earlySeedToSobolevV_coe q A hSA hIA hMA,
    earlySeedToSobolevV_coe q B hSB hIB hMB, earlySeedToV_sub A B hMA hMB]

theorem earlySeedToSobolevV_smul (q : Sec10CylinderQuotient) (c : ℝ) (A : EarlySeedCylField 2)
    (hS : IsSymmetricCylField A) (hI : IsQuotientInvariantCylField q A)
    (hM : MemLp (earlySeedVRep A) 2 cylinderGaussianMeasure) :
    earlySeedToSobolevV q (c • A) = c • earlySeedToSobolevV q A := by
  apply Subtype.ext
  have hMcA : MemLp (earlySeedVRep (c • A)) 2 cylinderGaussianMeasure := by
    rw [show earlySeedVRep (c • A) = fun y => c • earlySeedVRep A y from
      funext (earlySeedVRep_smul c A)]
    exact hM.const_smul c
  rw [earlySeedToSobolevV_coe q (c • A) (isSymmetricCylField_smul c hS)
      (isQuotientInvariantCylField_smul c hI) hMcA,
    Submodule.coe_smul_of_tower, earlySeedToSobolevV_coe q A hS hI hM,
    earlySeedToV_smul c A hM]

theorem earlySeedToSobolevV_continuousOn_of_joint_continuous
    (q : Sec10CylinderQuotient) (A : ℝ → EarlySeedCylField 2) {a b R : ℝ}
    (hSymm : ∀ s ∈ Set.Icc a b, IsSymmetricCylField (A s))
    (hInv : ∀ s ∈ Set.Icc a b, IsQuotientInvariantCylField q (A s))
    (hSupp : ∀ s ∈ Set.Icc a b, ∀ y : Sec10Cyl, R < |y.2| → earlySeedVRep (A s) y = 0)
    (hCont : ContinuousOn (fun p : ℝ × Sec10Cyl => earlySeedVRep (A p.1) p.2)
      (Set.Icc a b ×ˢ tube R)) :
    ContinuousOn (fun s : ℝ => earlySeedToSobolevV q (A s)) (Set.Icc a b) := by
  rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
  have hV : ContinuousOn (fun s : ℝ => earlySeedToV (A s)) (Set.Icc a b) :=
    earlySeedToV_continuousOn_of_joint_continuous A hCont hSupp
  refine hV.congr fun s hs => ?_
  exact earlySeedToSobolevV_coe q (A s) (hSymm s hs) (hInv s hs)
    (earlySeedVRep_memLp_of_support_in_tube (A s) (hSupp s hs))

/-! ## Injectivity of `earlySeedSobolevToH`: exclusion of `(0, W)` pairs (`W ≠ 0`) -/

/-- The three smooth gradient frame fields on `(SpatialNeckSphere, sphereMetric)` corresponding
to the ambient embedding coordinates `√2 · p_k` (`k : Fin 3`). -/
private noncomputable def earlySeedSphCoordFun (k : Fin 3) (p : SpatialNeckSphere) : ℝ :=
  Real.sqrt 2 * (p : EuclideanSpace ℝ (Fin 3)) k

private lemma earlySeedSphCoordFun_contMDiff (k : Fin 3) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (earlySeedSphCoordFun k) := by
  have hcoe : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun p : SpatialNeckSphere => (p : EuclideanSpace ℝ (Fin 3))) :=
    contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2) (m := ∞)
  have hproj : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ) ∞
      (fun w : EuclideanSpace ℝ (Fin 3) => w k) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff (n := ∞)).contMDiff
  have hmul : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun r : ℝ => Real.sqrt 2 * r) :=
    (contDiff_const.mul contDiff_id : ContDiff ℝ ∞ _).contMDiff
  exact hmul.comp (hproj.comp hcoe)

private noncomputable def earlySeedSphFrame (k : Fin 3) :
    Cₛ^∞⟮𝓡 2; EuclideanSpace ℝ (Fin 2), (TangentSpace (𝓡 2) : SpatialNeckSphere → Type _)⟯ :=
  gradG (I := 𝓡 2) sphereMetric ⟨earlySeedSphCoordFun k, earlySeedSphCoordFun_contMDiff k⟩

private lemma earlySeedFrame_eq_sphFrame (k : Fin 3) (y : Sec10Cyl) :
    earlySeedFrame ⟨k.1, by omega⟩ y =
      (earlySeedSphFrame k y.1, (0 : TangentSpace 𝓘(ℝ, ℝ) y.2)) := by
  set lhs := earlySeedFrame ⟨k.1, by omega⟩ y
  set rhs : TangentSpace Sec10CylModel y :=
    (earlySeedSphFrame k y.1, (0 : TangentSpace 𝓘(ℝ, ℝ) y.2))
  have hdiff : ∀ v : TangentSpace Sec10CylModel y,
      cylinderModelMetric.inner y (lhs - rhs) v = 0 := by
    intro v
    rw [map_sub, sub_apply]
    let v1 : TangentSpace (𝓡 2) y.1 := v.1
    have h1 : cylinderModelMetric.inner y lhs v =
        Real.sqrt 2 * (dIncl (n := 2) y.1 v1) k := by
      simpa [lhs, v1] using earlySeedFrame_inner_lt_three ⟨k.1, by omega⟩ k.isLt y v
    have h2 : cylinderModelMetric.inner y rhs v =
        Real.sqrt 2 * (dIncl (n := 2) y.1 v1) k := by
      change (roundTwoSphereShrinkerMetric.prod (euclideanMetric (E := ℝ))).inner y rhs v = _
      rw [SmoothRiemannianMetric.prod_inner]
      have h0 : (euclideanMetric (E := ℝ)).inner y.2 (0 : TangentSpace 𝓘(ℝ, ℝ) y.2) v.2 = 0 := by
        rw [map_zero]
        rfl
      rw [h0, add_zero]
      have hsph_eq : roundTwoSphereShrinkerMetric.inner y.1 (earlySeedSphFrame k y.1) v1 =
          sphereMetric.inner y.1 (earlySeedSphFrame k y.1) v1 := by
        have hr : roundSphereShrinkerRadius 2 ^ 2 = 2 := by
          rw [roundSphereShrinkerRadius_sq (by decide)]
          norm_num
        dsimp only [roundTwoSphereShrinkerMetric, roundSphereShrinkerMetric, sphereMetric]
        erw [scaleMetric_inner (hc := by rw [hr]; norm_num),
          scaleMetric_inner (hc := by norm_num), hr]
      change roundTwoSphereShrinkerMetric.inner y.1 (earlySeedSphFrame k y.1) v1 = _
      rw [hsph_eq]
      change sphereMetric.inner y.1
          (gradFun (I := 𝓡 2) sphereMetric (earlySeedSphCoordFun k) y.1) v1 = _
      rw [inner_gradFun]
      have hfun : earlySeedSphCoordFun k =
          (fun r : ℝ => Real.sqrt 2 * r) ∘
          (fun w : EuclideanSpace ℝ (Fin 3) => w k) ∘
          (fun p : SpatialNeckSphere => (p : EuclideanSpace ℝ (Fin 3))) := rfl
      rw [hfun]
      have h2m : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (fun p : SpatialNeckSphere => (p : EuclideanSpace ℝ (Fin 3))) y.1 :=
        (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2) (m := ∞)).mdifferentiableAt
          (by simp)
      have h3m : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ)
          (fun w : EuclideanSpace ℝ (Fin 3) => w k) (y.1 : EuclideanSpace ℝ (Fin 3)) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp)
      have h4m : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => Real.sqrt 2 * r)
          ((y.1 : EuclideanSpace ℝ (Fin 3)) k) :=
        ((contDiff_const.mul contDiff_id : ContDiff ℝ ∞ _).contMDiff).mdifferentiableAt (by simp)
      rw [mfderiv_comp y.1 h4m (h3m.comp y.1 h2m), mfderiv_comp y.1 h3m h2m]
      simp only [ContinuousLinearMap.comp_apply, Function.comp_apply]
      have hproj :
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ)
            (fun w : EuclideanSpace ℝ (Fin 3) => w k) (y.1 : EuclideanSpace ℝ (Fin 3))
            (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
              (fun p : SpatialNeckSphere => (p : EuclideanSpace ℝ (Fin 3))) y.1 v1) =
          (dIncl (n := 2) y.1 v1) k := by
        change mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ)
          (EuclideanSpace.proj (𝕜 := ℝ) k) _ _ = _
        rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
        rfl
      change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => Real.sqrt 2 * r)
          ((y.1 : EuclideanSpace ℝ (Fin 3)) k))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ)
            (fun w : EuclideanSpace ℝ (Fin 3) => w k) (y.1 : EuclideanSpace ℝ (Fin 3))
            (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
              (fun p : SpatialNeckSphere => (p : EuclideanSpace ℝ (Fin 3))) y.1 v1)) = _
      rw [hproj]
      change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Real.sqrt 2 • ContinuousLinearMap.id ℝ ℝ) _ _ = _
      rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
      rfl
    linarith
  by_contra hne
  have hpos := cylinderModelMetric.pos y (lhs - rhs) (sub_ne_zero.mpr hne)
  linarith [hdiff (lhs - rhs)]

/-- Integration by parts along the axial frame field `earlySeedFrame 3 = ∂_x` against the
Gaussian measure `cylinderGaussianMeasure`. -/
private lemma earlySeed_ibp_axial
    (f : Sec10Cyl → ℝ) (hf : ContMDiff Sec10CylModel 𝓘(ℝ, ℝ) ∞ f)
    (φS : SpatialNeckSphere → ℝ) (hφS : Continuous φS)
    (φR : ℝ → ℝ) (hφR : ContDiff ℝ ∞ φR) (hφR_supp : HasCompactSupport φR) :
    ∫ y : Sec10Cyl, (φS y.1 * φR y.2) *
        mvfderiv (I := Sec10CylModel) f y (earlySeedFrame 3 y) ∂cylinderGaussianMeasure =
      -∫ y : Sec10Cyl, f y *
        (φS y.1 * (deriv φR y.2 - (y.2 / 2) * φR y.2)) ∂cylinderGaussianMeasure := by
  have hderiv_eq : ∀ y : Sec10Cyl,
      mvfderiv (I := Sec10CylModel) f y (earlySeedFrame 3 y) =
        deriv (fun t : ℝ => f (y.1, t)) y.2 := by
    intro y
    have hcomp : (fun t : ℝ => f (y.1, t)) = f ∘ (fun t : ℝ => (y.1, t)) := rfl
    have hcurve : ContMDiff 𝓘(ℝ, ℝ) Sec10CylModel ∞ (fun t : ℝ => (y.1, t)) :=
      contMDiff_const.prodMk contMDiff_id
    have h1 := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := Sec10CylModel) (I'' := 𝓘(ℝ, ℝ))
      y.2 (hf.mdifferentiableAt (by simp)) (hcurve.mdifferentiableAt (by simp))
    have hvel : mfderiv 𝓘(ℝ, ℝ) Sec10CylModel (fun t : ℝ => (y.1, t)) y.2
        (1 : TangentSpace 𝓘(ℝ, ℝ) y.2) = earlySeedFrame 3 y := by
      have hfs : earlySeedFrame 3 y = ((0 : TangentSpace (𝓡 2) y.1), (1 : ℝ)) := by
        set lhs := earlySeedFrame 3 y
        set rhs : TangentSpace Sec10CylModel y := ((0 : TangentSpace (𝓡 2) y.1), (1 : ℝ))
        by_contra hne
        have hpos := cylinderModelMetric.pos y (lhs - rhs) (sub_ne_zero.mpr hne)
        have h0 : cylinderModelMetric.inner y (lhs - rhs) (lhs - rhs) = 0 := by
          have hsub : cylinderModelMetric.inner y (lhs - rhs) (lhs - rhs) =
              cylinderModelMetric.inner y lhs (lhs - rhs) -
                cylinderModelMetric.inner y rhs (lhs - rhs) := by
            rw [map_sub (cylinderModelMetric.inner y) lhs rhs, sub_apply]
          rw [hsub, earlySeedFrame_inner_three]
          have hr : cylinderModelMetric.inner y rhs (lhs - rhs) = (lhs - rhs).2 := by
            rw [cylinderModelMetric_inner_eq]
            simp [rhs]
          linarith
        linarith
      rw [hfs]
      have hprod := mfderiv_prodMk (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 2) (I'' := 𝓘(ℝ, ℝ))
        (f := fun _ : ℝ => y.1) (g := id) (x := y.2)
        ((contMDiff_const (n := ∞)).mdifferentiableAt (by simp))
        ((contMDiff_id (n := ∞)).mdifferentiableAt (by simp))
      change (mfderiv 𝓘(ℝ, ℝ) Sec10CylModel (fun t : ℝ => (y.1, id t)) y.2)
        (1 : TangentSpace 𝓘(ℝ, ℝ) y.2) = _
      rw [hprod]
      simp [mfderiv_const, mfderiv_id]
      rfl
    have h2 := congrArg (fun L : TangentSpace 𝓘(ℝ, ℝ) y.2 →L[ℝ] ℝ =>
      L (1 : TangentSpace 𝓘(ℝ, ℝ) y.2)) h1
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => f (y.1, t)) y.2
        (1 : TangentSpace 𝓘(ℝ, ℝ) y.2) =
      mfderiv Sec10CylModel 𝓘(ℝ, ℝ) f y
        (mfderiv 𝓘(ℝ, ℝ) Sec10CylModel (fun t : ℝ => (y.1, t)) y.2
          (1 : TangentSpace 𝓘(ℝ, ℝ) y.2)) at h2
    rw [hvel] at h2
    have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => f (y.1, t)) y.2
        (1 : TangentSpace 𝓘(ℝ, ℝ) y.2) = deriv (fun t : ℝ => f (y.1, t)) y.2 := by
      rw [mfderiv_eq_fderiv]
      rfl
    exact h2.symm.trans h3
  obtain ⟨R, hR⟩ := hφR_supp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let R1 : ℝ := max R 0 + 1
  have hR1_pos : 0 < R1 := by positivity
  have hφR_zero : ∀ t : ℝ, R1 ≤ |t| → φR t = 0 ∧ deriv φR t = 0 := by
    intro t ht
    have hnot : t ∉ tsupport φR := by
      intro hmem
      have hle : |t| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hR hmem
      have : R < R1 := lt_of_le_of_lt (le_max_left R 0) (lt_add_one _)
      linarith
    have hnhds : φR =ᶠ[𝓝 t] 0 := by
      rw [Filter.eventuallyEq_iff_exists_mem]
      refine ⟨(tsupport φR)ᶜ, (isClosed_tsupport φR).isOpen_compl.mem_nhds hnot, ?_⟩
      intro x hx
      exact image_eq_zero_of_notMem_tsupport hx
    exact ⟨hnhds.eq_of_nhds, by rw [hnhds.deriv_eq]; simp⟩
  have hslice : ∀ p : SpatialNeckSphere,
      ∫ t : ℝ, φR t * deriv (fun s : ℝ => f (p, s)) t ∂(ProbabilityTheory.gaussianReal 0 2) =
        -∫ t : ℝ, f (p, t) * (deriv φR t - (t / 2) * φR t)
          ∂(ProbabilityTheory.gaussianReal 0 2) := by
    intro p
    have hfp : ContDiff ℝ ∞ (fun t : ℝ => f (p, t)) := by
      have hmd : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => f (p, t)) :=
        hf.comp (contMDiff_const.prodMk contMDiff_id)
      exact contMDiff_iff_contDiff.mp hmd
    have hgauss : ProbabilityTheory.gaussianReal 0 2 =
        volume.withDensity (ProbabilityTheory.gaussianPDF 0 2) :=
      ProbabilityTheory.gaussianReal_of_var_ne_zero 0 (by norm_num)
    rw [hgauss,
      integral_withDensity_eq_integral_toReal_smul
        (ProbabilityTheory.measurable_gaussianPDF 0 2)
        (ae_of_all _ fun x => ProbabilityTheory.gaussianPDF_lt_top),
      integral_withDensity_eq_integral_toReal_smul
        (ProbabilityTheory.measurable_gaussianPDF 0 2)
        (ae_of_all _ fun x => ProbabilityTheory.gaussianPDF_lt_top)]
    have hpdf : ∀ x : ℝ, (ProbabilityTheory.gaussianPDF 0 2 x).toReal =
        ProbabilityTheory.gaussianPDFReal 0 2 x := fun x =>
      ENNReal.toReal_ofReal (ProbabilityTheory.gaussianPDFReal_nonneg 0 2 x)
    simp_rw [hpdf, smul_eq_mul]
    let gR : ℝ → ℝ := fun t => ProbabilityTheory.gaussianPDFReal 0 2 t
    have hgR_deriv : ∀ t : ℝ, HasDerivAt gR (-(t / 2) * gR t) t := by
      intro t
      have hdef : gR = fun x =>
          (Real.sqrt (2 * Real.pi * (2 : ℝ)))⁻¹ * Real.exp (-(x ^ 2) / 4) := by
        funext x
        simp only [gR, ProbabilityTheory.gaussianPDFReal, sub_zero, NNReal.coe_ofNat]
        ring_nf
      rw [hdef]
      have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2) / 4) (-(t / 2)) t := by
        have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        have h1' := hp.neg.div_const 4
        convert h1' using 1
        ring
      have h2 := h1.exp
      have h3 := h2.const_mul (Real.sqrt (2 * Real.pi * (2 : ℝ)))⁻¹
      convert h3 using 1
      ring
    have hu_deriv : ∀ t : ℝ, HasDerivAt (fun x => gR x * φR x)
        (gR t * (deriv φR t - (t / 2) * φR t)) t := by
      intro t
      have h1 := (hgR_deriv t).mul (hφR.differentiable (by simp) t).hasDerivAt
      convert h1 using 1
      ring
    have hv_deriv : ∀ t : ℝ, HasDerivAt (fun x => f (p, x)) (deriv (fun s => f (p, s)) t) t :=
      fun t => (hfp.differentiable (by simp) t).hasDerivAt
    have hL_mul : (fun t : ℝ => gR t * (φR t * deriv (fun s : ℝ => f (p, s)) t)) =
        fun t : ℝ => (gR t * φR t) * deriv (fun s : ℝ => f (p, s)) t := funext fun _ => by ring
    have hR_mul : (fun t : ℝ => gR t * (f (p, t) * (deriv φR t - (t / 2) * φR t))) =
        fun t : ℝ => (gR t * (deriv φR t - (t / 2) * φR t)) * f (p, t) := funext fun _ => by ring
    have hL_eq :
        ∫ t : ℝ, gR t * (φR t * deriv (fun s : ℝ => f (p, s)) t) =
          ∫ t in (-R1)..R1, (gR t * φR t) * deriv (fun s : ℝ => f (p, s)) t := by
      rw [hL_mul, intervalIntegral.integral_of_le (by linarith)]
      rw [← MeasureTheory.integral_Icc_eq_integral_Ioc]
      symm
      refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
      have hgt : R1 < |t| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with hlt | hgt
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have h0 := (hφR_zero t hgt.le).1
      simp [h0]
    have hR_eq :
        ∫ t : ℝ, gR t * (f (p, t) * (deriv φR t - (t / 2) * φR t)) =
          ∫ t in (-R1)..R1, (gR t * (deriv φR t - (t / 2) * φR t)) * f (p, t) := by
      rw [hR_mul, intervalIntegral.integral_of_le (by linarith)]
      rw [← MeasureTheory.integral_Icc_eq_integral_Ioc]
      symm
      refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
      have hgt : R1 < |t| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with hlt | hgt
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      obtain ⟨h0, hd0⟩ := hφR_zero t hgt.le
      simp [h0, hd0]
    rw [hL_eq, hR_eq]
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun x => gR x * φR x) (v := fun x => f (p, x))
      (u' := fun t => gR t * (deriv φR t - (t / 2) * φR t))
      (v' := fun t => deriv (fun s => f (p, s)) t)
      (a := -R1) (b := R1)
      (fun x _ => hu_deriv x) (fun x _ => hv_deriv x)
      ((by
        have hg_cont : Continuous gR := by
          unfold gR ProbabilityTheory.gaussianPDFReal
          fun_prop
        exact (hg_cont.mul ((hφR.continuous_deriv (by simp)).sub
          ((continuous_id.div_const 2).mul hφR.continuous))).intervalIntegrable _ _))
      ((hfp.continuous_deriv (by simp)).intervalIntegrable _ _)
    have hb1 : φR R1 = 0 := (hφR_zero R1 (by rw [abs_of_pos hR1_pos])).1
    have hb2 : φR (-R1) = 0 := (hφR_zero (-R1) (by rw [abs_neg, abs_of_pos hR1_pos])).1
    simp only [hb1, hb2, mul_zero, zero_mul, sub_zero, zero_sub] at hibp
    exact hibp
  have hintL : Integrable (fun y : Sec10Cyl =>
      (φS y.1 * φR y.2) * mvfderiv (I := Sec10CylModel) f y (earlySeedFrame 3 y))
      cylinderGaussianMeasure := by
    have hcont : Continuous (fun y : Sec10Cyl =>
        (φS y.1 * φR y.2) * mvfderiv (I := Sec10CylModel) f y (earlySeedFrame 3 y)) := by
      have h1 : Continuous (fun y : Sec10Cyl =>
          mvfderiv (I := Sec10CylModel) f y (earlySeedFrame 3 y)) := by
        change Continuous (fun y : Sec10Cyl =>
          tangentSectionAction (earlySeedFrame 3) f y)
        exact (tangentSectionAction_contMDiff (earlySeedFrame 3) hf).continuous
      exact ((hφS.comp continuous_fst).mul (hφR.continuous.comp continuous_snd)).mul h1
    have hsupp : ∀ y : Sec10Cyl, R1 < |y.2| →
        (φS y.1 * φR y.2) * mvfderiv (I := Sec10CylModel) f y (earlySeedFrame 3 y) = 0 := by
      intro y hy
      simp [(hφR_zero y.2 hy.le).1]
    obtain ⟨C, hC⟩ := (isCompact_tube R1).exists_bound_of_continuousOn hcont.continuousOn
    refine Integrable.mono' (integrable_const (max 0 C)) hcont.aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    by_cases hy : |y.2| ≤ R1
    · exact (hC y hy).trans (le_max_right 0 C)
    · rw [hsupp y (lt_of_not_ge hy), norm_zero]; exact le_max_left 0 C
  have hintR : Integrable (fun y : Sec10Cyl =>
      f y * (φS y.1 * (deriv φR y.2 - (y.2 / 2) * φR y.2)))
      cylinderGaussianMeasure := by
    have hcont : Continuous (fun y : Sec10Cyl =>
        f y * (φS y.1 * (deriv φR y.2 - (y.2 / 2) * φR y.2))) :=
      hf.continuous.mul ((hφS.comp continuous_fst).mul
        (((hφR.continuous_deriv (by simp)).comp continuous_snd).sub
          ((continuous_snd.div_const 2).mul (hφR.continuous.comp continuous_snd))))
    have hsupp : ∀ y : Sec10Cyl, R1 < |y.2| →
        f y * (φS y.1 * (deriv φR y.2 - (y.2 / 2) * φR y.2)) = 0 := by
      intro y hy
      obtain ⟨h0, hd0⟩ := hφR_zero y.2 hy.le
      simp [h0, hd0]
    obtain ⟨C, hC⟩ := (isCompact_tube R1).exists_bound_of_continuousOn hcont.continuousOn
    refine Integrable.mono' (integrable_const (max 0 C)) hcont.aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    by_cases hy : |y.2| ≤ R1
    · exact (hC y hy).trans (le_max_right 0 C)
    · rw [hsupp y (lt_of_not_ge hy), norm_zero]; exact le_max_left 0 C
  have : IsProbabilityMeasure sphereAreaMeasure := ⟨sphereAreaMeasure_univ⟩
  rw [cylinderGaussianMeasure, MeasureTheory.integral_prod _ hintL,
    MeasureTheory.integral_prod _ hintR, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  have h1 : (fun t : ℝ => (φS p * φR t) * mvfderiv (I := Sec10CylModel) f (p, t)
      (earlySeedFrame 3 (p, t))) =
      fun t : ℝ => φS p * (φR t * deriv (fun s : ℝ => f (p, s)) t) := by
    funext t
    rw [hderiv_eq (p, t)]
    ring
  have h2 : (fun t : ℝ => f (p, t) * (φS p * (deriv φR t - (t / 2) * φR t))) =
      fun t : ℝ => φS p * (f (p, t) * (deriv φR t - (t / 2) * φR t)) :=
    funext fun _ => by ring
  rw [h1, h2, integral_const_mul, integral_const_mul, hslice p]
  ring

/-- Integration by parts along the spherical frame fields `earlySeedFrame ⟨k, hk⟩` (`k : Fin 3`)
against `cylinderGaussianMeasure`. -/
private lemma earlySeed_ibp_sphere (k : Fin 3)
    (f : Sec10Cyl → ℝ) (hf : ContMDiff Sec10CylModel 𝓘(ℝ, ℝ) ∞ f)
    (φS : SpatialNeckSphere → ℝ) (hφS : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ φS)
    (φR : ℝ → ℝ) (hφR : Continuous φR) (hφR_supp : HasCompactSupport φR) :
    ∫ y : Sec10Cyl, (φS y.1 * φR y.2) *
        mvfderiv (I := Sec10CylModel) f y (earlySeedFrame ⟨k.1, by omega⟩ y)
        ∂cylinderGaussianMeasure =
      -∫ y : Sec10Cyl, f y *
        ((tangentSectionAction (earlySeedSphFrame k) φS y.1 +
          φS y.1 * divergenceG (I := 𝓡 2) sphereMetric
            (earlySeedSphFrame k) y.1) * φR y.2) ∂cylinderGaussianMeasure := by
  have hderiv_eq : ∀ y : Sec10Cyl,
      mvfderiv (I := Sec10CylModel) f y (earlySeedFrame ⟨k.1, by omega⟩ y) =
        tangentSectionAction (earlySeedSphFrame k) (fun p => f (p, y.2)) y.1 := by
    intro y
    have hcurve : ContMDiff (𝓡 2) Sec10CylModel ∞ (fun p : SpatialNeckSphere => (p, y.2)) :=
      contMDiff_id.prodMk contMDiff_const
    have h1 := mfderiv_comp (I := 𝓡 2) (I' := Sec10CylModel) (I'' := 𝓘(ℝ, ℝ))
      y.1 (hf.mdifferentiableAt (by simp)) (hcurve.mdifferentiableAt (by simp))
    have hprod := mfderiv_prodMk (I := 𝓡 2) (I' := 𝓡 2) (I'' := 𝓘(ℝ, ℝ))
      (f := id) (g := fun _ : SpatialNeckSphere => y.2) (x := y.1)
      ((contMDiff_id (n := ∞)).mdifferentiableAt (by simp))
      ((contMDiff_const (n := ∞)).mdifferentiableAt (by simp))
    have hvel : mfderiv (𝓡 2) Sec10CylModel (fun p : SpatialNeckSphere => (p, y.2)) y.1
        (earlySeedSphFrame k y.1) = earlySeedFrame ⟨k.1, by omega⟩ y := by
      rw [earlySeedFrame_eq_sphFrame k y]
      change (mfderiv (𝓡 2) Sec10CylModel (fun p : SpatialNeckSphere => (id p, y.2)) y.1)
        (earlySeedSphFrame k y.1) = _
      rw [hprod]
      simp [mfderiv_id, mfderiv_const]
      rfl
    have h2 := congrArg
      (fun L : TangentSpace (𝓡 2) y.1 →L[ℝ] ℝ => L (earlySeedSphFrame k y.1)) h1
    change tangentSectionAction (earlySeedSphFrame k) (fun p => f (p, y.2)) y.1 =
      mfderiv Sec10CylModel 𝓘(ℝ, ℝ) f y
        (mfderiv (𝓡 2) Sec10CylModel (fun p : SpatialNeckSphere => (p, y.2)) y.1
          (earlySeedSphFrame k y.1)) at h2
    rw [hvel] at h2
    exact h2.symm
  obtain ⟨R, hR⟩ := hφR_supp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let R1 : ℝ := max R 0 + 1
  have hφR_zero : ∀ t : ℝ, R1 < |t| → φR t = 0 := by
    intro t ht
    refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
    have hle : |t| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hR hmem
    have : R < R1 := lt_of_le_of_lt (le_max_left R 0) (lt_add_one _)
    linarith
  have hslice : ∀ t : ℝ,
      ∫ p : SpatialNeckSphere,
          φS p * tangentSectionAction (earlySeedSphFrame k)
            (fun q => f (q, t)) p ∂sphereAreaMeasure =
        -∫ p : SpatialNeckSphere,
          f (p, t) *
            (tangentSectionAction (earlySeedSphFrame k) φS p +
              φS p * divergenceG (I := 𝓡 2) sphereMetric
                (earlySeedSphFrame k) p) ∂sphereAreaMeasure := by
    intro t
    have hft : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun q : SpatialNeckSphere => f (q, t)) :=
      hf.comp (contMDiff_id.prodMk contMDiff_const)
    have hmul : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun q : SpatialNeckSphere => φS q * f (q, t)) :=
      hφS.mul hft
    have hibp := integral_tangentSectionAction_eq_neg_integral_smul_divergence
      (I := 𝓡 2) sphereMetric hmul (earlySeedSphFrame k) (HasCompactSupport.of_compactSpace _)
    have hprod : ∀ p : SpatialNeckSphere,
        tangentSectionAction (earlySeedSphFrame k)
            (fun q => φS q * f (q, t)) p =
          tangentSectionAction (earlySeedSphFrame k) φS p * f (p, t) +
            φS p * tangentSectionAction (earlySeedSphFrame k)
              (fun q => f (q, t)) p := by
      intro p
      exact tangentSectionAction_mul (I := 𝓡 2) (earlySeedSphFrame k) hφS hft p
    have hint1 : Integrable (fun p : SpatialNeckSphere =>
        tangentSectionAction (earlySeedSphFrame k) φS p * f (p, t))
        (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := 𝓡 2)
          (M := CylinderSphere) sphereMetric) :=
      ((tangentSectionAction_contMDiff (earlySeedSphFrame k) hφS).continuous.mul
        hft.continuous).integrable_of_hasCompactSupport_riemannianVolumeMeasure sphereMetric
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun p : SpatialNeckSphere =>
        φS p * tangentSectionAction (earlySeedSphFrame k)
          (fun q => f (q, t)) p)
        (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := 𝓡 2)
          (M := CylinderSphere) sphereMetric) := by
      have hcont2 : Continuous (fun p : SpatialNeckSphere =>
          φS p * tangentSectionAction (earlySeedSphFrame k) (fun q => f (q, t)) p) :=
        hφS.continuous.mul
          (tangentSectionAction_contMDiff (earlySeedSphFrame k) hft).continuous
      exact hcont2.integrable_of_hasCompactSupport_riemannianVolumeMeasure
        sphereMetric (HasCompactSupport.of_compactSpace _)
    have hint3 : Integrable (fun p : SpatialNeckSphere =>
        (φS p * f (p, t)) *
          divergenceG (I := 𝓡 2) sphereMetric (earlySeedSphFrame k) p)
        (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := 𝓡 2)
          (M := CylinderSphere) sphereMetric) := by
      have hcont3 : Continuous (fun p : SpatialNeckSphere =>
          (φS p * f (p, t)) * divergenceG (I := 𝓡 2) sphereMetric (earlySeedSphFrame k) p) :=
        (hφS.continuous.mul hft.continuous).mul
          (divergence_g_contMDiff sphereMetric (earlySeedSphFrame k)).continuous
      exact hcont3.integrable_of_hasCompactSupport_riemannianVolumeMeasure
        sphereMetric (HasCompactSupport.of_compactSpace _)
    have hvol_eq :
        ∫ p : SpatialNeckSphere,
            φS p * tangentSectionAction (earlySeedSphFrame k)
              (fun q => f (q, t)) p
            ∂(DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := 𝓡 2)
              (M := CylinderSphere) sphereMetric) =
          -∫ p : SpatialNeckSphere,
            f (p, t) *
              (tangentSectionAction (earlySeedSphFrame k) φS p +
                φS p * divergenceG (I := 𝓡 2) sphereMetric
                  (earlySeedSphFrame k) p)
            ∂(DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := 𝓡 2)
              (M := CylinderSphere) sphereMetric) := by
      have h1 : ∫ p : SpatialNeckSphere,
            tangentSectionAction (earlySeedSphFrame k)
              (fun q => φS q * f (q, t)) p
            ∂(DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := 𝓡 2)
              (M := CylinderSphere) sphereMetric) =
          (∫ p, tangentSectionAction (earlySeedSphFrame k) φS p * f (p, t)
            ∂(DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := 𝓡 2)
              (M := CylinderSphere) sphereMetric)) +
          (∫ p, φS p * tangentSectionAction (earlySeedSphFrame k)
              (fun q => f (q, t)) p
            ∂(DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := 𝓡 2)
              (M := CylinderSphere) sphereMetric)) := by
        rw [← integral_add hint1 hint2]
        exact integral_congr_ae (ae_of_all _ hprod)
      have h2 : ∫ p : SpatialNeckSphere,
            f (p, t) *
              (tangentSectionAction (earlySeedSphFrame k) φS p +
                φS p * divergenceG (I := 𝓡 2) sphereMetric
                  (earlySeedSphFrame k) p)
            ∂(DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := 𝓡 2)
              (M := CylinderSphere) sphereMetric) =
          (∫ p, tangentSectionAction (earlySeedSphFrame k) φS p * f (p, t)
            ∂(DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := 𝓡 2)
              (M := CylinderSphere) sphereMetric)) +
          (∫ p, (φS p * f (p, t)) *
              divergenceG (I := 𝓡 2) sphereMetric (earlySeedSphFrame k) p
            ∂(DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := 𝓡 2)
              (M := CylinderSphere) sphereMetric)) := by
        rw [← integral_add hint1 hint3]
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        ring
      linarith
    unfold sphereAreaMeasure
    rw [integral_smul_measure, integral_smul_measure, hvol_eq]
    simp [smul_eq_mul]
  have hintL : Integrable (fun y : Sec10Cyl =>
      (φS y.1 * φR y.2) *
        mvfderiv (I := Sec10CylModel) f y (earlySeedFrame ⟨k.1, by omega⟩ y))
      cylinderGaussianMeasure := by
    have hcont : Continuous (fun y : Sec10Cyl =>
        (φS y.1 * φR y.2) *
          mvfderiv (I := Sec10CylModel) f y (earlySeedFrame ⟨k.1, by omega⟩ y)) := by
      have h1 : Continuous (fun y : Sec10Cyl =>
          mvfderiv (I := Sec10CylModel) f y (earlySeedFrame ⟨k.1, by omega⟩ y)) := by
        change Continuous (fun y : Sec10Cyl =>
          tangentSectionAction (earlySeedFrame ⟨k.1, by omega⟩) f y)
        exact (tangentSectionAction_contMDiff
          (earlySeedFrame ⟨k.1, by omega⟩) hf).continuous
      exact ((hφS.continuous.comp continuous_fst).mul (hφR.comp continuous_snd)).mul h1
    obtain ⟨C, hC⟩ := (isCompact_tube R1).exists_bound_of_continuousOn hcont.continuousOn
    refine Integrable.mono' (integrable_const (max 0 C)) hcont.aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    by_cases hy : |y.2| ≤ R1
    · exact (hC y hy).trans (le_max_right 0 C)
    · rw [hφR_zero y.2 (lt_of_not_ge hy)]; simp
  have hintR : Integrable (fun y : Sec10Cyl =>
      f y * ((tangentSectionAction (earlySeedSphFrame k) φS y.1 +
        φS y.1 * divergenceG (I := 𝓡 2) sphereMetric
          (earlySeedSphFrame k) y.1) * φR y.2))
      cylinderGaussianMeasure := by
    have hcont : Continuous (fun y : Sec10Cyl =>
        f y * ((tangentSectionAction (earlySeedSphFrame k) φS y.1 +
          φS y.1 * divergenceG (I := 𝓡 2) sphereMetric
            (earlySeedSphFrame k) y.1) * φR y.2)) :=
      hf.continuous.mul
        ((((tangentSectionAction_contMDiff (earlySeedSphFrame k) hφS).continuous.add
            (hφS.continuous.mul
              (divergence_g_contMDiff sphereMetric
                (earlySeedSphFrame k)).continuous)).comp continuous_fst).mul
          (hφR.comp continuous_snd))
    obtain ⟨C, hC⟩ := (isCompact_tube R1).exists_bound_of_continuousOn hcont.continuousOn
    refine Integrable.mono' (integrable_const (max 0 C)) hcont.aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    by_cases hy : |y.2| ≤ R1
    · exact (hC y hy).trans (le_max_right 0 C)
    · rw [hφR_zero y.2 (lt_of_not_ge hy)]; simp
  have : IsProbabilityMeasure sphereAreaMeasure := ⟨sphereAreaMeasure_univ⟩
  rw [cylinderGaussianMeasure, MeasureTheory.integral_prod_symm _ hintL,
    MeasureTheory.integral_prod_symm _ hintR, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  have h1 : (fun p : SpatialNeckSphere =>
      (φS p * φR t) * mvfderiv (I := Sec10CylModel) f (p, t)
        (earlySeedFrame ⟨k.1, by omega⟩ (p, t))) =
      fun p : SpatialNeckSphere =>
        φR t * (φS p * tangentSectionAction (earlySeedSphFrame k)
          (fun q => f (q, t)) p) := by
    funext p
    rw [hderiv_eq (p, t)]
    ring
  have h2 : (fun p : SpatialNeckSphere =>
      f (p, t) * ((tangentSectionAction (earlySeedSphFrame k) φS p +
        φS p * divergenceG (I := 𝓡 2) sphereMetric
          (earlySeedSphFrame k) p) * φR t)) =
      fun p : SpatialNeckSphere =>
        φR t * (f (p, t) * (tangentSectionAction (earlySeedSphFrame k) φS p +
          φS p * divergenceG (I := 𝓡 2) sphereMetric
            (earlySeedSphFrame k) p)) := funext fun _ => by ring
  rw [h1, h2, integral_const_mul, integral_const_mul, hslice t]
  ring

/-- Connection coefficients `Γ_{ij}^k = ⟨e_k, ∇_{e_i} e_j⟩_ḡ` of the global Parseval frame. -/
noncomputable def earlySeedFrameConnCoeff (i j k : Fin 4) (y : Sec10Cyl) : ℝ :=
  cylinderModelMetric.inner y (earlySeedFrame k y)
    ((leviCivitaConnection (I := Sec10CylModel) cylinderModelMetric).toFun
      (fun z => earlySeedFrame j z) y (earlySeedFrame i y))

lemma earlySeedFrameConnCoeff_continuous (i j k : Fin 4) :
    Continuous (earlySeedFrameConnCoeff i j k) := by
  have hcov_loc := leviCivitaConnection_contMDiffCovariantDerivativeLocally
    (I := Sec10CylModel) cylinderModelMetric (u := Set.univ) isOpen_univ
  have hhom : ContMDiffOn Sec10CylModel
      (Sec10CylModel.prod 𝓘(ℝ, CylinderModelSpace →L[ℝ] CylinderModelSpace)) ∞
      (fun z : Sec10Cyl =>
        (⟨z, (leviCivitaConnection (I := Sec10CylModel) cylinderModelMetric).toFun
          (fun w => earlySeedFrame j w) z⟩ :
          TotalSpace (CylinderModelSpace →L[ℝ] CylinderModelSpace)
            (fun z => TangentSpace Sec10CylModel z →L[ℝ] TangentSpace Sec10CylModel z)))
      Set.univ :=
    hcov_loc.1 (σ := fun w => earlySeedFrame j w)
      (by simpa using (earlySeedFrame j).contMDiff.contMDiffOn)
  have hcov_sec : ContMDiffOn Sec10CylModel (Sec10CylModel.prod 𝓘(ℝ, CylinderModelSpace)) ∞
      (fun z : Sec10Cyl =>
        (⟨z, (leviCivitaConnection (I := Sec10CylModel) cylinderModelMetric).toFun
          (fun w => earlySeedFrame j w) z (earlySeedFrame i z)⟩ :
          TotalSpace CylinderModelSpace (TangentSpace Sec10CylModel))) Set.univ :=
    ContMDiffOn.clm_bundle_apply (b := id) hhom (earlySeedFrame i).contMDiff.contMDiffOn
  let covSec : Cₛ^∞⟮Sec10CylModel; CylinderModelSpace, TangentSpace Sec10CylModel⟯ :=
    ⟨fun z => (leviCivitaConnection (I := Sec10CylModel) cylinderModelMetric).toFun
      (fun w => earlySeedFrame j w) z (earlySeedFrame i z),
     contMDiffOn_univ.mp hcov_sec⟩
  have heq : earlySeedFrameConnCoeff i j k = fun z : Sec10Cyl =>
      Tensor0SBundle.metricTensorField (I := Sec10CylModel) cylinderModelMetric z
        (fun r : Fin 2 => ![earlySeedFrame k, covSec] r z) := by
    funext z
    rw [Tensor0SBundle.metricTensorField_apply]
    rfl
  rw [heq, continuous_iff_continuousAt]
  intro y
  exact (tensor0SField_eval_smooth_slots_contMDiffAt
    (Tensor0SBundle.metricTensorField (I := Sec10CylModel) cylinderModelMetric)
    ![earlySeedFrame k, covSec] y).continuousAt

private lemma earlySeedFrame_reconstruct (y : Sec10Cyl) (v : TangentSpace Sec10CylModel y) :
    v = ∑ k : Fin 4, cylinderModelMetric.inner y (earlySeedFrame k y) v • earlySeedFrame k y := by
  set rhs : TangentSpace Sec10CylModel y :=
    ∑ k : Fin 4, cylinderModelMetric.inner y (earlySeedFrame k y) v • earlySeedFrame k y
  by_contra hne
  have hpos := cylinderModelMetric.pos y (v - rhs) (sub_ne_zero.mpr hne)
  have h0 : cylinderModelMetric.inner y (v - rhs) (v - rhs) = 0 := by
    have hsub : cylinderModelMetric.inner y (v - rhs) (v - rhs) =
        cylinderModelMetric.inner y v (v - rhs) - cylinderModelMetric.inner y rhs (v - rhs) := by
      rw [map_sub (cylinderModelMetric.inner y) v rhs, sub_apply]
    have hr : cylinderModelMetric.inner y rhs (v - rhs) =
        ∑ k : Fin 4, cylinderModelMetric.inner y (earlySeedFrame k y) v *
          cylinderModelMetric.inner y (earlySeedFrame k y) (v - rhs) := by
      simp only [rhs, map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [hsub, hr, earlySeedFrame_parseval y v (v - rhs), sub_self]
  linarith

/-- Expansion of `(∇A)(e_{J 0}, e_{J 1}, e_{J 2})` in the global Parseval frame `earlySeedFrame`. -/
lemma metricNabla0S_eval_frame_expand (A : EarlySeedCylField 2) (y : Sec10Cyl)
    (J : Fin 3 → Fin 4) :
    metricNabla0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric A y
        (fun r : Fin 3 => earlySeedFrame (J r) y) =
      mvfderiv (I := Sec10CylModel)
          (fun z : Sec10Cyl => A z (fun a : Fin 2 => earlySeedFrame (J a.succ) z))
          y (earlySeedFrame (J 0) y) -
        ∑ k : Fin 4, earlySeedFrameConnCoeff (J 0) (J 1) k y *
          A y ![earlySeedFrame k y, earlySeedFrame (J 2) y] -
        ∑ k : Fin 4, earlySeedFrameConnCoeff (J 0) (J 2) k y *
          A y ![earlySeedFrame (J 1) y, earlySeedFrame k y] := by
  let cov := leviCivitaConnection (I := Sec10CylModel) cylinderModelMetric
  let X := earlySeedFrame (J 0)
  let V : Fin 2 → Cₛ^∞⟮Sec10CylModel; CylinderModelSpace, TangentSpace Sec10CylModel⟯ :=
    fun a => earlySeedFrame (J a.succ)
  have hslots : Fin.cons (X y) (fun a : Fin 2 => V a y) =
      (fun r : Fin 3 => earlySeedFrame (J r) y) := by
    funext r
    cases r using Fin.cases with
    | zero => rfl
    | succ a => rfl
  have h1 : metricNabla0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric A y
        (Fin.cons (X y) (fun a : Fin 2 => V a y)) =
      mvfderiv (I := Sec10CylModel)
          (fun p : Sec10Cyl => A p (fun a : Fin 2 => V a p)) y (X y) -
        ∑ a : Fin 2, A y (Function.update (fun b : Fin 2 => V b y) a
          (cov.toFun (fun p => V a p) y (X y))) := by
    rw [metricNabla0S_apply,
      totalNabla0SFun_apply_section (𝕜 := ℝ) (I := Sec10CylModel) (M := Sec10Cyl)
        2 (metricCov (I := Sec10CylModel) cylinderModelMetric) X A y (fun a : Fin 2 => V a y)]
    exact nabla0SFun_eval_smooth_slots (𝕜 := ℝ) (I := Sec10CylModel) (M := Sec10Cyl)
      (metricCov (I := Sec10CylModel) cylinderModelMetric) X V A y
  rw [← hslots, h1, Fin.sum_univ_two]
  have hterm0 :
      A y (Function.update (fun b : Fin 2 => V b y) 0 (cov.toFun (fun z => V 0 z) y (X y))) =
        ∑ k : Fin 4, earlySeedFrameConnCoeff (J 0) (J 1) k y *
          A y ![earlySeedFrame k y, earlySeedFrame (J 2) y] := by
    have hupd : Function.update (fun b : Fin 2 => V b y) 0 (cov.toFun (fun z => V 0 z) y (X y)) =
        ![cov.toFun (fun z => V 0 z) y (X y), earlySeedFrame (J 2) y] := by
      funext b; fin_cases b <;> rfl
    rw [hupd, earlySeedFrame_reconstruct y (cov.toFun (fun z => V 0 z) y (X y))]
    let w : Fin 4 → TangentSpace Sec10CylModel y := fun k =>
      earlySeedFrameConnCoeff (J 0) (J 1) k y • earlySeedFrame k y
    have hadd : ∀ u₁ u₂ : TangentSpace Sec10CylModel y,
        A y ![u₁ + u₂, earlySeedFrame (J 2) y] =
          A y ![u₁, earlySeedFrame (J 2) y] + A y ![u₂, earlySeedFrame (J 2) y] := by
      intro u₁ u₂
      have h := (A y).map_update_add ![0, earlySeedFrame (J 2) y] 0 u₁ u₂
      have h0 : Function.update ![0, earlySeedFrame (J 2) y] 0 (u₁ + u₂) =
          ![u₁ + u₂, earlySeedFrame (J 2) y] := by funext b; fin_cases b <;> rfl
      have h1' : Function.update ![0, earlySeedFrame (J 2) y] 0 u₁ =
          ![u₁, earlySeedFrame (J 2) y] := by funext b; fin_cases b <;> rfl
      have h2' : Function.update ![0, earlySeedFrame (J 2) y] 0 u₂ =
          ![u₂, earlySeedFrame (J 2) y] := by funext b; fin_cases b <;> rfl
      rwa [h0, h1', h2'] at h
    have hsm : ∀ (c : ℝ) (u : TangentSpace Sec10CylModel y),
        A y ![c • u, earlySeedFrame (J 2) y] = c * A y ![u, earlySeedFrame (J 2) y] := by
      intro c u
      have h := (A y).map_update_smul ![u, earlySeedFrame (J 2) y] 0 c u
      have h0 : Function.update ![u, earlySeedFrame (J 2) y] 0 (c • u) =
          ![c • u, earlySeedFrame (J 2) y] := by funext b; fin_cases b <;> rfl
      have h1' : Function.update ![u, earlySeedFrame (J 2) y] 0 u =
          ![u, earlySeedFrame (J 2) y] := by funext b; fin_cases b <;> rfl
      rw [h0, h1', smul_eq_mul] at h
      exact h
    change A y ![∑ k : Fin 4, w k, earlySeedFrame (J 2) y] = _
    rw [Fin.sum_univ_four, hadd, hadd, hadd, Fin.sum_univ_four]
    simp only [w, hsm]
  have hterm1 :
      A y (Function.update (fun b : Fin 2 => V b y) 1 (cov.toFun (fun z => V 1 z) y (X y))) =
        ∑ k : Fin 4, earlySeedFrameConnCoeff (J 0) (J 2) k y *
          A y ![earlySeedFrame (J 1) y, earlySeedFrame k y] := by
    have hupd : Function.update (fun b : Fin 2 => V b y) 1 (cov.toFun (fun z => V 1 z) y (X y)) =
        ![earlySeedFrame (J 1) y, cov.toFun (fun z => V 1 z) y (X y)] := by
      funext b; fin_cases b <;> rfl
    rw [hupd, earlySeedFrame_reconstruct y (cov.toFun (fun z => V 1 z) y (X y))]
    let w : Fin 4 → TangentSpace Sec10CylModel y := fun k =>
      earlySeedFrameConnCoeff (J 0) (J 2) k y • earlySeedFrame k y
    have hadd : ∀ u₁ u₂ : TangentSpace Sec10CylModel y,
        A y ![earlySeedFrame (J 1) y, u₁ + u₂] =
          A y ![earlySeedFrame (J 1) y, u₁] + A y ![earlySeedFrame (J 1) y, u₂] := by
      intro u₁ u₂
      have h := (A y).map_update_add ![earlySeedFrame (J 1) y, 0] 1 u₁ u₂
      have h0 : Function.update ![earlySeedFrame (J 1) y, 0] 1 (u₁ + u₂) =
          ![earlySeedFrame (J 1) y, u₁ + u₂] := by funext b; fin_cases b <;> rfl
      have h1' : Function.update ![earlySeedFrame (J 1) y, 0] 1 u₁ =
          ![earlySeedFrame (J 1) y, u₁] := by funext b; fin_cases b <;> rfl
      have h2' : Function.update ![earlySeedFrame (J 1) y, 0] 1 u₂ =
          ![earlySeedFrame (J 1) y, u₂] := by funext b; fin_cases b <;> rfl
      rwa [h0, h1', h2'] at h
    have hsm : ∀ (c : ℝ) (u : TangentSpace Sec10CylModel y),
        A y ![earlySeedFrame (J 1) y, c • u] = c * A y ![earlySeedFrame (J 1) y, u] := by
      intro c u
      have h := (A y).map_update_smul ![earlySeedFrame (J 1) y, u] 1 c u
      have h0 : Function.update ![earlySeedFrame (J 1) y, u] 1 (c • u) =
          ![earlySeedFrame (J 1) y, c • u] := by funext b; fin_cases b <;> rfl
      have h1' : Function.update ![earlySeedFrame (J 1) y, u] 1 u =
          ![earlySeedFrame (J 1) y, u] := by funext b; fin_cases b <;> rfl
      rw [h0, h1', smul_eq_mul] at h
      exact h
    change A y ![earlySeedFrame (J 1) y, ∑ k : Fin 4, w k] = _
    rw [Fin.sum_univ_four, hadd, hadd, hadd, Fin.sum_univ_four]
    simp only [w, hsm]
  rw [hterm0, hterm1]
  ring

/-- Weak derivative identity on `EarlySeedSobolevV q`: for any product test function
`φ(p, x) = φS(p) * φR(x)` (`φS ∈ C^∞(S²)`, `φR ∈ C_c^∞(ℝ)`) and any `J : Fin 3 → Fin 4`,
there exists a continuous linear functional `L : EarlySeedHSpace →L[ℝ] ℝ` depending only on the
`(0,2)`-tensor component such that `∫ φ(y) * (u y).2 J dμ = L (earlySeedSobolevToH q u)` for
every `u : EarlySeedSobolevV q`. -/
private lemma earlySeedSobolev_weakDeriv_eq_functional (q : Sec10CylinderQuotient)
    (J : Fin 3 → Fin 4)
    (φS : SpatialNeckSphere → ℝ) (hφS : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ φS)
    (φR : ℝ → ℝ) (hφR : ContDiff ℝ ∞ φR) (hφR_supp : HasCompactSupport φR) :
    ∃ L : EarlySeedHSpace →L[ℝ] ℝ, ∀ u : EarlySeedSobolevV q,
      ∫ y : Sec10Cyl, (φS y.1 * φR y.2) *
          ((WithLp.ofLp ((u : EarlySeedVSpace) y)).2 J) ∂cylinderGaussianMeasure =
        L (earlySeedSobolevToH q u) := by
  obtain ⟨R, hR⟩ := hφR_supp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let R1 : ℝ := max R 0 + 1
  have hφR_zero : ∀ t : ℝ, R1 ≤ |t| → φR t = 0 ∧ deriv φR t = 0 := by
    intro t ht
    have hnot : t ∉ tsupport φR := by
      intro hmem
      have hle : |t| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hR hmem
      have : R < R1 := lt_of_le_of_lt (le_max_left R 0) (lt_add_one _)
      linarith
    have hnhds : φR =ᶠ[𝓝 t] 0 := by
      rw [Filter.eventuallyEq_iff_exists_mem]
      refine ⟨(tsupport φR)ᶜ, (isClosed_tsupport φR).isOpen_compl.mem_nhds hnot, ?_⟩
      intro x hx
      exact image_eq_zero_of_notMem_tsupport hx
    exact ⟨hnhds.eq_of_nhds, by rw [hnhds.deriv_eq]; simp⟩
  let adj : Sec10Cyl → ℝ :=
    if hk : (J 0).1 < 3 then
      fun y =>
        -((tangentSectionAction (earlySeedSphFrame ⟨(J 0).1, hk⟩) φS y.1 +
          φS y.1 * divergenceG (I := 𝓡 2) sphereMetric
            (earlySeedSphFrame ⟨(J 0).1, hk⟩) y.1) * φR y.2)
    else
      fun y => -(φS y.1 * (deriv φR y.2 - (y.2 / 2) * φR y.2))
  have hadj_cont : Continuous adj := by
    dsimp only [adj]
    split_ifs with hk
    · exact ((((tangentSectionAction_contMDiff
          (earlySeedSphFrame ⟨(J 0).1, hk⟩) hφS).continuous.add
          (hφS.continuous.mul
            (divergence_g_contMDiff sphereMetric
              (earlySeedSphFrame ⟨(J 0).1, hk⟩)).continuous)).comp continuous_fst).mul
        (hφR.continuous.comp continuous_snd)).neg
    · exact ((hφS.continuous.comp continuous_fst).mul
        (((hφR.continuous_deriv (by simp)).comp continuous_snd).sub
          ((continuous_snd.div_const 2).mul (hφR.continuous.comp continuous_snd)))).neg
  have hadj_supp : ∀ y : Sec10Cyl, R1 < |y.2| → adj y = 0 := by
    intro y hy
    obtain ⟨h0, hd0⟩ := hφR_zero y.2 hy.le
    dsimp only [adj]
    split_ifs <;> simp [h0, hd0]
  let wH : Sec10Cyl → EuclideanSpace ℝ (Fin 2 → Fin 4) := fun y =>
    WithLp.toLp 2 fun I : Fin 2 → Fin 4 =>
      (if I = ![J 1, J 2] then adj y else 0) -
      (if I 1 = J 2 then (φS y.1 * φR y.2) * earlySeedFrameConnCoeff (J 0) (J 1) (I 0) y else 0) -
      (if I 0 = J 1 then (φS y.1 * φR y.2) * earlySeedFrameConnCoeff (J 0) (J 2) (I 1) y else 0)
  have hwH_cont : Continuous wH := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun I => ?_)
    have hc1 : Continuous (fun y : Sec10Cyl => if I = ![J 1, J 2] then adj y else 0) := by
      split_ifs
      · exact hadj_cont
      · exact continuous_const
    have hc2 : Continuous (fun y : Sec10Cyl =>
        if I 1 = J 2 then (φS y.1 * φR y.2) * earlySeedFrameConnCoeff (J 0) (J 1) (I 0) y
        else 0) := by
      split_ifs
      · exact ((hφS.continuous.comp continuous_fst).mul (hφR.continuous.comp continuous_snd)).mul
          (earlySeedFrameConnCoeff_continuous _ _ _)
      · exact continuous_const
    have hc3 : Continuous (fun y : Sec10Cyl =>
        if I 0 = J 1 then (φS y.1 * φR y.2) * earlySeedFrameConnCoeff (J 0) (J 2) (I 1) y
        else 0) := by
      split_ifs
      · exact ((hφS.continuous.comp continuous_fst).mul (hφR.continuous.comp continuous_snd)).mul
          (earlySeedFrameConnCoeff_continuous _ _ _)
      · exact continuous_const
    exact (hc1.sub hc2).sub hc3
  have hwH_supp : ∀ y : Sec10Cyl, R1 < |y.2| → wH y = 0 := by
    intro y hy
    have h0 := (hφR_zero y.2 hy.le).1
    have ha0 := hadj_supp y hy
    apply WithLp.ofLp_injective 2
    funext I
    change (if I = ![J 1, J 2] then adj y else 0) -
      (if I 1 = J 2 then (φS y.1 * φR y.2) * earlySeedFrameConnCoeff (J 0) (J 1) (I 0) y else 0) -
      (if I 0 = J 1 then (φS y.1 * φR y.2) * earlySeedFrameConnCoeff (J 0) (J 2) (I 1) y else 0) = 0
    simp [h0, ha0]
  have hwH_mem : MemLp wH 2 cylinderGaussianMeasure := by
    obtain ⟨C, hC⟩ := (isCompact_tube R1).exists_bound_of_continuousOn hwH_cont.continuousOn
    refine MemLp.of_bound hwH_cont.aestronglyMeasurable (max 0 C) (ae_of_all _ fun y => ?_)
    by_cases hy : |y.2| ≤ R1
    · exact (hC y hy).trans (le_max_right 0 C)
    · rw [hwH_supp y (lt_of_not_ge hy), norm_zero]; exact le_max_left 0 C
  let L : EarlySeedHSpace →L[ℝ] ℝ := innerSL ℝ (hwH_mem.toLp wH)
  let wV : Sec10Cyl → EarlySeedVFiber := fun y =>
    WithLp.toLp 2 (0, EuclideanSpace.single J (φS y.1 * φR y.2))
  have hwV_cont : Continuous wV := by
    have hsingle : (fun y : Sec10Cyl => EuclideanSpace.single J (φS y.1 * φR y.2)) =
        fun y : Sec10Cyl => (φS y.1 * φR y.2) • EuclideanSpace.single J (1 : ℝ) := by
      funext y
      apply WithLp.ofLp_injective 2
      funext I
      by_cases hI : I = J <;> simp [hI]
    exact continuous_toLp_fiber.comp (continuous_const.prodMk
      (hsingle ▸ ((hφS.continuous.comp continuous_fst).mul
        (hφR.continuous.comp continuous_snd)).smul continuous_const))
  have hwV_supp : ∀ y : Sec10Cyl, R1 < |y.2| → wV y = 0 := by
    intro y hy
    have h0 := (hφR_zero y.2 hy.le).1
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · rfl
    · simp [wV, h0]
  have hwV_mem : MemLp wV 2 cylinderGaussianMeasure := by
    obtain ⟨C, hC⟩ := (isCompact_tube R1).exists_bound_of_continuousOn hwV_cont.continuousOn
    refine MemLp.of_bound hwV_cont.aestronglyMeasurable (max 0 C) (ae_of_all _ fun y => ?_)
    by_cases hy : |y.2| ≤ R1
    · exact (hC y hy).trans (le_max_right 0 C)
    · rw [hwV_supp y (lt_of_not_ge hy), norm_zero]; exact le_max_left 0 C
  let Φ : EarlySeedVSpace →L[ℝ] ℝ := innerSL ℝ (hwV_mem.toLp wV)
  let Ψ : EarlySeedVSpace →L[ℝ] ℝ := L.comp earlySeedAmbientToH
  have hΦ_eq : ∀ u : EarlySeedVSpace,
      Φ u = ∫ y : Sec10Cyl, (φS y.1 * φR y.2) * ((WithLp.ofLp (u y)).2 J)
        ∂cylinderGaussianMeasure := by
    intro u
    change inner ℝ (hwV_mem.toLp wV) u = _
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hwV_mem.coeFn_toLp] with y hy
    rw [hy]
    simp only [wV, WithLp.prod_inner_apply, inner_zero_left, zero_add,
      EuclideanSpace.inner_single_left, RCLike.conj_to_real]
  have hΨ_core : ∀ u ∈ earlySeedSobolevCore q, Φ u = Ψ u := by
    rintro u ⟨A, _, _, hM, rfl⟩
    rw [hΦ_eq]
    have hL_eval : Ψ (earlySeedToV A) =
        ∫ y : Sec10Cyl, inner ℝ (wH y) ((WithLp.ofLp (earlySeedVRep A y)).1)
          ∂cylinderGaussianMeasure := by
      change inner ℝ (hwH_mem.toLp wH) (earlySeedAmbientToH (earlySeedToV A)) = _
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      have hA_coe : earlySeedToV A =ᵐ[cylinderGaussianMeasure] earlySeedVRep A := by
        simp only [earlySeedToV, hM, ↓reduceDIte]
        exact hM.coeFn_toLp
      filter_upwards [hwH_mem.coeFn_toLp,
        earlySeedVFiberFst.coeFn_compLpL (earlySeedToV A), hA_coe]
        with y hy1 hy2 hy3
      dsimp only [earlySeedAmbientToH]
      rw [hy1, hy2, hy3]
      rfl
    rw [hL_eval]
    have hLHS_congr :
        ∫ y : Sec10Cyl, (φS y.1 * φR y.2) * ((WithLp.ofLp (earlySeedToV A y)).2 J)
            ∂cylinderGaussianMeasure =
          ∫ y : Sec10Cyl, (φS y.1 * φR y.2) *
            metricNabla0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric A y
              (fun r : Fin 3 => earlySeedFrame (J r) y) ∂cylinderGaussianMeasure := by
      refine integral_congr_ae ?_
      have hA_coe : earlySeedToV A =ᵐ[cylinderGaussianMeasure] earlySeedVRep A := by
        simp only [earlySeedToV, hM, ↓reduceDIte]
        exact hM.coeFn_toLp
      filter_upwards [hA_coe] with y hy
      rw [hy]
      rfl
    rw [hLHS_congr]
    let fA : Sec10Cyl → ℝ := fun z => A z (fun a : Fin 2 => earlySeedFrame (J a.succ) z)
    have hfA : ContMDiff Sec10CylModel 𝓘(ℝ, ℝ) ∞ fA := fun y =>
      tensor0SField_eval_smooth_slots_contMDiffAt A (fun a : Fin 2 => earlySeedFrame (J a.succ)) y
    have hibp_fA :
        ∫ y : Sec10Cyl, (φS y.1 * φR y.2) *
            mvfderiv (I := Sec10CylModel) fA y (earlySeedFrame (J 0) y)
            ∂cylinderGaussianMeasure =
          ∫ y : Sec10Cyl, adj y * fA y ∂cylinderGaussianMeasure := by
      dsimp only [adj]
      split_ifs with hk
      · have hibp := earlySeed_ibp_sphere ⟨(J 0).1, hk⟩ fA hfA φS hφS φR hφR.continuous hφR_supp
        have hJ0 : (⟨(J 0).1, by omega⟩ : Fin 4) = J 0 := Fin.ext rfl
        rw [hJ0] at hibp
        rw [hibp, ← integral_neg]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        ring
      · have hJ0 : J 0 = 3 := by
          have hlt := (J 0).2
          ext; omega
        rw [hJ0, earlySeed_ibp_axial fA hfA φS hφS.continuous φR hφR hφR_supp, ← integral_neg]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        ring
    have hRHS_pt : ∀ y : Sec10Cyl,
        inner ℝ (wH y) ((WithLp.ofLp (earlySeedVRep A y)).1) =
          adj y * fA y -
          (φS y.1 * φR y.2) *
            (∑ k : Fin 4, earlySeedFrameConnCoeff (J 0) (J 1) k y *
              A y ![earlySeedFrame k y, earlySeedFrame (J 2) y]) -
          (φS y.1 * φR y.2) *
            (∑ k : Fin 4, earlySeedFrameConnCoeff (J 0) (J 2) k y *
              A y ![earlySeedFrame (J 1) y, earlySeedFrame k y]) := by
      intro y
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, Finset.mul_sum]
      change ∑ I : Fin 2 → Fin 4,
        A y (fun r => earlySeedFrame (I r) y) *
          ((if I = ![J 1, J 2] then adj y else 0) -
           (if I 1 = J 2 then (φS y.1 * φR y.2) * earlySeedFrameConnCoeff (J 0) (J 1) (I 0) y
            else 0) -
           (if I 0 = J 1 then (φS y.1 * φR y.2) * earlySeedFrameConnCoeff (J 0) (J 2) (I 1) y
            else 0)) = _
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have hS1 : ∑ I : Fin 2 → Fin 4,
          A y (fun r => earlySeedFrame (I r) y) * (if I = ![J 1, J 2] then adj y else 0) =
          adj y * fA y := by
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have harg : (fun r : Fin 2 => earlySeedFrame (![J 1, J 2] r) y) =
            (fun a : Fin 2 => earlySeedFrame (J a.succ) y) := by
          funext r; fin_cases r <;> rfl
        rw [harg, mul_comm]
      let e2 : Fin 4 × Fin 4 ≃ (Fin 2 → Fin 4) :=
        { toFun := fun p => ![p.1, p.2]
          invFun := fun I => (I 0, I 1)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun I => by funext r; fin_cases r <;> rfl }
      have hS2 : ∑ I : Fin 2 → Fin 4,
          A y (fun r => earlySeedFrame (I r) y) *
            (if I 1 = J 2 then (φS y.1 * φR y.2) * earlySeedFrameConnCoeff (J 0) (J 1) (I 0) y
             else 0) =
          ∑ k : Fin 4, (φS y.1 * φR y.2) *
            (earlySeedFrameConnCoeff (J 0) (J 1) k y *
              A y ![earlySeedFrame k y, earlySeedFrame (J 2) y]) := by
        rw [← Equiv.sum_comp e2, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single (J 2)]
        · have harg : (fun r : Fin 2 => earlySeedFrame (e2 (k, J 2) r) y) =
              ![earlySeedFrame k y, earlySeedFrame (J 2) y] := by
            funext r; fin_cases r <;> rfl
          have he0 : e2 (k, J 2) 0 = k := rfl
          have he1 : e2 (k, J 2) 1 = J 2 := rfl
          rw [harg, he0, he1]
          simp only [↓reduceIte]
          ring
        · intro b _ hb
          have he1 : e2 (k, b) 1 = b := rfl
          rw [he1]
          simp [hb]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hS3 : ∑ I : Fin 2 → Fin 4,
          A y (fun r => earlySeedFrame (I r) y) *
            (if I 0 = J 1 then (φS y.1 * φR y.2) * earlySeedFrameConnCoeff (J 0) (J 2) (I 1) y
             else 0) =
          ∑ k : Fin 4, (φS y.1 * φR y.2) *
            (earlySeedFrameConnCoeff (J 0) (J 2) k y *
              A y ![earlySeedFrame (J 1) y, earlySeedFrame k y]) := by
        rw [← Equiv.sum_comp e2, Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single (J 1)]
        · have harg : (fun r : Fin 2 => earlySeedFrame (e2 (J 1, k) r) y) =
              ![earlySeedFrame (J 1) y, earlySeedFrame k y] := by
            funext r; fin_cases r <;> rfl
          have he0 : e2 (J 1, k) 0 = J 1 := rfl
          have he1 : e2 (J 1, k) 1 = k := rfl
          rw [harg, he0, he1]
          simp only [↓reduceIte]
          ring
        · intro b _ hb
          have he0 : e2 (b, k) 0 = b := rfl
          rw [he0]
          simp [hb]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hS1, hS2, hS3]
    have hInt_of_cont_supp : ∀ (g : Sec10Cyl → ℝ), Continuous g →
        (∀ y : Sec10Cyl, R1 < |y.2| → g y = 0) → Integrable g cylinderGaussianMeasure := by
      intro g hg hgs
      obtain ⟨C, hC⟩ := (isCompact_tube R1).exists_bound_of_continuousOn hg.continuousOn
      refine Integrable.mono' (integrable_const (max 0 C)) hg.aestronglyMeasurable
        (ae_of_all _ fun y => ?_)
      by_cases hy : |y.2| ≤ R1
      · exact (hC y hy).trans (le_max_right 0 C)
      · rw [hgs y (lt_of_not_ge hy), norm_zero]; exact le_max_left 0 C
    have hint_mv : Integrable (fun y : Sec10Cyl =>
        (φS y.1 * φR y.2) * mvfderiv (I := Sec10CylModel) fA y (earlySeedFrame (J 0) y))
        cylinderGaussianMeasure := by
      refine hInt_of_cont_supp _ ?_ (fun y hy => by simp [(hφR_zero y.2 hy.le).1])
      have h1 : Continuous (fun y : Sec10Cyl =>
          mvfderiv (I := Sec10CylModel) fA y (earlySeedFrame (J 0) y)) := by
        change Continuous (fun y : Sec10Cyl =>
          tangentSectionAction (earlySeedFrame (J 0)) fA y)
        exact (tangentSectionAction_contMDiff (earlySeedFrame (J 0)) hfA).continuous
      exact ((hφS.continuous.comp continuous_fst).mul (hφR.continuous.comp continuous_snd)).mul h1
    have hint_c1 : Integrable (fun y : Sec10Cyl =>
        (φS y.1 * φR y.2) * ∑ k : Fin 4, earlySeedFrameConnCoeff (J 0) (J 1) k y *
          A y ![earlySeedFrame k y, earlySeedFrame (J 2) y]) cylinderGaussianMeasure := by
      refine hInt_of_cont_supp _ ?_ (fun y hy => by simp [(hφR_zero y.2 hy.le).1])
      refine ((hφS.continuous.comp continuous_fst).mul (hφR.continuous.comp continuous_snd)).mul
        (continuous_finsetSum _ fun k _ => (earlySeedFrameConnCoeff_continuous _ _ _).mul ?_)
      rw [continuous_iff_continuousAt]
      intro y
      have hsm := tensor0SField_eval_smooth_slots_contMDiffAt A
        (![earlySeedFrame k, earlySeedFrame (J 2)]) y
      have heq : (fun z : Sec10Cyl => A z ![earlySeedFrame k z, earlySeedFrame (J 2) z]) =
          fun z : Sec10Cyl =>
            A z (fun r : Fin 2 => ![earlySeedFrame k, earlySeedFrame (J 2)] r z) := by
        funext z; congr 1; funext r; fin_cases r <;> rfl
      rw [heq]
      exact hsm.continuousAt
    have hint_c2 : Integrable (fun y : Sec10Cyl =>
        (φS y.1 * φR y.2) * ∑ k : Fin 4, earlySeedFrameConnCoeff (J 0) (J 2) k y *
          A y ![earlySeedFrame (J 1) y, earlySeedFrame k y]) cylinderGaussianMeasure := by
      refine hInt_of_cont_supp _ ?_ (fun y hy => by simp [(hφR_zero y.2 hy.le).1])
      refine ((hφS.continuous.comp continuous_fst).mul (hφR.continuous.comp continuous_snd)).mul
        (continuous_finsetSum _ fun k _ => (earlySeedFrameConnCoeff_continuous _ _ _).mul ?_)
      rw [continuous_iff_continuousAt]
      intro y
      have hsm := tensor0SField_eval_smooth_slots_contMDiffAt A
        (![earlySeedFrame (J 1), earlySeedFrame k]) y
      have heq : (fun z : Sec10Cyl => A z ![earlySeedFrame (J 1) z, earlySeedFrame k z]) =
          fun z : Sec10Cyl =>
            A z (fun r : Fin 2 => ![earlySeedFrame (J 1), earlySeedFrame k] r z) := by
        funext z; congr 1; funext r; fin_cases r <;> rfl
      rw [heq]
      exact hsm.continuousAt
    have hint_adj : Integrable (fun y : Sec10Cyl => adj y * fA y) cylinderGaussianMeasure :=
      hInt_of_cont_supp _ (hadj_cont.mul hfA.continuous) (fun y hy => by simp [hadj_supp y hy])
    calc
      ∫ y : Sec10Cyl, (φS y.1 * φR y.2) *
          metricNabla0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric A y
            (fun r : Fin 3 => earlySeedFrame (J r) y) ∂cylinderGaussianMeasure
          = ∫ y : Sec10Cyl,
              ((φS y.1 * φR y.2) * mvfderiv (I := Sec10CylModel) fA y (earlySeedFrame (J 0) y) -
                (φS y.1 * φR y.2) * ∑ k : Fin 4, earlySeedFrameConnCoeff (J 0) (J 1) k y *
                  A y ![earlySeedFrame k y, earlySeedFrame (J 2) y] -
                (φS y.1 * φR y.2) * ∑ k : Fin 4, earlySeedFrameConnCoeff (J 0) (J 2) k y *
                  A y ![earlySeedFrame (J 1) y, earlySeedFrame k y]) ∂cylinderGaussianMeasure := by
            refine integral_congr_ae (ae_of_all _ fun y => ?_)
            dsimp only
            rw [metricNabla0S_eval_frame_expand A y J]
            ring
      _ = (∫ y, (φS y.1 * φR y.2) * mvfderiv (I := Sec10CylModel) fA y (earlySeedFrame (J 0) y)
            ∂cylinderGaussianMeasure) -
          (∫ y, (φS y.1 * φR y.2) * ∑ k : Fin 4, earlySeedFrameConnCoeff (J 0) (J 1) k y *
            A y ![earlySeedFrame k y, earlySeedFrame (J 2) y] ∂cylinderGaussianMeasure) -
          (∫ y, (φS y.1 * φR y.2) * ∑ k : Fin 4, earlySeedFrameConnCoeff (J 0) (J 2) k y *
            A y ![earlySeedFrame (J 1) y, earlySeedFrame k y] ∂cylinderGaussianMeasure) := by
            have h1 := integral_sub (hint_mv.sub hint_c1) hint_c2
            have h2 := integral_sub hint_mv hint_c1
            dsimp only [Pi.sub_apply] at h1 h2
            rw [h1, h2]
      _ = (∫ y, adj y * fA y ∂cylinderGaussianMeasure) -
          (∫ y, (φS y.1 * φR y.2) * ∑ k : Fin 4, earlySeedFrameConnCoeff (J 0) (J 1) k y *
            A y ![earlySeedFrame k y, earlySeedFrame (J 2) y] ∂cylinderGaussianMeasure) -
          (∫ y, (φS y.1 * φR y.2) * ∑ k : Fin 4, earlySeedFrameConnCoeff (J 0) (J 2) k y *
            A y ![earlySeedFrame (J 1) y, earlySeedFrame k y] ∂cylinderGaussianMeasure) := by
            rw [hibp_fA]
      _ = ∫ y : Sec10Cyl, inner ℝ (wH y) ((WithLp.ofLp (earlySeedVRep A y)).1)
            ∂cylinderGaussianMeasure := by
            have h1 := integral_sub (hint_adj.sub hint_c1) hint_c2
            have h2 := integral_sub hint_adj hint_c1
            dsimp only [Pi.sub_apply] at h1 h2
            rw [← h2, ← h1]
            exact integral_congr_ae (ae_of_all _ fun y => (hRHS_pt y).symm)
  have hEq_sub : earlySeedSobolevSubspace q ≤ LinearMap.ker (Φ - Ψ).toLinearMap := by
    have hclosed : IsClosed (LinearMap.ker (Φ - Ψ).toLinearMap : Set EarlySeedVSpace) :=
      isClosed_singleton.preimage (Φ - Ψ).continuous
    have hspan : Submodule.span ℝ (earlySeedSobolevCore q) ≤
        LinearMap.ker (Φ - Ψ).toLinearMap := by
      refine Submodule.span_le.mpr fun u hu => ?_
      change (Φ - Ψ) u = 0
      simp [hΨ_core u hu]
    exact Submodule.topologicalClosure_minimal _ hspan hclosed
  refine ⟨L, fun u => ?_⟩
  have hker : (Φ - Ψ) (u : EarlySeedVSpace) = 0 := hEq_sub u.2
  have hfeq : Φ (u : EarlySeedVSpace) = Ψ (u : EarlySeedVSpace) := sub_eq_zero.mp hker
  rw [← hΦ_eq (u : EarlySeedVSpace), hfeq]
  rfl

/-- If `w ∈ L²(Sec10Cyl, dμ; ℝ)` is orthogonal to every smooth product test function
`φS(p) * φR(x)` (`φS ∈ C^∞(S²)`, `φR ∈ C_c^∞(ℝ)`), then `w = 0` a.e. -/
private lemma ae_eq_zero_of_forall_integral_smoothProd_mul_eq_zero
    {w : Sec10Cyl → ℝ} (hw : MemLp w 2 cylinderGaussianMeasure)
    (horth : ∀ (φS : SpatialNeckSphere → ℝ), ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ φS →
      ∀ (φR : ℝ → ℝ), ContDiff ℝ ∞ φR → HasCompactSupport φR →
        ∫ y : Sec10Cyl, (φS y.1 * φR y.2) * w y ∂cylinderGaussianMeasure = 0) :
    w =ᵐ[cylinderGaussianMeasure] 0 := by
  have hw1 : Integrable w cylinderGaussianMeasure := hw.integrable one_le_two
  have horth_Cc : ∀ h : Sec10Cyl → ℝ, Continuous h → HasCompactSupport h →
      ∫ y : Sec10Cyl, h y * w y ∂cylinderGaussianMeasure = 0 := by
    intro h hh hh_supp
    have hproj_cpt : IsCompact (Prod.snd '' tsupport h) :=
      hh_supp.isCompact.image continuous_snd
    obtain ⟨R0, hR0⟩ := hproj_cpt.isBounded.subset_closedBall (0 : ℝ)
    let R : ℝ := max R0 1
    have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_right R0 1)
    have hh_zero : ∀ y : Sec10Cyl, R < |y.2| → h y = 0 := by
      intro y hy
      refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
      have hle : |y.2| ≤ R0 := by
        simpa [Metric.mem_closedBall, Real.dist_eq] using hR0 ⟨y, hmem, rfl⟩
      linarith [le_max_left R0 1]
    let ηR : ℝ → ℝ := fun x => standardCutoffProfile.fn (x / (2 * R))
    have hηR_smooth : ContDiff ℝ ∞ ηR :=
      standardCutoffProfile.smooth.comp (contDiff_id.div_const (2 * R))
    have hηR_supp : HasCompactSupport ηR := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := -(2 * R)) (b := 2 * R)) ?_
      intro x hx
      have hlt := standardCutoffProfile.support_in (x / (2 * R)) hx
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * R),
        div_lt_one (by positivity : (0 : ℝ) < 2 * R)] at hlt
      exact abs_le.mp hlt.le
    have hηR_one : ∀ x : ℝ, |x| ≤ R → ηR x = 1 := by
      intro x hx
      refine standardCutoffProfile.eq_one_on _ ?_
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * R)]
      exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * R)).mpr (by linarith)
    have hηR_bound : ∀ x : ℝ, |ηR x| ≤ 1 := by
      intro x
      rw [abs_of_nonneg (standardCutoffProfile.nonneg _)]
      exact standardCutoffProfile.le_one _
    let K := SpatialNeckSphere × Set.Icc (-(2 * R)) (2 * R)
    let emb : K → Sec10Cyl := fun z => (z.1, z.2.1)
    have hemb_cont : Continuous emb :=
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    let SmoothProdAlg : Subalgebra ℝ C(K, ℝ) :=
      { carrier := {g : C(K, ℝ) | ∃ (n : ℕ) (fS : Fin n → SpatialNeckSphere → ℝ)
            (fR : Fin n → ℝ → ℝ),
            (∀ i, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fS i)) ∧
            (∀ i, ContDiff ℝ ∞ (fR i)) ∧
            ∀ z : K, g z = ∑ i : Fin n, fS i z.1 * fR i z.2.1}
        mul_mem' := by
          rintro g₁ g₂ ⟨n₁, fS₁, fR₁, hS₁, hR₁, hg₁⟩ ⟨n₂, fS₂, fR₂, hS₂, hR₂, hg₂⟩
          let e := (finProdFinEquiv (m := n₁) (n := n₂)).symm
          refine ⟨n₁ * n₂, fun k p => fS₁ (e k).1 p * fS₂ (e k).2 p,
            fun k x => fR₁ (e k).1 x * fR₂ (e k).2 x,
            fun k => (hS₁ _).mul (hS₂ _), fun k => (hR₁ _).mul (hR₂ _), fun z => ?_⟩
          change g₁ z * g₂ z = _
          rw [hg₁ z, hg₂ z, Finset.sum_mul_sum,
            ← Fintype.sum_prod_type (f := fun p : Fin n₁ × Fin n₂ =>
              fS₁ p.1 z.1 * fR₁ p.1 z.2.1 * (fS₂ p.2 z.1 * fR₂ p.2 z.2.1)),
            ← Equiv.sum_comp e]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
        one_mem' := ⟨1, fun _ _ => 1, fun _ _ => 1, fun _ => contMDiff_const,
          fun _ => contDiff_const, fun _ => by simp⟩
        add_mem' := by
          rintro g₁ g₂ ⟨n₁, fS₁, fR₁, hS₁, hR₁, hg₁⟩ ⟨n₂, fS₂, fR₂, hS₂, hR₂, hg₂⟩
          refine ⟨n₁ + n₂, Fin.append fS₁ fS₂, Fin.append fR₁ fR₂,
            fun i => by refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [hS₁, hS₂],
            fun i => by refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [hR₁, hR₂],
            fun z => ?_⟩
          change g₁ z + g₂ z = _
          rw [hg₁ z, hg₂ z, Fin.sum_univ_add]
          simp [Fin.append_left, Fin.append_right]
        zero_mem' := ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
          fun _ => by simp⟩
        algebraMap_mem' := fun r => ⟨1, fun _ _ => r, fun _ _ => 1, fun _ => contMDiff_const,
          fun _ => contDiff_const, fun _ => by simp⟩ }
    have hsep : SmoothProdAlg.SeparatesPoints := by
      intro z₁ z₂ hne
      by_cases h1 : z₁.1 = z₂.1
      · have h2 : z₁.2.1 ≠ z₂.2.1 := fun h => hne (Prod.ext h1 (Subtype.ext h))
        let g : C(K, ℝ) := ⟨fun z => z.2.1, continuous_subtype_val.comp continuous_snd⟩
        refine ⟨g, ⟨g, ?_, rfl⟩, h2⟩
        exact ⟨1, fun _ _ => 1, fun _ x => x, fun _ => contMDiff_const, fun _ => contDiff_id,
          fun _ => by simp [g]⟩
      · have hvec : (z₁.1 : EuclideanSpace ℝ (Fin 3)) ≠ (z₂.1 : EuclideanSpace ℝ (Fin 3)) :=
          fun h => h1 (Subtype.ext h)
        obtain ⟨k, hk⟩ : ∃ k : Fin 3, (z₁.1 : EuclideanSpace ℝ (Fin 3)) k ≠
            (z₂.1 : EuclideanSpace ℝ (Fin 3)) k := by
          by_contra hall
          push Not at hall
          exact hvec (WithLp.ofLp_injective 2 (funext hall))
        have hsm_k : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞
            (fun p : SpatialNeckSphere => (p : EuclideanSpace ℝ (Fin 3)) k) :=
          ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff (n := ∞)).contMDiff.comp
            (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2) (m := ∞))
        let g : C(K, ℝ) :=
          ⟨fun z => (z.1 : EuclideanSpace ℝ (Fin 3)) k, hsm_k.continuous.comp continuous_fst⟩
        refine ⟨g, ⟨g, ?_, rfl⟩, hk⟩
        exact ⟨1, fun _ p => (p : EuclideanSpace ℝ (Fin 3)) k, fun _ _ => 1, fun _ => hsm_k,
          fun _ => contDiff_const, fun _ => by simp [g]⟩
    have hdense := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
      SmoothProdAlg hsep
    let hK : C(K, ℝ) := ⟨fun z => h (emb z), hh.comp hemb_cont⟩
    have h_abs_le : ∀ ε : ℝ, 0 < ε →
        |∫ y : Sec10Cyl, h y * w y ∂cylinderGaussianMeasure| ≤
          ε * ∫ y : Sec10Cyl, |w y| ∂cylinderGaussianMeasure := by
      intro ε hε
      have hmem_clos : hK ∈ (SmoothProdAlg : Set C(K, ℝ)) → True := fun _ => trivial
      have hcl : hK ∈ closure (SmoothProdAlg : Set C(K, ℝ)) := by
        have htop : hK ∈ SmoothProdAlg.topologicalClosure := by rw [hdense]; trivial
        exact htop
      obtain ⟨g, hg_mem, hg_dist⟩ := Metric.mem_closure_iff.mp hcl ε hε
      obtain ⟨n, fS, fR, hS, hR, hg_eq⟩ := hg_mem
      let G : Sec10Cyl → ℝ := fun y => (∑ i : Fin n, fS i y.1 * fR i y.2) * ηR y.2
      have hG_orth : ∫ y : Sec10Cyl, G y * w y ∂cylinderGaussianMeasure = 0 := by
        have hterm_int : ∀ i : Fin n,
            Integrable (fun y : Sec10Cyl => (fS i y.1 * (fR i y.2 * ηR y.2)) * w y)
              cylinderGaussianMeasure := by
          intro i
          have hcont_i : Continuous (fun y : Sec10Cyl => fS i y.1 * (fR i y.2 * ηR y.2)) :=
            ((hS i).continuous.comp continuous_fst).mul
              (((hR i).continuous.comp continuous_snd).mul
                (hηR_smooth.continuous.comp continuous_snd))
          obtain ⟨C, hC⟩ :=
            (isCompact_tube (2 * R)).exists_bound_of_continuousOn hcont_i.continuousOn
          have hbdd : ∀ y : Sec10Cyl, ‖fS i y.1 * (fR i y.2 * ηR y.2)‖ ≤ max 0 C := by
            intro y
            by_cases hy : |y.2| ≤ 2 * R
            · exact (hC y hy).trans (le_max_right 0 C)
            · have h0 : ηR y.2 = 0 := by
                by_contra hne
                have hlt := standardCutoffProfile.support_in (y.2 / (2 * R)) hne
                rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * R),
                  div_lt_one (by positivity : (0 : ℝ) < 2 * R)] at hlt
                exact hy hlt.le
              simp [h0]
          refine Integrable.mono' (hw1.norm.const_mul (max 0 C))
            (hcont_i.aestronglyMeasurable.mul hw.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hbdd y) (norm_nonneg _)
        have hsum_eq : (fun y : Sec10Cyl => G y * w y) =
            fun y => ∑ i : Fin n, (fS i y.1 * (fR i y.2 * ηR y.2)) * w y := by
          funext y
          simp only [G, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        rw [hsum_eq, integral_finsetSum _ fun i _ => hterm_int i]
        refine Finset.sum_eq_zero fun i _ => ?_
        exact horth (fS i) (hS i) (fun x => fR i x * ηR x) ((hR i).mul hηR_smooth)
          (hηR_supp.mul_left)
      have hpt_le : ∀ y : Sec10Cyl, |h y - G y| ≤ ε := by
        intro y
        by_cases hy2 : |y.2| ≤ 2 * R
        · let z : K := (y.1, ⟨y.2, abs_le.mp hy2⟩)
          have hdist_z : |h y - ∑ i : Fin n, fS i y.1 * fR i y.2| ≤ ε := by
            have h1 : dist (hK z) (g z) ≤ dist hK g := ContinuousMap.dist_apply_le_dist z
            have h2 : dist hK g < ε := by simpa [dist_comm] using hg_dist
            have h3 : |hK z - g z| ≤ ε := by simpa [Real.dist_eq] using h1.trans h2.le
            simpa [hK, emb, z, hg_eq z] using h3
          by_cases hy1 : |y.2| ≤ R
          · simp only [G, hηR_one y.2 hy1, mul_one]
            exact hdist_z
          · have hh0 : h y = 0 := hh_zero y (lt_of_not_ge hy1)
            have hdist_z' : |∑ i : Fin n, fS i y.1 * fR i y.2| ≤ ε := by
              simpa [hh0, abs_neg] using hdist_z
            simp only [G, hh0, zero_sub, abs_neg, abs_mul]
            calc |∑ i : Fin n, fS i y.1 * fR i y.2| * |ηR y.2|
                ≤ ε * 1 := mul_le_mul hdist_z' (hηR_bound y.2) (abs_nonneg _) hε.le
              _ = ε := mul_one ε
        · have hh0 : h y = 0 := hh_zero y (by linarith [lt_of_not_ge hy2])
          have hη0 : ηR y.2 = 0 := by
            by_contra hne
            have hlt := standardCutoffProfile.support_in (y.2 / (2 * R)) hne
            rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * R),
              div_lt_one (by positivity : (0 : ℝ) < 2 * R)] at hlt
            exact hy2 hlt.le
          simp [G, hh0, hη0, hε.le]
      have hint_hw : Integrable (fun y : Sec10Cyl => h y * w y) cylinderGaussianMeasure := by
        obtain ⟨C, hC⟩ := hh_supp.isCompact.exists_bound_of_continuousOn hh.continuousOn
        refine Integrable.mono' (hw1.norm.const_mul (max 0 C))
          (hh.aestronglyMeasurable.mul hw.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        by_cases hy : y ∈ tsupport h
        · exact (hC y hy).trans (le_max_right 0 C)
        · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]; exact le_max_left 0 C
      have hint_Gw : Integrable (fun y : Sec10Cyl => G y * w y) cylinderGaussianMeasure := by
        have hcontG : Continuous G :=
          (continuous_finsetSum _ fun i _ =>
            ((hS i).continuous.comp continuous_fst).mul ((hR i).continuous.comp continuous_snd)).mul
            (hηR_smooth.continuous.comp continuous_snd)
        obtain ⟨C, hC⟩ := (isCompact_tube (2 * R)).exists_bound_of_continuousOn hcontG.continuousOn
        refine Integrable.mono' (hw1.norm.const_mul (max 0 C))
          (hcontG.aestronglyMeasurable.mul hw.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        by_cases hy : |y.2| ≤ 2 * R
        · exact (hC y hy).trans (le_max_right 0 C)
        · have hη0 : ηR y.2 = 0 := by
            by_contra hne
            have hlt := standardCutoffProfile.support_in (y.2 / (2 * R)) hne
            rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * R),
              div_lt_one (by positivity : (0 : ℝ) < 2 * R)] at hlt
            exact hy hlt.le
          simp [G, hη0]
      calc |∫ y : Sec10Cyl, h y * w y ∂cylinderGaussianMeasure|
          = |∫ y : Sec10Cyl, (h y - G y) * w y ∂cylinderGaussianMeasure| := by
              congr 1
              have hsub : (fun y : Sec10Cyl => (h y - G y) * w y) =
                  fun y => h y * w y - G y * w y := funext fun _ => by ring
              rw [hsub, integral_sub hint_hw hint_Gw, hG_orth, sub_zero]
        _ ≤ ∫ y : Sec10Cyl, |(h y - G y) * w y| ∂cylinderGaussianMeasure :=
              abs_integral_le_integral_abs
        _ ≤ ∫ y : Sec10Cyl, ε * |w y| ∂cylinderGaussianMeasure := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
                (hw1.abs.const_mul ε) (ae_of_all _ fun y => ?_)
              dsimp only
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (hpt_le y) (abs_nonneg _)
        _ = ε * ∫ y : Sec10Cyl, |w y| ∂cylinderGaussianMeasure := integral_const_mul _ _
    by_contra hne
    have hpos : 0 < |∫ y : Sec10Cyl, h y * w y ∂cylinderGaussianMeasure| := abs_pos.mpr hne
    have hI_nn : 0 ≤ ∫ y : Sec10Cyl, |w y| ∂cylinderGaussianMeasure :=
      integral_nonneg fun _ => abs_nonneg _
    let ε : ℝ := |∫ y : Sec10Cyl, h y * w y ∂cylinderGaussianMeasure| /
      (2 * ((∫ y : Sec10Cyl, |w y| ∂cylinderGaussianMeasure) + 1))
    have hε_pos : 0 < ε := div_pos hpos (by linarith)
    have hle := h_abs_le ε hε_pos
    have hlt : ε * ∫ y : Sec10Cyl, |w y| ∂cylinderGaussianMeasure <
        |∫ y : Sec10Cyl, h y * w y ∂cylinderGaussianMeasure| := by
      dsimp only [ε]
      rw [div_mul_eq_mul_div,
        div_lt_iff₀ (by linarith : 0 < 2 * ((∫ y, |w y| ∂cylinderGaussianMeasure) + 1))]
      nlinarith
    linarith
  have hnorm_zero : ‖hw.toLp w‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖hw.toLp w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    let ε : ℝ := ‖hw.toLp w‖ / 2
    have hε_pos : 0 < ε := by positivity
    obtain ⟨g, hg_supp, hg_dist, hg_cont, hg_mem⟩ :=
      hw.exists_hasCompactSupport_eLpNorm_sub_le (p := 2) (by norm_num)
        (ENNReal.ofReal_pos.mpr hε_pos).ne'
    have h0 : ∫ y : Sec10Cyl, g y * w y ∂cylinderGaussianMeasure = 0 :=
      horth_Cc g hg_cont hg_supp
    have hinner_zero : inner ℝ (hg_mem.toLp g) (hw.toLp w) = 0 := by
      rw [MeasureTheory.L2.inner_def]
      calc ∫ y, inner ℝ ((hg_mem.toLp g) y) ((hw.toLp w) y) ∂cylinderGaussianMeasure
          = ∫ y, g y * w y ∂cylinderGaussianMeasure := by
              refine integral_congr_ae ?_
              filter_upwards [hg_mem.coeFn_toLp, hw.coeFn_toLp] with y hy1 hy2
              rw [hy1, hy2, RCLike.inner_apply, conj_trivial, mul_comm]
        _ = 0 := h0
    have hsq : ‖hw.toLp w‖ ^ 2 = inner ℝ (hw.toLp w - hg_mem.toLp g) (hw.toLp w) := by
      rw [inner_sub_left, hinner_zero, sub_zero, real_inner_self_eq_norm_sq]
    have hle1 : ‖hw.toLp w‖ ^ 2 ≤ ‖hw.toLp w - hg_mem.toLp g‖ * ‖hw.toLp w‖ := by
      rw [hsq]
      exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    have hle2 : ‖hw.toLp w - hg_mem.toLp g‖ ≤ ε := by
      rw [← MemLp.toLp_sub hw hg_mem, Lp.norm_toLp]
      exact ENNReal.toReal_le_of_le_ofReal hε_pos.le hg_dist
    have hle3 : ‖hw.toLp w‖ ^ 2 ≤ (‖hw.toLp w‖ / 2) * ‖hw.toLp w‖ :=
      hle1.trans (mul_le_mul_of_nonneg_right hle2 (norm_nonneg _))
    nlinarith
  have htoLp0 : hw.toLp w = 0 := norm_eq_zero.mp hnorm_zero
  filter_upwards [hw.coeFn_toLp,
    Lp.coeFn_zero ℝ 2 cylinderGaussianMeasure] with y hy1 hy2
  rw [← hy1, htoLp0, hy2]

/-- **Main Sobolev injectivity theorem (`s35`)**: the canonical `H`-projection
`earlySeedSobolevToH q : EarlySeedSobolevV q →L[ℝ] EarlySeedHSpace` is injective.
Equivalently, an element of `EarlySeedSobolevV q` is uniquely determined by its `(0,2)`-tensor
component, so no nonzero `(0, W)` pair can belong to `EarlySeedSobolevV q`. -/
theorem earlySeedSobolevToH_injective (q : Sec10CylinderQuotient) :
    Function.Injective (earlySeedSobolevToH q) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  apply Subtype.ext
  have hu1_zero : ∀ᵐ y ∂cylinderGaussianMeasure, (WithLp.ofLp ((u : EarlySeedVSpace) y)).1 = 0 := by
    have hcoe := earlySeedVFiberFst.coeFn_compLpL (u : EarlySeedVSpace)
    have h0 := Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2 → Fin 4)) 2 cylinderGaussianMeasure
    filter_upwards [hcoe, h0] with y hy1 hy2
    have hEq : earlySeedVFiberFst.compLpL 2 cylinderGaussianMeasure (u : EarlySeedVSpace) = 0 := hu
    rw [hEq] at hy1
    exact hy1.symm.trans hy2
  have hu2_zero : ∀ J : Fin 3 → Fin 4,
      ∀ᵐ y ∂cylinderGaussianMeasure, ((WithLp.ofLp ((u : EarlySeedVSpace) y)).2 J) = 0 := by
    intro J
    let projJ : EarlySeedVFiber →L[ℝ] ℝ := (EuclideanSpace.proj J).comp earlySeedVFiberSnd
    have hw_mem : MemLp (fun y => ((WithLp.ofLp ((u : EarlySeedVSpace) y)).2 J))
        2 cylinderGaussianMeasure := by
      have hLp := Lp.memLp (projJ.compLpL 2 cylinderGaussianMeasure (u : EarlySeedVSpace))
      exact hLp.ae_eq (projJ.coeFn_compLpL (u : EarlySeedVSpace))
    refine ae_eq_zero_of_forall_integral_smoothProd_mul_eq_zero hw_mem
      fun φS hφS φR hφR hφR_supp => ?_
    obtain ⟨L, hL⟩ := earlySeedSobolev_weakDeriv_eq_functional q J φS hφS φR hφR hφR_supp
    rw [hL u, hu, map_zero]
  have hu2_all : ∀ᵐ y ∂cylinderGaussianMeasure, (WithLp.ofLp ((u : EarlySeedVSpace) y)).2 = 0 := by
    have hfin : ∀ᵐ y ∂cylinderGaussianMeasure, ∀ J : Fin 3 → Fin 4,
        ((WithLp.ofLp ((u : EarlySeedVSpace) y)).2 J) = 0 :=
      ae_all_iff.mpr hu2_zero
    filter_upwards [hfin] with y hy
    apply WithLp.ofLp_injective 2
    funext J
    exact hy J
  have hu_ae : (u : EarlySeedVSpace) =ᵐ[cylinderGaussianMeasure] (0 : EarlySeedVSpace) := by
    filter_upwards [hu1_zero, hu2_all,
      Lp.coeFn_zero EarlySeedVFiber 2 cylinderGaussianMeasure] with y hy1 hy2 hy0
    rw [hy0]
    apply WithLp.ofLp_injective 2
    exact Prod.ext hy1 hy2
  exact Lp.ext hu_ae

/-- Explicit exclusion of `(0, W)` pairs (`W ≠ 0`) from `earlySeedSobolevSubspace q` for every
quotient `q : Sec10CylinderQuotient`. -/
theorem earlySeedSobolev_excludes_zero_tensor_nonzero_deriv (q : Sec10CylinderQuotient)
    (W : EarlySeedVFiber) (h1 : (WithLp.ofLp W).1 = 0) (hW : W ≠ 0) :
    (MemLp.toLp (fun _ : Sec10Cyl => W) (memLp_const W) : EarlySeedVSpace) ∉
      earlySeedSobolevSubspace q := by
  intro hmem
  let u : EarlySeedSobolevV q := ⟨MemLp.toLp (fun _ : Sec10Cyl => W) (memLp_const W), hmem⟩
  have hH0 : earlySeedSobolevToH q u = 0 := by
    apply Lp.ext
    filter_upwards [earlySeedVFiberFst.coeFn_compLpL u.1,
      (memLp_const W).coeFn_toLp,
      Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2 → Fin 4)) 2 cylinderGaussianMeasure]
      with y hy1 hy2 hy0
    dsimp only [earlySeedSobolevToH, earlySeedAmbientToH, earlySeedSobolevIncl,
      ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.subtype_apply]
    rw [hy1, hy2, hy0]
    exact h1
  have hu0 : u = 0 := earlySeedSobolevToH_injective q (hH0.trans (map_zero _).symm)
  have hval0 : (MemLp.toLp (fun _ : Sec10Cyl => W) (memLp_const W) : EarlySeedVSpace) = 0 :=
    congrArg Subtype.val hu0
  have hae : (fun _ : Sec10Cyl => W) =ᵐ[cylinderGaussianMeasure] 0 := by
    filter_upwards [(memLp_const W).coeFn_toLp,
      Lp.coeFn_zero EarlySeedVFiber 2 cylinderGaussianMeasure] with y hy1 hy2
    rw [← hy1, hval0, hy2]
  have hne_ae : ¬ (fun _ : Sec10Cyl => W) =ᵐ[cylinderGaussianMeasure] 0 := by
    intro h
    have h0 : cylinderGaussianMeasure (Set.univ : Set Sec10Cyl) = 0 := by
      have hsub : (Set.univ : Set Sec10Cyl) ⊆ {y : Sec10Cyl | W ≠ 0} := fun _ _ => hW
      exact measure_mono_null hsub h
    rw [cylinderGaussianMeasure_univ] at h0
    exact one_ne_zero h0
  exact hne_ae hae

/-- `cylinderGaussianMeasure` is preserved by the deck involution `q.act` for every quotient
`q : Sec10CylinderQuotient`. -/
theorem measurePreserving_sec10Quotient_act (q : Sec10CylinderQuotient) :
    MeasurePreserving q.act cylinderGaussianMeasure cylinderGaussianMeasure := by
  have hant_mp : MeasurePreserving (fun p : SpatialNeckSphere => -p)
      sphereAreaMeasure sphereAreaMeasure := by
    have hant_sm : ContMDiff (𝓡 2) (𝓡 2) ∞ (fun p : SpatialNeckSphere => -p) :=
      contMDiff_neg_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
    have hant_inv : Function.Involutive (fun p : SpatialNeckSphere => -p) := neg_neg
    have hant_diffeo : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (fun p : SpatialNeckSphere => -p) := by
      let Φ : SpatialNeckSphere ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ SpatialNeckSphere :=
        { toFun := fun p => -p
          invFun := fun p => -p
          left_inv := neg_neg
          right_inv := neg_neg
          contMDiff_toFun := hant_sm
          contMDiff_invFun := hant_sm }
      exact Φ.isLocalDiffeomorph
    have hant_dIncl : ∀ (p : SpatialNeckSphere) (v : TangentSpace (𝓡 2) p),
        dIncl (n := 2) (-p) (mfderiv (𝓡 2) (𝓡 2) (fun q : SpatialNeckSphere => -q) p v) =
          -(dIncl (n := 2) p v) := by
      intro p v
      have hneg_eq : (Subtype.val : SpatialNeckSphere → EuclideanSpace ℝ (Fin 3)) ∘
          (fun q : SpatialNeckSphere => -q) =
          (⇑(-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))) ∘ Subtype.val := by
        funext q; simp
      have h1 := mfderiv_comp (I := 𝓡 2) (I' := 𝓡 2) (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) p
        ((contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2) (m := ∞)).mdifferentiableAt
          (by simp))
        (hant_sm.mdifferentiableAt (by simp))
      have h2 := mfderiv_comp (I := 𝓡 2) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) p
        (((-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).contDiff
          (n := ∞)).contMDiff.mdifferentiableAt (by simp))
        ((contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2) (m := ∞)).mdifferentiableAt
          (by simp))
      have heq : mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Subtype.val (-p) ∘L
          mfderiv (𝓡 2) (𝓡 2) (fun q : SpatialNeckSphere => -q) p =
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) (p : EuclideanSpace ℝ (Fin 3)) ∘L
            mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Subtype.val p := by
        rw [← h1, hneg_eq]
        exact h2
      have happ := congrArg (fun L => L v) heq
      simp only [ContinuousLinearMap.comp_apply] at happ
      change dIncl (n := 2) (-p) (mfderiv (𝓡 2) (𝓡 2) (fun q : SpatialNeckSphere => -q) p v) =
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) _
          (dIncl (n := 2) p v) at happ
      rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at happ
      exact happ
    have hant_iso : ∀ (p : SpatialNeckSphere) (v w : TangentSpace (𝓡 2) p),
        sphereMetric.inner p v w =
          sphereMetric.inner (-p)
            (mfderiv (𝓡 2) (𝓡 2) (fun q : SpatialNeckSphere => -q) p v)
            (mfderiv (𝓡 2) (𝓡 2) (fun q : SpatialNeckSphere => -q) p w) := by
      intro p v w
      erw [scaleMetric_inner, roundMetric_inner, scaleMetric_inner, roundMetric_inner,
        hant_dIncl p v, hant_dIncl p w, inner_neg_neg]
    have hmap_vol :=
      DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_map_of_injective_local_isometry
        (I := 𝓡 2) (J := 𝓡 2) sphereMetric sphereMetric (fun p : SpatialNeckSphere => -p)
        hant_diffeo hant_inv.injective hant_iso
    rw [hant_inv.surjective.range_eq, Measure.restrict_univ] at hmap_vol
    refine ⟨hant_sm.continuous.measurable, ?_⟩
    unfold sphereAreaMeasure
    rw [Measure.map_smul (hf := hant_sm.continuous.measurable.aemeasurable), hmap_vol]
  have hneg_gauss : MeasurePreserving (fun x : ℝ => -x)
      (ProbabilityTheory.gaussianReal 0 2) (ProbabilityTheory.gaussianReal 0 2) := by
    refine ⟨measurable_neg, ?_⟩
    have h1 := ProbabilityTheory.gaussianReal_map_const_mul
      (μ := (0 : ℝ)) (v := (2 : NNReal)) (-1 : ℝ)
    simpa [neg_one_mul] using h1
  have : IsProbabilityMeasure sphereAreaMeasure := ⟨sphereAreaMeasure_univ⟩
  cases q with
  | product => exact MeasurePreserving.id cylinderGaussianMeasure
  | untwisted => exact hant_mp.prod (MeasurePreserving.id _)
  | reflected => exact hant_mp.prod hneg_gauss

/-- Every element of the reflected Sobolev space `EarlySeedSobolevV .reflected` pairs to `0`
against any odd bounded continuous function multiplied by the `(0, 0)`-frame component
(since `d(.reflected.act) (e_0) = -e_0`, making `A(e_0, e_0)` even under `.reflected.act`).
This directly distinguishes `EarlySeedSobolevV .reflected` from `EarlySeedSobolevV .product`
and `EarlySeedSobolevV .untwisted` on `χ_1 • e_1`. -/
theorem earlySeedSobolev_reflected_odd_frame00_pairing_eq_zero
    (ψ : Sec10Cyl → ℝ) (hψ_cont : Continuous ψ)
    (hψ_bdd : ∃ C : ℝ, ∀ y : Sec10Cyl, |ψ y| ≤ C)
    (hψ_odd : ∀ y : Sec10Cyl, ψ (Sec10CylinderQuotient.reflected.act y) = -ψ y)
    (u : EarlySeedSobolevV .reflected) :
    ∫ y : Sec10Cyl, ψ y * ((WithLp.ofLp ((u : EarlySeedVSpace) y)).1 (fun _ => 0))
      ∂cylinderGaussianMeasure = 0 := by
  obtain ⟨C, hC⟩ := hψ_bdd
  let wV : Sec10Cyl → EarlySeedVFiber := fun y =>
    WithLp.toLp 2 (EuclideanSpace.single (fun _ : Fin 2 => (0 : Fin 4)) (ψ y), 0)
  have hwV_cont : Continuous wV := by
    have hsingle : (fun y : Sec10Cyl =>
        EuclideanSpace.single (fun _ : Fin 2 => (0 : Fin 4)) (ψ y)) =
        fun y : Sec10Cyl => ψ y • EuclideanSpace.single (fun _ : Fin 2 => (0 : Fin 4)) (1 : ℝ) := by
      funext y
      apply WithLp.ofLp_injective 2
      funext I
      by_cases hI : I = (fun _ : Fin 2 => (0 : Fin 4)) <;> simp [hI]
    have hcont_s : Continuous (fun y : Sec10Cyl =>
        ψ y • EuclideanSpace.single (fun _ : Fin 2 => (0 : Fin 4)) (1 : ℝ)) :=
      hψ_cont.smul continuous_const
    rw [← hsingle] at hcont_s
    exact continuous_toLp_fiber.comp (hcont_s.prodMk continuous_const)
  have hwV_mem : MemLp wV 2 cylinderGaussianMeasure := by
    refine MemLp.of_bound hwV_cont.aestronglyMeasurable (max 0 C) (ae_of_all _ fun y => ?_)
    have hnorm : ‖wV y‖ = |ψ y| := by
      have hsq : ‖wV y‖ ^ 2 = |ψ y| ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        simp [wV, PiLp.norm_single]
      nlinarith [norm_nonneg (wV y), abs_nonneg (ψ y)]
    rw [hnorm]
    exact (hC y).trans (le_max_right 0 C)
  let Φ : EarlySeedVSpace →L[ℝ] ℝ := innerSL ℝ (hwV_mem.toLp wV)
  have hΦ_eq : ∀ v : EarlySeedVSpace,
      Φ v = ∫ y : Sec10Cyl, ψ y * ((WithLp.ofLp (v y)).1 (fun _ => 0))
        ∂cylinderGaussianMeasure := by
    intro v
    change inner ℝ (hwV_mem.toLp wV) v = _
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hwV_mem.coeFn_toLp] with y hy
    rw [hy]
    simp only [wV, WithLp.prod_inner_apply, inner_zero_left, add_zero,
      EuclideanSpace.inner_single_left, RCLike.conj_to_real]
  have hde0 : ∀ y : Sec10Cyl,
      mfderiv Sec10CylModel Sec10CylModel Sec10CylinderQuotient.reflected.act y
          (earlySeedFrame 0 y) =
        -(earlySeedFrame 0 (Sec10CylinderQuotient.reflected.act y)) := by
    intro y
    set lhs := mfderiv Sec10CylModel Sec10CylModel Sec10CylinderQuotient.reflected.act y
      (earlySeedFrame 0 y)
    set rhs := -(earlySeedFrame 0 (Sec10CylinderQuotient.reflected.act y))
    by_contra hne
    have hpos := cylinderModelMetric.pos (Sec10CylinderQuotient.reflected.act y)
      (lhs - rhs) (sub_ne_zero.mpr hne)
    have hact_d : ∀ (z : Sec10Cyl) (v : TangentSpace Sec10CylModel z),
        dIncl (n := 2) (Sec10CylinderQuotient.reflected.act z).1
            (mfderiv Sec10CylModel Sec10CylModel Sec10CylinderQuotient.reflected.act z v).1 =
          -(dIncl (n := 2) z.1 v.1) ∧
        (mfderiv Sec10CylModel Sec10CylModel Sec10CylinderQuotient.reflected.act z v).2 = -v.2 := by
      intro z v
      have hact_sm : ContMDiff Sec10CylModel Sec10CylModel ∞ Sec10CylinderQuotient.reflected.act :=
        sec10Quotient_act_contMDiff .reflected
      have hant_sm : ContMDiff (𝓡 2) (𝓡 2) ∞ (fun p : SpatialNeckSphere => -p) :=
        contMDiff_neg_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
      have hprod := mfderiv_prodMk (x := z)
        ((hant_sm.comp (contMDiff_fst (I := 𝓡 2) (J := 𝓘(ℝ, ℝ)) (M := SpatialNeckSphere)
          (N := ℝ) (n := ∞))).mdifferentiableAt (by simp))
        (((contMDiff_snd (I := 𝓡 2) (J := 𝓘(ℝ, ℝ)) (M := SpatialNeckSphere)
          (N := ℝ) (n := ∞)).neg).mdifferentiableAt (by simp))
      have hv_eq : mfderiv Sec10CylModel Sec10CylModel Sec10CylinderQuotient.reflected.act z v =
          ((mfderiv Sec10CylModel (𝓡 2) ((fun p : SpatialNeckSphere => -p) ∘ Prod.fst) z).prod
            (mfderiv Sec10CylModel 𝓘(ℝ, ℝ) (fun w : Sec10Cyl => -w.2) z)) v :=
        congrArg (fun L => L v) hprod
      let v1 : TangentSpace (𝓡 2) z.1 := v.1
      have hf1 : (mfderiv Sec10CylModel Sec10CylModel Sec10CylinderQuotient.reflected.act z v).1 =
          mfderiv (𝓡 2) (𝓡 2) (fun p : SpatialNeckSphere => -p) z.1 v1 := by
        have h1 := congrArg Prod.fst hv_eq
        refine h1.trans ?_
        change mfderiv Sec10CylModel (𝓡 2) ((fun p : SpatialNeckSphere => -p) ∘ Prod.fst) z v = _
        rw [mfderiv_comp z (hant_sm.mdifferentiableAt (by simp))
          ((contMDiff_fst (I := 𝓡 2) (J := 𝓘(ℝ, ℝ)) (M := SpatialNeckSphere)
            (N := ℝ) (n := ∞)).mdifferentiableAt (by simp)),
          ContinuousLinearMap.comp_apply, mfderiv_fst]
        rfl
      have hf2 : (mfderiv Sec10CylModel Sec10CylModel Sec10CylinderQuotient.reflected.act z v).2 =
          -v.2 := by
        have h2 := congrArg Prod.snd hv_eq
        refine h2.trans ?_
        have hmd_snd : HasMFDerivAt Sec10CylModel 𝓘(ℝ, ℝ) Prod.snd z
            (ContinuousLinearMap.snd ℝ (TangentSpace (𝓡 2) z.1) (TangentSpace 𝓘(ℝ, ℝ) z.2)) :=
          hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) (x := z)
        have hmd_neg := hmd_snd.neg
        exact (congrArg (fun L => L v) hmd_neg.mfderiv).trans rfl
      refine ⟨?_, hf2⟩
      change dIncl (n := 2) (-z.1) _ = -(dIncl (n := 2) z.1 v1)
      rw [hf1]
      have hneg_eq : (Subtype.val : SpatialNeckSphere → EuclideanSpace ℝ (Fin 3)) ∘
          (fun q : SpatialNeckSphere => -q) =
          (⇑(-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))) ∘ Subtype.val := by
        funext q; simp
      have h1 := mfderiv_comp (I := 𝓡 2) (I' := 𝓡 2) (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) z.1
        ((contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2) (m := ∞)).mdifferentiableAt
          (by simp))
        (hant_sm.mdifferentiableAt (by simp))
      have h2 := mfderiv_comp (I := 𝓡 2) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) z.1
        (((-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).contDiff
          (n := ∞)).contMDiff.mdifferentiableAt (by simp))
        ((contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2) (m := ∞)).mdifferentiableAt
          (by simp))
      have heq : mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Subtype.val (-z.1) ∘L
          mfderiv (𝓡 2) (𝓡 2) (fun q : SpatialNeckSphere => -q) z.1 =
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))
            (z.1 : EuclideanSpace ℝ (Fin 3)) ∘L
            mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Subtype.val z.1 := by
        rw [← h1, hneg_eq]
        exact h2
      have happ := congrArg (fun L => L v1) heq
      change dIncl (n := 2) (-z.1) (mfderiv (𝓡 2) (𝓡 2) (fun q : SpatialNeckSphere => -q) z.1 v1) =
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) _
          (dIncl (n := 2) z.1 v1) at happ
      rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at happ
      exact happ
    have hdIncl_cast : ∀ {p q : SpatialNeckSphere} (hpq : p = q) (v : TangentSpace (𝓡 2) p),
        dIncl (n := 2) q (cast (congrArg (TangentSpace (𝓡 2)) hpq) v) = dIncl (n := 2) p v := by
      intro p q hpq v
      subst hpq
      rfl
    have hinner_eq : ∀ w : TangentSpace Sec10CylModel (Sec10CylinderQuotient.reflected.act y),
        cylinderModelMetric.inner (Sec10CylinderQuotient.reflected.act y) (lhs - rhs) w = 0 := by
      intro w
      rw [map_sub, sub_apply]
      have h1 : cylinderModelMetric.inner (Sec10CylinderQuotient.reflected.act y) lhs w =
          -(Real.sqrt 2 * (dIncl (n := 2) (Sec10CylinderQuotient.reflected.act y).1 w.1) 0) := by
        rw [cylinderModelMetric_inner_eq]
        obtain ⟨hd1, hd2⟩ := hact_d y (earlySeedFrame 0 y)
        have hfsnd : (earlySeedFrame 0 y).2 = 0 := by
          simpa using earlySeedFrame_snd 0 y
        change 2 * ⟪dIncl (n := 2) (Sec10CylinderQuotient.reflected.act y).1
            (mfderiv Sec10CylModel Sec10CylModel Sec10CylinderQuotient.reflected.act y
              (earlySeedFrame 0 y)).1,
          dIncl (n := 2) (Sec10CylinderQuotient.reflected.act y).1 w.1⟫ +
          (mfderiv Sec10CylModel Sec10CylModel Sec10CylinderQuotient.reflected.act y
            (earlySeedFrame 0 y)).2 * w.2 = _
        rw [hd1, hd2, hfsnd, neg_zero, zero_mul, add_zero, inner_neg_left]
        have hp_inv : (Sec10CylinderQuotient.reflected.act
            (Sec10CylinderQuotient.reflected.act y)).1 = y.1 := by
          cases y; simp [Sec10CylinderQuotient.act]
        let u1 : TangentSpace (𝓡 2) y.1 :=
          cast (congrArg (TangentSpace (𝓡 2)) hp_inv)
            (mfderiv Sec10CylModel Sec10CylModel Sec10CylinderQuotient.reflected.act
              (Sec10CylinderQuotient.reflected.act y) w).1
        let u_y : TangentSpace Sec10CylModel y := (u1, (0 : ℝ))
        have hback := earlySeedFrame_inner_lt_three 0 (by decide) y u_y
        rw [cylinderModelMetric_inner_eq] at hback
        obtain ⟨hw1, _⟩ := hact_d (Sec10CylinderQuotient.reflected.act y) w
        have hd_neg : dIncl (n := 2) y.1 u_y.1 =
            -(dIncl (n := 2) (Sec10CylinderQuotient.reflected.act y).1 w.1) :=
          (hdIncl_cast hp_inv _).trans hw1
        have hu2 : u_y.2 = 0 := rfl
        rw [hu2, mul_zero, add_zero, hd_neg] at hback
        have hcoord : (-(dIncl (n := 2) (Sec10CylinderQuotient.reflected.act y).1 w.1) :
            EuclideanSpace ℝ (Fin 3)) 0 =
            -((dIncl (n := 2) (Sec10CylinderQuotient.reflected.act y).1 w.1) 0) := rfl
        change 2 * ⟪dIncl (n := 2) y.1 (earlySeedFrame 0 y).1,
            -(dIncl (n := 2) (Sec10CylinderQuotient.reflected.act y).1 w.1)⟫ =
          Real.sqrt 2 * (-(dIncl (n := 2) (Sec10CylinderQuotient.reflected.act y).1 w.1) :
            EuclideanSpace ℝ (Fin 3)) 0 at hback
        rw [hcoord, inner_neg_right] at hback
        linarith
      have h2 : cylinderModelMetric.inner (Sec10CylinderQuotient.reflected.act y) rhs w =
          -(Real.sqrt 2 * (dIncl (n := 2) (Sec10CylinderQuotient.reflected.act y).1 w.1) 0) := by
        change cylinderModelMetric.inner (Sec10CylinderQuotient.reflected.act y)
          (-(earlySeedFrame 0 (Sec10CylinderQuotient.reflected.act y))) w = _
        rw [map_neg, neg_apply,
          earlySeedFrame_inner_lt_three 0 (by decide) (Sec10CylinderQuotient.reflected.act y) w]
        rfl
      linarith
    linarith [hinner_eq (lhs - rhs)]
  have hΦ_core : ∀ v ∈ earlySeedSobolevCore .reflected, Φ v = 0 := by
    rintro v ⟨A, _, hInv, hM, rfl⟩
    rw [hΦ_eq]
    have hA_coe : earlySeedToV A =ᵐ[cylinderGaussianMeasure] earlySeedVRep A := by
      simp only [earlySeedToV, hM, ↓reduceDIte]
      exact hM.coeFn_toLp
    have hI_eq :
        ∫ y : Sec10Cyl, ψ y * ((WithLp.ofLp (earlySeedToV A y)).1 (fun _ => 0))
            ∂cylinderGaussianMeasure =
          ∫ y : Sec10Cyl, ψ y * A y (fun _ => earlySeedFrame 0 y) ∂cylinderGaussianMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [hA_coe] with y hy
      rw [hy]
      rfl
    rw [hI_eq]
    have heven : ∀ y : Sec10Cyl,
        A (Sec10CylinderQuotient.reflected.act y)
            (fun _ => earlySeedFrame 0 (Sec10CylinderQuotient.reflected.act y)) =
          A y (fun _ => earlySeedFrame 0 y) := by
      intro y
      have h : A (Sec10CylinderQuotient.reflected.act y)
          (fun _ : Fin 2 =>
            mfderiv Sec10CylModel Sec10CylModel Sec10CylinderQuotient.reflected.act y
              (earlySeedFrame 0 y)) = A y (fun _ => earlySeedFrame 0 y) :=
        hInv y (fun _ => earlySeedFrame 0 y)
      have hfun : (fun _ : Fin 2 =>
          mfderiv Sec10CylModel Sec10CylModel Sec10CylinderQuotient.reflected.act y
            (earlySeedFrame 0 y)) =
          fun _ : Fin 2 => -(earlySeedFrame 0 (Sec10CylinderQuotient.reflected.act y)) :=
        funext fun _ => hde0 y
      rw [hfun] at h
      have hneg2 : A (Sec10CylinderQuotient.reflected.act y)
          (fun _ : Fin 2 => -(earlySeedFrame 0 (Sec10CylinderQuotient.reflected.act y))) =
          A (Sec10CylinderQuotient.reflected.act y)
            (fun _ : Fin 2 => earlySeedFrame 0 (Sec10CylinderQuotient.reflected.act y)) := by
        set e0 := earlySeedFrame 0 (Sec10CylinderQuotient.reflected.act y)
        have hstep1 : A (Sec10CylinderQuotient.reflected.act y) (fun _ : Fin 2 => -e0) =
            -A (Sec10CylinderQuotient.reflected.act y) ![e0, -e0] := by
          have h1 := (A (Sec10CylinderQuotient.reflected.act y)).map_update_smul
            ![e0, -e0] 0 (-1 : ℝ) e0
          have ha : Function.update ![e0, -e0] 0 ((-1 : ℝ) • e0) = fun _ : Fin 2 => -e0 := by
            funext i; fin_cases i <;> simp
          have hb : Function.update ![e0, -e0] 0 e0 = ![e0, -e0] := by
            funext i; fin_cases i <;> rfl
          rw [ha, hb, neg_one_smul] at h1
          exact h1
        have hstep2 : A (Sec10CylinderQuotient.reflected.act y) ![e0, -e0] =
            -A (Sec10CylinderQuotient.reflected.act y) (fun _ : Fin 2 => e0) := by
          have h2 := (A (Sec10CylinderQuotient.reflected.act y)).map_update_smul
            (fun _ : Fin 2 => e0) 1 (-1 : ℝ) e0
          have ha : Function.update (fun _ : Fin 2 => e0) 1 ((-1 : ℝ) • e0) = ![e0, -e0] := by
            funext i; fin_cases i <;> simp
          have hb : Function.update (fun _ : Fin 2 => e0) 1 e0 = fun _ : Fin 2 => e0 := by
            funext i; fin_cases i <;> rfl
          rw [ha, hb, neg_one_smul] at h2
          exact h2
        rw [hstep1, hstep2, neg_neg]
      exact hneg2.symm.trans h
    let eRefl : Sec10Cyl ≃ᵐ Sec10Cyl :=
      { toFun := Sec10CylinderQuotient.reflected.act
        invFun := Sec10CylinderQuotient.reflected.act
        left_inv := fun y => by cases y; simp [Sec10CylinderQuotient.act]
        right_inv := fun y => by cases y; simp [Sec10CylinderQuotient.act]
        measurable_toFun := (sec10Quotient_act_contMDiff .reflected).continuous.measurable
        measurable_invFun := (sec10Quotient_act_contMDiff .reflected).continuous.measurable }
    have hmp_e : MeasurePreserving eRefl cylinderGaussianMeasure cylinderGaussianMeasure :=
      measurePreserving_sec10Quotient_act .reflected
    have hcomp := hmp_e.integral_comp'
      (g := fun y : Sec10Cyl => ψ y * A y (fun _ => earlySeedFrame 0 y))
    change ∫ y : Sec10Cyl, ψ (Sec10CylinderQuotient.reflected.act y) *
        A (Sec10CylinderQuotient.reflected.act y)
          (fun _ => earlySeedFrame 0 (Sec10CylinderQuotient.reflected.act y))
        ∂cylinderGaussianMeasure =
      ∫ y : Sec10Cyl, ψ y * A y (fun _ => earlySeedFrame 0 y)
        ∂cylinderGaussianMeasure at hcomp
    have hneg_int :
        ∫ y : Sec10Cyl, ψ (Sec10CylinderQuotient.reflected.act y) *
            A (Sec10CylinderQuotient.reflected.act y)
              (fun _ => earlySeedFrame 0 (Sec10CylinderQuotient.reflected.act y))
            ∂cylinderGaussianMeasure =
          -(∫ y : Sec10Cyl, ψ y * A y (fun _ => earlySeedFrame 0 y)
            ∂cylinderGaussianMeasure) := by
      rw [← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      rw [hψ_odd y, heven y]
      ring
    linarith [hcomp, hneg_int]
  have hsub : earlySeedSobolevSubspace .reflected ≤ LinearMap.ker Φ.toLinearMap := by
    have hclosed : IsClosed (LinearMap.ker Φ.toLinearMap : Set EarlySeedVSpace) :=
      isClosed_singleton.preimage Φ.continuous
    exact Submodule.topologicalClosure_minimal _
      (Submodule.span_le.mpr fun v hv => hΦ_core v hv) hclosed
  rw [← hΦ_eq (u : EarlySeedVSpace)]
  exact hsub u.2

end GenericTypeI
