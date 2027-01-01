/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import DifferentialGeometry.Analysis.FiniteDimensional.CompleteSpace
public import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.Metric
public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Geometry.Metric.Construction.Existence
public import DifferentialGeometry.Geometry.Metric.Construction.SmoothMetricFromCoefficients
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.Defs
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Continuity
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.CovariantTwoTensor
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Recurrence
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Scaling
public import DifferentialGeometry.Geometry.Metric.Scaling.Defs
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq

/-!
# The space `Met^∞(M)` of smooth Riemannian metrics with the `C^∞` topology

This file defines:
- `DifferentialGeometry.SpaceOfMetrics.SymmTensor02Field I M`: the real vector space of smooth
  symmetric `(0,2)`-tensor fields on a smooth manifold `M`, equipped with the `C^∞` topology
  of uniform convergence of all covariant derivatives on compact subsets, defined via the
  all-encompassing family of seminorms `tensor02SeminormFamily` (over all reference metrics,
  all compact sets, and all derivative orders) so that the definition depends on no arbitrary
  choices.
- `DifferentialGeometry.SpaceOfMetrics.Met I M`: a type synonym for
  `DifferentialGeometry.SmoothRiemannianMetric I M` equipped with the induced `C^∞` topology
  via `g ↦ g.toSymmTensor02Field` (avoiding any `TopologicalSpace` instance clash on
  Mathlib's `Bundle.ContMDiffRiemannianMetric`), together with positive scalar multiplication
  `Met.scale` and affine perturbations `Met.addTensor` / `Met.addSmul`.

Formalizes the space `X = Met(M)` of smooth Riemannian metrics with the `C^∞` topology, the
ambient Fréchet space of smooth symmetric two-tensors, and affine lines `g_* + x v` in
`paper/generic-type-i.tex` (lines 51–58, 514, 17832–17879).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter
open scoped Manifold ContDiff _root_.Topology BigOperators
open _root_.Topology (IsInducing)
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness

namespace DifferentialGeometry.SpaceOfMetrics

section SymmTensor02

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Symmetry predicate for a smooth `(0,2)`-tensor field (`Tensor0SField ∞ 2`).
Formalizes the symmetry condition in "smooth symmetric two-tensors" (`paper/generic-type-i.tex`,
line 514 and lines 17833–17834). -/
def IsSymmetricTensor02
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M]
    (A : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2) :
    Prop :=
  ∀ (x : M) (v w : TangentSpace I x), A x ![v, w] = A x ![w, v]

/-- The real vector space of smooth symmetric `(0,2)`-tensor fields on `M`.
Reuses `DifferentialGeometry.Tensor0SBundle.Tensor0SField`. Formalizes the ambient space of
smooth symmetric two-tensors in `paper/generic-type-i.tex` (lines 514, 17833–17834, 17879). -/
structure SymmTensor02Field where
  /-- The underlying smooth `(0,2)`-tensor field. -/
  toTensor0SField :
    Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2
  /-- Symmetry in the two tangent vector arguments at every point. -/
  symm' : IsSymmetricTensor02 toTensor0SField

variable {I M}

namespace SymmTensor02Field

omit [FiniteDimensional ℝ E] in
lemma isManifold_one : IsManifold I 1 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide : (1 : WithTop ℕ∞) ≤ ∞)

omit [FiniteDimensional ℝ E] in
lemma isManifold_succ_infty : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := by
  change IsManifold I ∞ M
  infer_instance

/-- Pointwise bilinear evaluation of a smooth symmetric `(0,2)`-tensor field. -/
def apply (A : SymmTensor02Field I M) (x : M) (v w : TangentSpace I x) : ℝ :=
  A.toTensor0SField x ![v, w]

lemma symm (A : SymmTensor02Field I M) (x : M) (v w : TangentSpace I x) :
    A.apply x v w = A.apply x w v :=
  A.symm' x v w

@[ext]
theorem ext {A B : SymmTensor02Field I M}
    (h : A.toTensor0SField = B.toTensor0SField) : A = B := by
  cases A
  cases B
  cases h
  rfl

theorem toTensor0SField_injective :
    Function.Injective (toTensor0SField (I := I) (M := M)) :=
  fun _ _ h => ext h

theorem ext_apply {A B : SymmTensor02Field I M}
    (h : ∀ (x : M) (v w : TangentSpace I x), A.apply x v w = B.apply x v w) :
    A = B := by
  apply ext
  apply ContMDiffSection.ext
  intro x
  apply tensor0SSpace_ext
  intro v
  have hv : v = ![v 0, v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
  exact h x (v 0) (v 1)

instance : Zero (SymmTensor02Field I M) where
  zero :=
    { toTensor0SField := 0
      symm' := fun _ _ _ => rfl }

instance : Inhabited (SymmTensor02Field I M) := ⟨0⟩

instance : Add (SymmTensor02Field I M) where
  add A B :=
    { toTensor0SField := A.toTensor0SField + B.toTensor0SField
      symm' := fun x v w => by
        change A.toTensor0SField x ![v, w] + B.toTensor0SField x ![v, w] =
          A.toTensor0SField x ![w, v] + B.toTensor0SField x ![w, v]
        rw [A.symm' x v w, B.symm' x v w] }

instance : Neg (SymmTensor02Field I M) where
  neg A :=
    { toTensor0SField := -A.toTensor0SField
      symm' := fun x v w => by
        change -A.toTensor0SField x ![v, w] = -A.toTensor0SField x ![w, v]
        rw [A.symm' x v w] }

instance : Sub (SymmTensor02Field I M) where
  sub A B :=
    { toTensor0SField := A.toTensor0SField - B.toTensor0SField
      symm' := fun x v w => by
        change A.toTensor0SField x ![v, w] - B.toTensor0SField x ![v, w] =
          A.toTensor0SField x ![w, v] - B.toTensor0SField x ![w, v]
        rw [A.symm' x v w, B.symm' x v w] }

instance : SMul ℕ (SymmTensor02Field I M) := ⟨nsmulRec⟩

instance : SMul ℤ (SymmTensor02Field I M) := ⟨zsmulRec⟩

instance : SMul ℝ (SymmTensor02Field I M) where
  smul c A :=
    { toTensor0SField := c • A.toTensor0SField
      symm' := fun x v w => by
        change (c • A.toTensor0SField x) ![v, w] = (c • A.toTensor0SField x) ![w, v]
        rw [Tensor0SSpace.smul_apply, Tensor0SSpace.smul_apply, A.symm' x v w] }

@[simp] lemma toTensor0SField_zero : (0 : SymmTensor02Field I M).toTensor0SField = 0 := rfl

@[simp] lemma toTensor0SField_add (A B : SymmTensor02Field I M) :
    (A + B).toTensor0SField = A.toTensor0SField + B.toTensor0SField := rfl

@[simp] lemma toTensor0SField_neg (A : SymmTensor02Field I M) :
    (-A).toTensor0SField = -A.toTensor0SField := rfl

@[simp] lemma toTensor0SField_sub (A B : SymmTensor02Field I M) :
    (A - B).toTensor0SField = A.toTensor0SField - B.toTensor0SField := rfl

@[simp] lemma toTensor0SField_nsmul (A : SymmTensor02Field I M) (n : ℕ) :
    (n • A).toTensor0SField = n • A.toTensor0SField := by
  induction n with
  | zero =>
    change (0 : SymmTensor02Field I M).toTensor0SField = 0 • A.toTensor0SField
    rw [zero_smul, toTensor0SField_zero]
  | succ n ih =>
    change (nsmulRec n A + A).toTensor0SField = (n + 1) • A.toTensor0SField
    rw [toTensor0SField_add, succ_nsmul]
    change (n • A).toTensor0SField + A.toTensor0SField = n • A.toTensor0SField + A.toTensor0SField
    rw [ih]

@[simp] lemma toTensor0SField_zsmul (A : SymmTensor02Field I M) (z : ℤ) :
    (z • A).toTensor0SField = z • A.toTensor0SField := by
  rcases z with n | n
  · refine (toTensor0SField_nsmul A n).trans ?_
    simp only [Int.ofNat_eq_natCast, natCast_zsmul]
  · change (-((n + 1) • A)).toTensor0SField = Int.negSucc n • A.toTensor0SField
    rw [toTensor0SField_neg, toTensor0SField_nsmul, negSucc_zsmul]

@[simp] lemma toTensor0SField_smul (c : ℝ) (A : SymmTensor02Field I M) :
    (c • A).toTensor0SField = c • A.toTensor0SField := rfl

@[simp] lemma apply_zero (x : M) (v w : TangentSpace I x) :
    (0 : SymmTensor02Field I M).apply x v w = 0 := rfl

@[simp] lemma apply_add (A B : SymmTensor02Field I M) (x : M) (v w : TangentSpace I x) :
    (A + B).apply x v w = A.apply x v w + B.apply x v w := rfl

@[simp] lemma apply_neg (A : SymmTensor02Field I M) (x : M) (v w : TangentSpace I x) :
    (-A).apply x v w = -A.apply x v w := rfl

@[simp] lemma apply_sub (A B : SymmTensor02Field I M) (x : M) (v w : TangentSpace I x) :
    (A - B).apply x v w = A.apply x v w - B.apply x v w := rfl

@[simp] lemma apply_smul (c : ℝ) (A : SymmTensor02Field I M) (x : M) (v w : TangentSpace I x) :
    (c • A).apply x v w = c * A.apply x v w := rfl

instance : AddCommGroup (SymmTensor02Field I M) :=
  toTensor0SField_injective.addCommGroup toTensor0SField
    toTensor0SField_zero toTensor0SField_add toTensor0SField_neg toTensor0SField_sub
    toTensor0SField_nsmul toTensor0SField_zsmul

instance : Module ℝ (SymmTensor02Field I M) :=
  toTensor0SField_injective.module ℝ
    { toFun := toTensor0SField
      map_zero' := toTensor0SField_zero
      map_add' := toTensor0SField_add }
    toTensor0SField_smul

/-- The canonical linear embedding `SymmTensor02Field I M →ₗ[ℝ] Tensor0SField ... 2`. -/
def toTensor0SFieldLM :
    SymmTensor02Field I M →ₗ[ℝ]
      Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2 where
  toFun := toTensor0SField
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

end SymmTensor02Field

end SymmTensor02

section Seminorms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M]

attribute [local instance] DifferentialGeometry.Analysis.completeSpace_of_finiteDimensional

/-- Index type for the all-encompassing `C^∞` seminorm family on `SymmTensor02Field I M`:
every reference metric `gRef`, every compact subset `K ⊆ M`, and every derivative order `p : ℕ`.
Formalizes the reference-independent `C^∞` topology on symmetric two-tensors in
`paper/generic-type-i.tex` (lines 52, 514, 17832–17834). -/
structure Tensor02SeminormIdx
    (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] where
  /-- Background Riemannian metric used for the Levi-Civita connection and fiber norm. -/
  gRef : SmoothRiemannianMetric I M
  /-- Compact subset of `M` on which the supremum is taken. -/
  K : Set M
  /-- Compactness of `K`. -/
  isCompact_K : IsCompact K
  /-- Maximum covariant derivative order `p`. -/
  p : ℕ

/-- The `C^p` seminorm value `sup_{x ∈ K, a ≤ p} |∇^a_{gRef} A|_{gRef}(x)` on a smooth
symmetric `(0,2)`-tensor field `A`, reusing `tensor02CovDerivNormWith`.
Formalizes the `C^n` norm of a tensor using a background metric (`paper/generic-type-i.tex`,
lines 17832–17834, 17869). -/
def tensor02SeminormFun
    (gRef : SmoothRiemannianMetric I M) (K : Set M) (p : ℕ)
    (A : SymmTensor02Field I M) : ℝ :=
  sSup {r : ℝ | ∃ a ≤ p, ∃ x ∈ K,
    tensor02CovDerivNormWith (I := I) a A.toTensor0SField gRef gRef x = r}

lemma tensor02CovDerivNormWith_bddAbove
    (gRef : SmoothRiemannianMetric I M) {K : Set M} (hK : IsCompact K) (p : ℕ)
    (A : SymmTensor02Field I M) :
    BddAbove {r : ℝ | ∃ a ≤ p, ∃ x ∈ K,
      tensor02CovDerivNormWith (I := I) a A.toTensor0SField gRef gRef x = r} := by
  classical
  have h1 : ∀ a : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K,
      tensor02CovDerivNormWith (I := I) a A.toTensor0SField gRef gRef x ≤ C := fun a =>
    sqrtNormSq0S_bddOn (I := I) hK (a + 2) gRef
      (tensor02CovDeriv (I := I) A.toTensor0SField gRef a)
  choose Cf hCf0 hCf using h1
  have hne : (Finset.range (p + 1)).Nonempty := ⟨0, Finset.mem_range.2 (Nat.succ_pos p)⟩
  refine ⟨(Finset.range (p + 1)).sup' hne Cf, ?_⟩
  rintro r ⟨a, ha, x, hx, rfl⟩
  exact (hCf a x hx).trans (Finset.le_sup' Cf (Finset.mem_range.2 (Nat.lt_succ_of_le ha)))

lemma tensor02SeminormFun_nonneg
    (gRef : SmoothRiemannianMetric I M) (K : Set M) (p : ℕ) (A : SymmTensor02Field I M) :
    0 ≤ tensor02SeminormFun gRef K p A := by
  unfold tensor02SeminormFun
  exact Real.sSup_nonneg (by
    rintro r ⟨a, _, x, _, rfl⟩
    exact Real.sqrt_nonneg _)

lemma tensor02CovDerivNormWith_le_tensor02SeminormFun
    (gRef : SmoothRiemannianMetric I M) {K : Set M} (hK : IsCompact K) {a p : ℕ}
    (hap : a ≤ p) {x : M} (hx : x ∈ K) (A : SymmTensor02Field I M) :
    tensor02CovDerivNormWith (I := I) a A.toTensor0SField gRef gRef x ≤
      tensor02SeminormFun gRef K p A :=
  le_csSup (tensor02CovDerivNormWith_bddAbove gRef hK p A) ⟨a, hap, x, hx, rfl⟩

lemma tensor02SeminormFun_le_of_forall
    (gRef : SmoothRiemannianMetric I M) (K : Set M) (p : ℕ) (A : SymmTensor02Field I M)
    {C : ℝ} (hC : 0 ≤ C)
    (hpoint : ∀ a ≤ p, ∀ x ∈ K,
      tensor02CovDerivNormWith (I := I) a A.toTensor0SField gRef gRef x ≤ C) :
    tensor02SeminormFun gRef K p A ≤ C := by
  refine Real.sSup_le ?_ hC
  rintro r ⟨a, ha, x, hx, rfl⟩
  exact hpoint a ha x hx

lemma tensor02SeminormFun_zero
    (gRef : SmoothRiemannianMetric I M) (K : Set M) (p : ℕ) :
    tensor02SeminormFun gRef K p (0 : SymmTensor02Field I M) = 0 := by
  refine le_antisymm ?_ (tensor02SeminormFun_nonneg gRef K p 0)
  refine tensor02SeminormFun_le_of_forall gRef K p 0 le_rfl (fun a _ x _ => ?_)
  unfold tensor02CovDerivNormWith
  rw [SymmTensor02Field.toTensor0SField_zero, tensor02_cov_deriv_eq_cov_deriv_of_field,
    covDerivOfField_zero_tensor]
  have hzero : (0 : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (a + 2)) x =
      (0 : ℝ) • (0 : Tensor0SSpace (a + 2) I x) := (zero_smul ℝ _).symm
  change Real.sqrt (normSq0S (I := I) gRef x (a + 2)
    ((0 : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (a + 2)) x)) ≤ 0
  rw [hzero, sqrt_normSq0S_smul, abs_zero, zero_mul]

lemma tensor02SeminormFun_add_le
    (gRef : SmoothRiemannianMetric I M) {K : Set M} (hK : IsCompact K) (p : ℕ)
    (A B : SymmTensor02Field I M) :
    tensor02SeminormFun gRef K p (A + B) ≤
      tensor02SeminormFun gRef K p A + tensor02SeminormFun gRef K p B := by
  refine tensor02SeminormFun_le_of_forall gRef K p (A + B)
    (add_nonneg (tensor02SeminormFun_nonneg gRef K p A)
      (tensor02SeminormFun_nonneg gRef K p B))
    (fun a ha x hx => ?_)
  have hadd : tensor02CovDeriv (I := I) (A + B).toTensor0SField gRef a x =
      tensor02CovDeriv (I := I) A.toTensor0SField gRef a x +
        tensor02CovDeriv (I := I) B.toTensor0SField gRef a x := by
    rw [SymmTensor02Field.toTensor0SField_add, tensor02_cov_deriv_eq_cov_deriv_of_field,
      covDerivOfField_add, tensor02_cov_deriv_eq_cov_deriv_of_field,
      tensor02_cov_deriv_eq_cov_deriv_of_field]
    rfl
  calc
    tensor02CovDerivNormWith (I := I) a (A + B).toTensor0SField gRef gRef x
        = Real.sqrt (normSq0S (I := I) gRef x (a + 2)
            (tensor02CovDeriv (I := I) A.toTensor0SField gRef a x +
              tensor02CovDeriv (I := I) B.toTensor0SField gRef a x)) := by
          unfold tensor02CovDerivNormWith; rw [hadd]
    _ ≤ tensor02CovDerivNormWith (I := I) a A.toTensor0SField gRef gRef x +
          tensor02CovDerivNormWith (I := I) a B.toTensor0SField gRef gRef x :=
        sqrt_normSq0S_add_le (I := I) gRef x (a + 2) _ _
    _ ≤ tensor02SeminormFun gRef K p A + tensor02SeminormFun gRef K p B :=
        add_le_add
          (tensor02CovDerivNormWith_le_tensor02SeminormFun gRef hK ha hx A)
          (tensor02CovDerivNormWith_le_tensor02SeminormFun gRef hK ha hx B)

lemma tensor02SeminormFun_smul_le
    (gRef : SmoothRiemannianMetric I M) {K : Set M} (hK : IsCompact K) (p : ℕ)
    (c : ℝ) (A : SymmTensor02Field I M) :
    tensor02SeminormFun gRef K p (c • A) ≤ |c| * tensor02SeminormFun gRef K p A := by
  refine tensor02SeminormFun_le_of_forall gRef K p (c • A)
    (mul_nonneg (abs_nonneg c) (tensor02SeminormFun_nonneg gRef K p A))
    (fun a ha x hx => ?_)
  rw [SymmTensor02Field.toTensor0SField_smul, tensor02CovDerivNormWith_smul]
  exact mul_le_mul_of_nonneg_left
    (tensor02CovDerivNormWith_le_tensor02SeminormFun gRef hK ha hx A) (abs_nonneg c)

/-- The `C^p` seminorm on `SymmTensor02Field I M` associated to `(gRef, K, p)`. -/
def tensor02Seminorm
    (gRef : SmoothRiemannianMetric I M) {K : Set M} (hK : IsCompact K) (p : ℕ) :
    Seminorm ℝ (SymmTensor02Field I M) :=
  Seminorm.of (tensor02SeminormFun gRef K p)
    (tensor02SeminormFun_add_le gRef hK p)
    (fun c A => by
      refine le_antisymm ?_ ?_
      · simpa only [Real.norm_eq_abs] using tensor02SeminormFun_smul_le gRef hK p c A
      · by_cases hc : c = 0
        · subst hc
          simp [tensor02SeminormFun_zero]
        · have h := tensor02SeminormFun_smul_le gRef hK p c⁻¹ (c • A)
          rw [inv_smul_smul₀ hc, abs_inv] at h
          have hpos : (0 : ℝ) < |c| := abs_pos.mpr hc
          have hmul := mul_le_mul_of_nonneg_left h hpos.le
          rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
          simpa only [Real.norm_eq_abs] using hmul)

@[simp]
lemma tensor02Seminorm_apply
    (gRef : SmoothRiemannianMetric I M) {K : Set M} (hK : IsCompact K) (p : ℕ)
    (A : SymmTensor02Field I M) :
    tensor02Seminorm gRef hK p A = tensor02SeminormFun gRef K p A :=
  rfl

/-- The all-encompassing family of `C^p` seminorms over all reference metrics, all compact subsets,
and all derivative orders. -/
def tensor02SeminormFamily :
    SeminormFamily ℝ (SymmTensor02Field I M) (Tensor02SeminormIdx I M) :=
  fun idx => tensor02Seminorm idx.gRef idx.isCompact_K idx.p

/-- The fixed-reference family of `C^p` seminorms over all compact subsets `K ⊆ M` and orders
`p : ℕ`. -/
def tensor02SeminormFamilyOf (gRef : SmoothRiemannianMetric I M) :
    SeminormFamily ℝ (SymmTensor02Field I M) ({K : Set M // IsCompact K} × ℕ) :=
  fun kp => tensor02Seminorm gRef kp.1.2 kp.2

/-- On a compact manifold `M`, the countable fixed-reference family of `C^p` seminorms on `univ`. -/
def tensor02CompactSeminormFamily [CompactSpace M] (gRef : SmoothRiemannianMetric I M) :
    SeminormFamily ℝ (SymmTensor02Field I M) ℕ :=
  fun p => tensor02Seminorm gRef isCompact_univ p

/-- The `C^∞` topology on `SymmTensor02Field I M`, defined as the locally convex topology
generated by `tensor02SeminormFamily`.
Formalizes the `C^∞` Fréchet topology on smooth symmetric two-tensors in
`paper/generic-type-i.tex` (lines 514, 17850, 17878–17879). -/
instance : TopologicalSpace (SymmTensor02Field I M) :=
  (tensor02SeminormFamily (I := I) (M := M)).moduleFilterBasis.topology

theorem withSeminorms_tensor02SeminormFamily :
    WithSeminorms (tensor02SeminormFamily (I := I) (M := M)) :=
  ⟨rfl⟩

instance : IsTopologicalAddGroup (SymmTensor02Field I M) :=
  (withSeminorms_tensor02SeminormFamily (I := I) (M := M)).isTopologicalAddGroup

instance : ContinuousSMul ℝ (SymmTensor02Field I M) :=
  (withSeminorms_tensor02SeminormFamily (I := I) (M := M)).continuousSMul

instance : LocallyConvexSpace ℝ (SymmTensor02Field I M) :=
  (withSeminorms_tensor02SeminormFamily (I := I) (M := M)).toLocallyConvexSpace

instance : PolynormableSpace ℝ (SymmTensor02Field I M) :=
  (withSeminorms_tensor02SeminormFamily (I := I) (M := M)).toPolynormableSpace

end Seminorms

section PosDefAndMetrics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Positive-definiteness predicate on a smooth symmetric `(0,2)`-tensor field.
Characterizes the image of `Met I M` inside `SymmTensor02Field I M`
(`paper/generic-type-i.tex`, line 514: "`X` is open in it"). -/
def IsPosDefTensor02 (A : SymmTensor02Field I M) : Prop :=
  ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → 0 < A.apply x v v

/-- Pointwise inner-product map `TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ` associated to
a `SymmTensor02Field I M`. -/
def SymmTensor02Field.toBilinear (A : SymmTensor02Field I M) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (continuousMultilinearCurryFin1 ℝ (TangentSpace I x) ℝ).toContinuousLinearMap.comp
    ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => TangentSpace I x) ℝ)
      (A.toTensor0SField x))

@[simp]
lemma SymmTensor02Field.toBilinear_apply (A : SymmTensor02Field I M) (x : M)
    (v w : TangentSpace I x) :
    A.toBilinear x v w = A.apply x v w := by
  change (A.toTensor0SField x) (Fin.cons v (fun _ : Fin 1 => w)) = A.apply x v w
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Construct a `SmoothRiemannianMetric I M` from a positive-definite smooth symmetric
`(0,2)`-tensor field `A`, reusing `DifferentialGeometry.Geometry.smoothMetric_of_localCoeff`. -/
def SymmTensor02Field.toSmoothRiemannianMetric
    (A : SymmTensor02Field I M) (hpos : IsPosDefTensor02 A) :
    SmoothRiemannianMetric I M :=
  letI : IsManifold I 1 M := SymmTensor02Field.isManifold_one
  let _ := tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
  { inner := A.toBilinear
    symm := fun x v w => by
      rw [SymmTensor02Field.toBilinear_apply, SymmTensor02Field.toBilinear_apply]
      exact A.symm x v w
    pos := fun x v hv => by
      rw [SymmTensor02Field.toBilinear_apply]
      exact hpos x v hv
    isVonNBounded := fun x =>
      let gx : E →L[ℝ] E →L[ℝ] ℝ := A.toBilinear x
      DifferentialGeometry.Geometry.posDef_isVonNBounded (E := E) gx
        (fun v hv => by
          let v' : TangentSpace I x := v
          change 0 < A.toBilinear x v' v'
          rw [SymmTensor02Field.toBilinear_apply]
          exact hpos x v' hv)
    contMDiff := by
      classical
      have hmet := DifferentialGeometry.Geometry.smoothMetric_of_localCoeff (I := I) (M := M)
        A.toBilinear
        (fun x v w => by
          rw [SymmTensor02Field.toBilinear_apply, SymmTensor02Field.toBilinear_apply]
          exact A.symm x v w)
        (fun x v hv => by
          rw [SymmTensor02Field.toBilinear_apply]
          exact hpos x v hv)
        (fun x₀ i j => by
          let eT := trivializationAt E (TangentSpace I : M → Type _) x₀
          let e2 := trivializationAt (Tensor0SModel 2 ℝ E)
            (fun y : M => Tensor0SSpace 2 I y) x₀
          have hbsub : eT.baseSet ⊆ e2.baseSet := fun _ hy => hy
          have hsec : ContMDiffOn I 𝓘(ℝ, Tensor0SModel 2 ℝ E) ∞
              (fun x => (e2 ⟨x, A.toTensor0SField x⟩).2) eT.baseSet :=
            (e2.contMDiffOn_section_iff eT.open_baseSet hbsub).mp
              A.toTensor0SField.contMDiff.contMDiffOn
          let ev : Tensor0SModel 2 ℝ E →L[ℝ] ℝ :=
            ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) ℝ
              ![DifferentialGeometry.Geometry.mdlBasis E i,
                DifferentialGeometry.Geometry.mdlBasis E j]
          have hev : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
              (fun x => ev (e2 ⟨x, A.toTensor0SField x⟩).2) eT.baseSet :=
            ev.contMDiff.comp_contMDiffOn hsec
          refine hev.congr (fun x hx => ?_)
          simp only [ev, ContinuousMultilinearMap.apply_apply,
            SymmTensor02Field.toBilinear_apply, SymmTensor02Field.apply]
          change (A.toTensor0SField x)
              ![DifferentialGeometry.Geometry.frameVec (I := I) x₀ i x,
                DifferentialGeometry.Geometry.frameVec (I := I) x₀ j x] =
            ((eT.continuousMultilinearMap ℝ 2) ⟨x, A.toTensor0SField x⟩).2
              ![DifferentialGeometry.Geometry.mdlBasis E i,
                DifferentialGeometry.Geometry.mdlBasis E j]
          rw [Bundle.Trivialization.continuousMultilinearMap_apply,
            ContinuousMultilinearMap.compContinuousLinearMap_apply]
          congr 1
          funext a
          fin_cases a <;> rfl)
      intro x₀
      refine (hmet.choose.contMDiff x₀).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => ?_)
      apply TotalSpace.mk_inj.mpr
      ext v w
      exact (hmet.choose_spec x v w).symm }

@[simp]
lemma SymmTensor02Field.toSmoothRiemannianMetric_inner
    (A : SymmTensor02Field I M) (hpos : IsPosDefTensor02 A)
    (x : M) (v w : TangentSpace I x) :
    (A.toSmoothRiemannianMetric hpos).inner x v w = A.apply x v w :=
  A.toBilinear_apply x v w

/-- Embed a `SmoothRiemannianMetric I M` into `SymmTensor02Field I M` via
`Tensor0SBundle.metricTensorField`. -/
def _root_.DifferentialGeometry.SmoothRiemannianMetric.toSymmTensor02Field
    (g : SmoothRiemannianMetric I M) : SymmTensor02Field I M where
  toTensor0SField :=
    letI : IsManifold I 1 M := SymmTensor02Field.isManifold_one
    letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := SymmTensor02Field.isManifold_succ_infty
    metricTensorField (I := I) g
  symm' x v w := by
    let : IsManifold I 1 M := SymmTensor02Field.isManifold_one
    let : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := SymmTensor02Field.isManifold_succ_infty
    simp only [metricTensorField_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact g.symm x v w

@[simp]
lemma _root_.DifferentialGeometry.SmoothRiemannianMetric.toSymmTensor02Field_apply
    (g : SmoothRiemannianMetric I M) (x : M) (v w : TangentSpace I x) :
    g.toSymmTensor02Field.apply x v w = g.inner x v w := by
  let : IsManifold I 1 M := SymmTensor02Field.isManifold_one
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := SymmTensor02Field.isManifold_succ_infty
  simp [SymmTensor02Field.apply, SmoothRiemannianMetric.toSymmTensor02Field,
    metricTensorField_apply]

lemma _root_.DifferentialGeometry.SmoothRiemannianMetric.isPosDef_toSymmTensor02Field
    (g : SmoothRiemannianMetric I M) : IsPosDefTensor02 g.toSymmTensor02Field :=
  fun x v hv => by
    rw [g.toSymmTensor02Field_apply]
    exact g.pos x v hv

@[simp]
lemma SymmTensor02Field.toSmoothRiemannianMetric_toSymmTensor02Field
    (A : SymmTensor02Field I M) (hpos : IsPosDefTensor02 A) :
    (A.toSmoothRiemannianMetric hpos).toSymmTensor02Field = A := by
  apply SymmTensor02Field.ext_apply
  intro x v w
  simp [SmoothRiemannianMetric.toSymmTensor02Field_apply]

@[simp]
lemma _root_.DifferentialGeometry.SmoothRiemannianMetric.toSymmTensor02Field_toMetric
    (g : SmoothRiemannianMetric I M) :
    g.toSymmTensor02Field.toSmoothRiemannianMetric g.isPosDef_toSymmTensor02Field = g := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  simp

/-- The space `Met^∞(M)` of smooth Riemannian metrics on `M`, as a type synonym for
`DifferentialGeometry.SmoothRiemannianMetric I M`. Using a dedicated structure avoids any
`TopologicalSpace` instance clash on Mathlib's `Bundle.ContMDiffRiemannianMetric`.
Formalizes `X = Met(M)` in `paper/generic-type-i.tex` (lines 51–52, 69–70). -/
structure Met
    (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] where
  /-- The underlying `SmoothRiemannianMetric I M`. -/
  toMetric : SmoothRiemannianMetric I M

/-- Equivalence between `Met I M` and `SmoothRiemannianMetric I M`. -/
def Met.equiv : Met I M ≃ SmoothRiemannianMetric I M where
  toFun := Met.toMetric
  invFun := Met.mk
  left_inv _ := rfl
  right_inv _ := rfl

omit [FiniteDimensional ℝ E] in
@[ext]
theorem Met.ext_inner {g h : Met I M}
    (hinner : ∀ (x : M) (v w : TangentSpace I x), g.toMetric.inner x v w = h.toMetric.inner x v w) :
    g = h := by
  cases g
  cases h
  congr 1
  exact SmoothRiemannianMetric.ext_inner hinner

/-- The canonical embedding `Met I M → SymmTensor02Field I M` sending a metric to its
metric `(0,2)`-tensor field. -/
def Met.toSymmTensor02Field (g : Met I M) : SymmTensor02Field I M :=
  g.toMetric.toSymmTensor02Field

@[simp]
lemma Met.toSymmTensor02Field_apply (g : Met I M) (x : M) (v w : TangentSpace I x) :
    g.toSymmTensor02Field.apply x v w = g.toMetric.inner x v w :=
  g.toMetric.toSymmTensor02Field_apply x v w

lemma Met.isPosDef_toSymmTensor02Field (g : Met I M) :
    IsPosDefTensor02 g.toSymmTensor02Field :=
  g.toMetric.isPosDef_toSymmTensor02Field

/-- Construct an element of `Met I M` from a positive-definite smooth symmetric `(0,2)`-tensor
field. -/
def SymmTensor02Field.toMet (A : SymmTensor02Field I M) (hpos : IsPosDefTensor02 A) : Met I M :=
  ⟨A.toSmoothRiemannianMetric hpos⟩

@[simp]
lemma SymmTensor02Field.toMet_toSymmTensor02Field
    (A : SymmTensor02Field I M) (hpos : IsPosDefTensor02 A) :
    (A.toMet hpos).toSymmTensor02Field = A :=
  A.toSmoothRiemannianMetric_toSymmTensor02Field hpos

section TopologyOnMet

variable [T2Space M]

/-- The `C^∞` topology on `Met I M`, induced by the embedding `Met.toSymmTensor02Field` into
`SymmTensor02Field I M`.
Formalizes "Give its space `X = Met(M)` of smooth Riemannian metrics the `C^∞` topology" in
`paper/generic-type-i.tex` (lines 51–52, 514). -/
instance : TopologicalSpace (Met I M) :=
  TopologicalSpace.induced (Met.toSymmTensor02Field (I := I) (M := M)) inferInstance

/-- The `C^∞` topology directly on `SmoothRiemannianMetric I M`, as an explicit `def`
(not a typeclass instance) for callers working with `SmoothRiemannianMetric` directly. -/
@[instance_reducible]
def smoothRiemannianMetricCInfTopology : TopologicalSpace (SmoothRiemannianMetric I M) :=
  TopologicalSpace.induced (SmoothRiemannianMetric.toSymmTensor02Field (I := I) (M := M))
    inferInstance

lemma Met.isInducing_toSymmTensor02Field :
    IsInducing (Met.toSymmTensor02Field (I := I) (M := M)) :=
  ⟨rfl⟩

end TopologyOnMet

/-- Positive scaling `c • g` on `Met I M` for `c > 0`, reusing `DifferentialGeometry.scaleMetric`.
-/
def Met.scale (c : ℝ) (hc : 0 < c) (g : Met I M) : Met I M :=
  ⟨scaleMetric (I := I) c hc g.toMetric⟩

omit [FiniteDimensional ℝ E] in
@[simp]
lemma Met.scale_inner (c : ℝ) (hc : 0 < c) (g : Met I M) (x : M) (v w : TangentSpace I x) :
    (g.scale c hc).toMetric.inner x v w = c * g.toMetric.inner x v w :=
  rfl

@[simp]
lemma Met.toSymmTensor02Field_scale (c : ℝ) (hc : 0 < c) (g : Met I M) :
    (g.scale c hc).toSymmTensor02Field = c • g.toSymmTensor02Field := by
  apply SymmTensor02Field.ext_apply
  intro x v w
  simp

omit [FiniteDimensional ℝ E] in
lemma Met.scale_one (g : Met I M) : g.scale 1 zero_lt_one = g := by
  ext x v w
  simp

omit [FiniteDimensional ℝ E] in
lemma Met.scale_mul (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (g : Met I M) :
    (g.scale b hb).scale a ha = g.scale (a * b) (mul_pos ha hb) := by
  ext x v w
  simp [mul_assoc]

/-- Perturbation `g + h` of a Riemannian metric `g` by a symmetric `(0,2)`-tensor field `h`,
requiring positive definiteness of `g + h`.
Formalizes perturbations in the ambient space of symmetric two-tensors
(`paper/generic-type-i.tex`, lines 514, 17879). -/
def Met.addTensor (g : Met I M) (h : SymmTensor02Field I M)
    (hpos : IsPosDefTensor02 (g.toSymmTensor02Field + h)) : Met I M :=
  (g.toSymmTensor02Field + h).toMet hpos

@[simp]
lemma Met.toSymmTensor02Field_addTensor (g : Met I M) (h : SymmTensor02Field I M)
    (hpos : IsPosDefTensor02 (g.toSymmTensor02Field + h)) :
    (g.addTensor h hpos).toSymmTensor02Field = g.toSymmTensor02Field + h :=
  (g.toSymmTensor02Field + h).toMet_toSymmTensor02Field hpos

@[simp]
lemma Met.addTensor_inner (g : Met I M) (h : SymmTensor02Field I M)
    (hpos : IsPosDefTensor02 (g.toSymmTensor02Field + h)) (x : M) (v w : TangentSpace I x) :
    (g.addTensor h hpos).toMetric.inner x v w = g.toMetric.inner x v w + h.apply x v w := by
  rw [← Met.toSymmTensor02Field_apply, Met.toSymmTensor02Field_addTensor]
  simp

/-- Point along an affine line `g + x • v` in `Met I M` where positive definite.
Formalizes the affine line `G(x) = g_* + x v` in `paper/generic-type-i.tex` (line 17879). -/
def Met.addSmul (g : Met I M) (v : SymmTensor02Field I M) (x : ℝ)
    (hx : IsPosDefTensor02 (g.toSymmTensor02Field + x • v)) : Met I M :=
  g.addTensor (x • v) hx

@[simp]
lemma Met.toSymmTensor02Field_addSmul (g : Met I M) (v : SymmTensor02Field I M) (x : ℝ)
    (hx : IsPosDefTensor02 (g.toSymmTensor02Field + x • v)) :
    (g.addSmul v x hx).toSymmTensor02Field = g.toSymmTensor02Field + x • v :=
  g.toSymmTensor02Field_addTensor (x • v) hx

@[simp]
lemma Met.addSmul_inner (g : Met I M) (v : SymmTensor02Field I M) (t : ℝ)
    (ht : IsPosDefTensor02 (g.toSymmTensor02Field + t • v)) (x : M) (u w : TangentSpace I x) :
    (g.addSmul v t ht).toMetric.inner x u w = g.toMetric.inner x u w + t * v.apply x u w := by
  simp [Met.addSmul]

end PosDefAndMetrics

end DifferentialGeometry.SpaceOfMetrics
