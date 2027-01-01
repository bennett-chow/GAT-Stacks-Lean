/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.HessianOperatorBounds

/-! # Finite weighted errors of actual Hessian operators

Quadratic Hessian bounds on the original smooth domains give the combined
error in the original metric, with separate constants and a subpartition form.
-/
noncomputable section

open Set Bundle Manifold
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Geometry.Riemannian

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Combine independently controlled Hessian identity errors in the original
metric. All smoothness domains and all nonnegative error constants remain
separate; only the finite family of coefficients must be nonnegative. -/
theorem norm_covDeriv_grad_error_sub_sum_le_of_hessian_bounds
    (g : SmoothRiemannianMetric I M) {f0 : M → ℝ} {U0 : Set M} {q : M}
    (hU0 : IsOpen U0) (hf0 : ContMDiffOn I 𝓘(ℝ) ∞ f0 U0) (hq0 : q ∈ U0)
    {C0 : ℝ} (hC0 : 0 ≤ C0)
    (hbound0 : ∀ X : TangentSpace I q,
      |hessFun g f0 q X X - g.inner q X X| ≤ C0 * g.inner q X X)
    {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (f : ι → M → ℝ) (U : ι → Set M) (C : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i)
    (hU : ∀ i ∈ s, IsOpen (U i))
    (hf : ∀ i ∈ s, ContMDiffOn I 𝓘(ℝ) ∞ (f i) (U i))
    (hq : ∀ i ∈ s, q ∈ U i)
    (hC : ∀ i ∈ s, 0 ≤ C i)
    (hbound : ∀ i ∈ s, ∀ X : TangentSpace I q,
      |hessFun g (f i) q X X - g.inner q X X| ≤ C i * g.inner q X X)
    (X : TangentSpace I q) :
    let A0 := (LeviCivita g) (fun z => gradFun g f0 z) q X - X
    let A : ι → TangentSpace I q :=
      fun i => (LeviCivita g) (fun z => gradFun g (f i) z) q X - X
    let Z := A0 - ∑ i ∈ s, a i • A i
    Real.sqrt (g.inner q Z Z) ≤
      (C0 + ∑ i ∈ s, a i * C i) * Real.sqrt (g.inner q X X) := by
  classical
  let A0 := (LeviCivita g) (fun z => gradFun g f0 z) q X - X
  let A : ι → TangentSpace I q :=
    fun i => (LeviCivita g) (fun z => gradFun g (f i) z) q X - X
  have hA0 : Real.sqrt (g.inner q A0 A0) ≤ C0 * Real.sqrt (g.inner q X X) :=
    norm_covDeriv_grad_sub_le_of_hessian_bound g hU0 hf0 hq0 hC0 hbound0 X
  have hA (i : ι) (hi : i ∈ s) :
      Real.sqrt (g.inner q (A i) (A i)) ≤ C i * Real.sqrt (g.inner q X X) :=
    norm_covDeriv_grad_sub_le_of_hessian_bound
      g (hU i hi) (hf i hi) (hq i hi) (hC i hi) (hbound i hi) X
  have hsum : ∀ t : Finset ι, t ⊆ s →
      Real.sqrt (g.inner q (∑ i ∈ t, a i • A i) (∑ i ∈ t, a i • A i)) ≤
        (∑ i ∈ t, a i * C i) * Real.sqrt (g.inner q X X) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
        intro _
        simp
    | @insert i t hi ih =>
        intro ht
        have his : i ∈ s := ht (Finset.mem_insert_self i t)
        have hts : t ⊆ s := fun j hj => ht (Finset.mem_insert_of_mem hj)
        have hterm : Real.sqrt (g.inner q (a i • A i) (a i • A i)) ≤
            (a i * C i) * Real.sqrt (g.inner q X X) := by
          rw [sqrt_inner_smul, abs_of_nonneg (ha i his)]
          exact (mul_le_mul_of_nonneg_left (hA i his) (ha i his)).trans_eq
            (mul_assoc (a i) (C i) (Real.sqrt (g.inner q X X))).symm
        simp only [Finset.sum_insert hi]
        calc
          Real.sqrt (g.inner q (a i • A i + ∑ j ∈ t, a j • A j)
              (a i • A i + ∑ j ∈ t, a j • A j)) ≤
              Real.sqrt (g.inner q (a i • A i) (a i • A i)) +
                Real.sqrt (g.inner q (∑ j ∈ t, a j • A j) (∑ j ∈ t, a j • A j)) :=
            sqrt_inner_add_le g q _ _
          _ ≤ (a i * C i) * Real.sqrt (g.inner q X X) +
              (∑ j ∈ t, a j * C j) * Real.sqrt (g.inner q X X) :=
            add_le_add hterm (ih hts)
          _ = (a i * C i + ∑ j ∈ t, a j * C j) *
              Real.sqrt (g.inner q X X) := by ring
  change Real.sqrt
      (g.inner q (A0 - ∑ i ∈ s, a i • A i) (A0 - ∑ i ∈ s, a i • A i)) ≤ _
  rw [sub_eq_add_neg]
  have htri := sqrt_inner_add_le g q A0 (-(∑ i ∈ s, a i • A i))
  simp only [map_neg, neg_apply, neg_neg] at htri
  exact htri.trans ((add_le_add hA0 (hsum s (fun _ hi => hi))).trans_eq (by ring))

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- If the Hessian errors have one common bound and the nonnegative weights
sum to at most one, the actual weighted error is bounded by twice that bound. -/
theorem norm_covDeriv_grad_error_sub_sum_le_of_hessian_bound_sum_le_one
    (g : SmoothRiemannianMetric I M) {f0 : M → ℝ} {U0 : Set M} {q : M}
    (hU0 : IsOpen U0) (hf0 : ContMDiffOn I 𝓘(ℝ) ∞ f0 U0) (hq0 : q ∈ U0)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound0 : ∀ X : TangentSpace I q,
      |hessFun g f0 q X X - g.inner q X X| ≤ C * g.inner q X X)
    {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (f : ι → M → ℝ) (U : ι → Set M)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hsum : ∑ i ∈ s, a i ≤ 1)
    (hU : ∀ i ∈ s, IsOpen (U i))
    (hf : ∀ i ∈ s, ContMDiffOn I 𝓘(ℝ) ∞ (f i) (U i))
    (hq : ∀ i ∈ s, q ∈ U i)
    (hbound : ∀ i ∈ s, ∀ X : TangentSpace I q,
      |hessFun g (f i) q X X - g.inner q X X| ≤ C * g.inner q X X)
    (X : TangentSpace I q) :
    let A0 := (LeviCivita g) (fun z => gradFun g f0 z) q X - X
    let A : ι → TangentSpace I q :=
      fun i => (LeviCivita g) (fun z => gradFun g (f i) z) q X - X
    let Z := A0 - ∑ i ∈ s, a i • A i
    Real.sqrt (g.inner q Z Z) ≤ (2 * C) * Real.sqrt (g.inner q X X) := by
  have h := norm_covDeriv_grad_error_sub_sum_le_of_hessian_bounds
    g hU0 hf0 hq0 hC hbound0 s a f U (fun _ => C)
    ha hU hf hq (fun _ _ => hC) hbound X
  have hcoef : C + ∑ i ∈ s, a i * C ≤ 2 * C := by
    calc
      C + ∑ i ∈ s, a i * C = C + (∑ i ∈ s, a i) * C := by
        rw [Finset.sum_mul]
      _ ≤ C + 1 * C := add_le_add le_rfl (mul_le_mul_of_nonneg_right hsum hC)
      _ = 2 * C := by ring
  exact h.trans (mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _))

end DifferentialGeometry.Geometry.Riemannian
end
