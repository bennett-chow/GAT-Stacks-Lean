/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.CovariantComponents
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

/-! # From intrinsic curvature-derivative bounds to coordinate bounds

An ordinary derivative equals the next covariant derivative plus a sum of lower-order
components multiplied by the coordinate connection. This triangular recurrence loses
no metric derivatives for a tensor of positive rank, and gains one for a scalar.
-/

noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold InnerProductSpace BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle

namespace BryantBlueprint
local notation "I₄" => 𝓘(ℝ, Cart)
local notation "L∞" => comap (norm : Cart → ℝ) atTop

private theorem size_prod {ι : Type*} (I : Finset ι) (u : ι → Cart → ℝ)
    (h : ∀ i ∈ I, PolynomialSize (u i)) : PolynomialSize (fun x => ∏ i ∈ I, u i x) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using PolynomialSize.const (1 : ℝ)
  | @insert i I hi ih =>
    simpa only [Finset.prod_insert hi] using (h i (Finset.mem_insert_self ..)).mul
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

private theorem size_sqrt {u : Cart → ℝ} (hu : PolynomialSize u) :
    PolynomialSize (fun x => √(u x)) := by
  apply (PolynomialSize.const (1 : ℝ)).of_sum hu
  exact .of_forall fun x => by
    simp only [Real.norm_eq_abs, abs_one, abs_of_nonneg (Real.sqrt_nonneg _)]
    by_cases h : 0 ≤ u x
    · rw [abs_of_nonneg h]
      nlinarith [Real.sq_sqrt h, sq_nonneg (Real.sqrt (u x) - 1)]
    · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h)]
      positivity

namespace NormalEndChart
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M]
  [T2Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- Intrinsic pointwise estimates, using the metric tensor norm on the actual manifold. -/
def IntrinsicCovBounds {r : ℕ} (A : Tensor0SField (I := I₄) (M := M) ∞ r) : Prop :=
  ∀ k : ℕ, PolynomialSize (fun x => √(normSq0S g (C.chart x) (r + k)
    (iterCov g r A k (C.chart x))))

theorem size_covComponent {r : ℕ} {A : Tensor0SField (I := I₄) (M := M) ∞ r}
    (hA : C.IntrinsicCovBounds A) (hG : PolynomialSize C.gram) (k : ℕ) (v : Fin (r + k) → Cart) :
    PolynomialSize (C.covComponent A k v) := by
  let ℓ (i : Fin (r + k)) := fun x => √(C.gram x (v i) (v i))
  have hb (i : Fin (r + k)) : PolynomialSize (ℓ i) := size_sqrt
    ((hG.clm_apply (PolynomialSize.const (v i))).clm_apply (PolynomialSize.const (v i)))
  apply (hA k).of_product (size_prod Finset.univ ℓ (fun i _ => hb i))
  apply Filter.Eventually.of_forall
  intro x
  obtain ⟨e, he⟩ := exists_orthonormal_basis g (C.chart x)
  have hbnd := abs_apply_le_sqrt_normSq0S g (C.chart x) (r + k) e he
    (iterCov g r A k (C.chart x)) (fun i => mfderiv I₄ I₄ C.chart x (v i))
  simp only [Real.norm_eq_abs, Finset.abs_prod, abs_of_nonneg (Real.sqrt_nonneg _), ℓ]
  exact hbnd

private abbrev basis := EuclideanSpace.basisFun (Fin 4) ℝ

private def derivativeSlots (i : Fin 4) : (Cart →L[ℝ] ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.apply ℝ ℝ (basis i)

private theorem derivativeSlots_separate (L : Cart →L[ℝ] ℝ) (h : ∀ i, derivativeSlots i L = 0) :
    L = 0 := by
  ext v
  have hh := congrArg L (basis.sum_repr' v)
  change ∀ i, L (basis i) = 0 at h
  simpa only [map_sum, map_smul, h, smul_zero, Finset.sum_const_zero, zero_apply] using hh.symm

private theorem covComponent_update {r : ℕ} (A : Tensor0SField (I := I₄) (M := M) ∞ r) (k : ℕ)
    (v : Fin (r + k) → Cart) (j : Fin (r + k)) (w x : Cart) :
    C.covComponent A k (Function.update v j w) x =
      ∑ i : Fin 4, ⟪basis i, w⟫_ℝ * C.covComponent A k (Function.update v j (basis i)) x := by
  let T : ContinuousMultilinearMap ℝ (fun _ : Fin (r + k) => Cart) ℝ :=
    (iterCov g r A k (C.chart x)).compContinuousLinearMap (fun _ => mfderiv I₄ I₄ C.chart x)
  let L : Cart →ₗ[ℝ] ℝ := T.toMultilinearMap.toLinearMap v j
  change L w = ∑ i, ⟪basis i, w⟫_ℝ * L (basis i)
  calc
    L w = L (∑ i, ⟪basis i, w⟫_ℝ • basis i) := congrArg L (basis.sum_repr' w).symm
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]

omit [T2Space M] in
private theorem source_event : ∀ᶠ x in L∞, x ∈ C.chart.source :=
  (tendsto_comap.eventually_gt_atTop C.start).mono fun x hx => (C.source_iff x).mpr hx

private theorem jetSum {ι : Type*} [Fintype ι] {n : ℕ} {u : ι → Cart → ℝ}
    (hs : ∀ i, ∀ᶠ x in L∞, ContDiffAt ℝ ∞ (u i) x) (hu : ∀ i, JetBoundAlong id n (u i)) :
    JetBoundAlong id n (fun y => ∑ j, u j y) := by
  have he : (fun y => ∑ j, u j y) = ∑ i, u i := by funext y; simp
  rw [he]
  exact JetBoundAlong.finset_sum Finset.univ (fun i _ => hs i) (fun i _ => hu i)

/-- The metric and its inverse through order `n` control the ordinary derivatives through
order `n` of every fixed component of every intrinsic covariant derivative. -/
theorem jetBound_covComponent {r : ℕ} {A : Tensor0SField (I := I₄) (M := M) ∞ r}
    (hA : C.HasTensorGerms A) (hB : C.IntrinsicCovBounds A) (n : ℕ)
    (hG : JetBoundAlong id n C.gram) (hI : JetBoundAlong id n (fun x => (C.gram x).inverse))
    (k : ℕ) (v : Fin (r + k) → Cart) : JetBoundAlong id n (C.covComponent A k v) := by
  have hsm (k : ℕ) (v : Fin (r + k) → Cart) :
      ∀ᶠ x in L∞, ContDiffAt ℝ ∞ (C.covComponent A k v) x :=
    (C.source_event).mono fun _ hx => C.covComponent_smooth hA k v hx
  have hG₀ : PolynomialSize C.gram :=
    (JetBoundAlong.zero_iff (p := id) (u := C.gram)).mp (hG.mono (Nat.zero_le _))
  have h₀ := C.size_covComponent hB hG₀
  induction n generalizing k with
  | zero => exact (JetBoundAlong.zero_iff (p := id) (u := C.covComponent A k v)).mpr (h₀ k v)
  | succ n ih =>
    have hsmall := ih (hG.mono (Nat.le_succ n)) (hI.mono (Nat.le_succ n))
    have hgi := (C.source_event).mono fun x hx =>
      And.intro (C.gram_smooth.contDiffAt (C.chart.open_source.mem_nhds hx)) (C.gram_invertible hx)
    have hc (a b : Cart) := jetBound_coordinateConnection hG (hI.mono (Nat.le_succ n)) hgi a b
    have hcs (a b : Cart) := hgi.mono fun x hx => coordinateConnection_smooth hx.1 hx.2 a b
    apply JetBoundAlong.succ_of_fderiv (p := id) (u := C.covComponent A k v) (h₀ k v)
    apply JetBoundAlong.of_components derivativeSlots derivativeSlots_separate
      ((hsm k v).mono fun _ hh => hh.fderiv_right (m := ∞) le_rfl)
    intro l
    let q (j : Fin (r + k)) (i : Fin 4) (y : Cart) := ⟪basis i,
      coordinateConnection C.gram (basis l) (v j) y⟫_ℝ
    let t (j : Fin (r + k)) (i : Fin 4) := C.covComponent A k (Function.update v j (basis i))
    have hq (j i) := (hc (basis l) (v j)).clm (innerSL ℝ (basis i)) (hcs _ _)
    have hqs (j i) : ∀ᶠ x in L∞, ContDiffAt ℝ ∞ (q j i) x :=
      (hcs (basis l) (v j)).mono fun x hx => (innerSL ℝ (basis i)).contDiff.contDiffAt.comp x hx
    have hts (j i) : ∀ᶠ x in L∞, ContDiffAt ℝ ∞ (t j i) x := hsm _ _
    have hterm (j i) : JetBoundAlong id n (fun x => q j i x * t j i x) :=
      (hq j i).bilinear (hsmall k (Function.update v j (basis i))) (ContinuousLinearMap.mul ℝ ℝ)
        ((hqs j i).and (hts j i))
    have hterms (j i) : ∀ᶠ x in L∞, ContDiffAt ℝ ∞ (fun y => q j i y * t j i y) x :=
      ((hqs j i).and (hts j i)).mono fun _ h => h.1.mul h.2
    have hS (j) : ∀ᶠ x in L∞, ContDiffAt ℝ ∞ (fun y => ∑ i, q j i y * t j i y) x :=
      (Filter.eventually_all.mpr (hterms j)).mono fun _ hh => ContDiffAt.sum fun i _ => hh i
    have hsum := jetSum hS (fun j => jetSum (hterms j) (hterm j))
    have hsums : ∀ᶠ x in L∞, ContDiffAt ℝ ∞ (fun y => ∑ j, ∑ i, q j i y * t j i y) x :=
      (Filter.eventually_all.mpr hS).mono fun _ hh => ContDiffAt.sum fun j _ => hh j
    apply ((hsmall (k + 1) (Fin.cons (basis l) v)).add hsum ((hsm _ _).and hsums)).congr
    filter_upwards [C.source_event] with x hx
    filter_upwards [C.chart.open_source.mem_nhds hx] with y hy
    change _ + _ = fderiv ℝ (C.covComponent A k v) y (basis l)
    rw [C.fderiv_covComponent hA k v (basis l) hy]
    congr 1
    exact Finset.sum_congr rfl fun j _ => (C.covComponent_update A k v j _ y).symm

/-- With no tensor slots the first derivative has no Christoffel correction. This allows
an additional ordinary derivative at the same order of metric control. -/
theorem jetBound_scalarComponent {A : Tensor0SField (I := I₄) (M := M) ∞ 0}
    (hA : C.HasTensorGerms A) (hB : C.IntrinsicCovBounds A) (n : ℕ)
    (hG : JetBoundAlong id n C.gram) (hI : JetBoundAlong id n (fun x => (C.gram x).inverse)) :
    JetBoundAlong id (n + 1) (C.covComponent A 0 Fin.elim0) := by
  let v : Fin 0 → Cart := Fin.elim0
  have hj := C.jetBound_covComponent hA hB n hG hI
  have h₀ : PolynomialSize (C.covComponent A 0 v) :=
    (JetBoundAlong.zero_iff (p := id) (u := C.covComponent A 0 v)).mp
      ((hj 0 v).mono (Nat.zero_le n))
  apply JetBoundAlong.succ_of_fderiv (p := id) (u := C.covComponent A 0 v) h₀
  apply JetBoundAlong.of_components derivativeSlots derivativeSlots_separate
    ((C.source_event).mono fun _ hx =>
      (C.covComponent_smooth hA 0 v hx).fderiv_right (m := ∞) le_rfl)
  intro i
  apply (hj 1 (Fin.cons (basis i) v)).congr
  filter_upwards [C.source_event] with x hx
  filter_upwards [C.chart.open_source.mem_nhds hx] with y hy
  change _ = fderiv ℝ (C.covComponent A 0 v) y (basis i)
  let q (j : Fin 0) := C.covComponent A 0
    (Function.update v j (coordinateConnection C.gram (basis i) (v j) y)) y
  have hz : ∑ j, q j = 0 := Finset.sum_eq_zero fun j _ => Fin.elim0 j
  have H := (C.fderiv_covComponent hA 0 v (basis i) hy).symm
  change C.covComponent A 1 (Fin.cons (basis i) v) y + ∑ j, q j = _ at H
  rw [hz, add_zero] at H
  exact H

end NormalEndChart
end BryantBlueprint
