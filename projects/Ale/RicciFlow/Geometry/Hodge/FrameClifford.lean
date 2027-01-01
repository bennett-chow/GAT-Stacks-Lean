/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Tensor.Alternating.Wedge
import RicciFlow.Geometry.Hodge.MetricPairing

/-!
# Exterior multiplication, insertion, and the normalized frame energy identity

The existing covector wedge is the unnormalized alternating slot sum. First-slot
insertion satisfies the Clifford anticommutator with this wedge, with coefficient
one. Their adjunction uses the actual normalized form metric induced by `g`.

The resulting pointwise energy identity holds in every positive form degree,
with a separate scalar case. Its remainder is a difference of mixed insertion
pairings; geometric integration by parts is a subsequent step. Neither a global
frame nor a connection is needed for this fiber identity. No operator-norm
instance on alternating maps is changed, and empty bases are allowed.
-/

noncomputable section
open scoped BigOperators
namespace ContinuousAlternatingMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
/-- The creation--contraction anticommutator in every positive form degree. -/
theorem curryLeft_covectorWedge_add (ℓ : E →L[ℝ] ℝ) (a : E [⋀^Fin (k + 1)]→L[ℝ] ℝ) (v : E) :
    (covectorWedge ℓ a).curryLeft v + covectorWedge ℓ (a.curryLeft v) = ℓ v • a := by
  ext w
  change uncurryFin (ℓ.smulRight a) (Fin.cons v w) +
    uncurryFin (ℓ.smulRight (a.curryLeft v)) w = ℓ v * a w
  rw [uncurryFin_apply, Fin.sum_univ_succ, uncurryFin_apply]
  have hr (p : Fin (k + 1)) : a (p.succ.removeNth (Fin.cons v w : Fin (k + 2) → E)) =
      a (Matrix.vecCons v (p.removeNth w)) := by
    apply congrArg a
    ext q
    cases q using Fin.cases <;> simp [Fin.removeNth, Matrix.vecCons]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, Fin.cons_zero,
    Fin.removeNth_zero, Fin.tail_cons, Fin.val_zero, pow_zero, one_smul,
    Fin.cons_succ, Fin.val_succ, pow_succ, hr, curryLeft_apply_apply,
    mul_neg_one, neg_smul, Finset.sum_neg_distrib, smul_eq_mul]
  simp

/-- In degree zero, insertion of a covector wedge is scalar multiplication. -/
theorem curryLeft_covectorWedge_zero (ℓ : E →L[ℝ] ℝ)
    (a : E [⋀^Fin 0]→L[ℝ] ℝ) (v : E) :
    (covectorWedge ℓ a).curryLeft v = ℓ v • a := by
  ext w
  change uncurryFin (ℓ.smulRight a) (Fin.cons v w) = ℓ v * a w
  rw [uncurryFin_apply, Fin.sum_univ_one]
  simp

end ContinuousAlternatingMap

open Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.DifferentialForm
open ContinuousAlternatingMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [Fintype ι] in
/-- Covector wedge and insertion are adjoint for the actual normalized metric. -/
theorem normalizedMetric_inner_covectorWedge_frame [Finite ι] (g : SmoothRiemannianMetric I M)
    (k : ℕ) (x : M)
    (e : Module.Basis ι ℝ (TangentSpace I x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (i : ι) (a : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)
    (b : TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    (normalizedMetric g (k + 1)).inner x (covectorWedge (g.inner x (e i)) a) b =
      (normalizedMetric g k).inner x a (b.curryLeft (e i)) := by
  let := Fintype.ofFinite ι
  rw [normalizedMetric_inner_eq_sum g (k + 1) x e he]
  rw [covectorWedge, sum_uncurryFin_mul]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, he, ite_mul, one_mul, zero_mul]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq]
  rw [normalizedMetric_inner_eq_sum g k x e he]
  simp only [curryLeft_apply_apply]
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hk : (k + 1 : ℝ) ≠ 0 := by positivity
  field_simp
  simp only [Finset.mem_univ, ↓reduceIte]
  rfl

omit [Fintype ι] in
/-- The metric Clifford identity, including the off-diagonal cross pairings. -/
theorem normalizedMetric_covectorWedge_curryLeft [Finite ι] (g : SmoothRiemannianMetric I M)
    (k : ℕ) (x : M) (e : Module.Basis ι ℝ (TangentSpace I x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (i j : ι) (a b : TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    (normalizedMetric g (k + 2)).inner x
        (covectorWedge (g.inner x (e i)) a) (covectorWedge (g.inner x (e j)) b) +
      (normalizedMetric g k).inner x (a.curryLeft (e j)) (b.curryLeft (e i)) =
        (if i = j then 1 else 0) * (normalizedMetric g (k + 1)).inner x a b := by
  rw [normalizedMetric_inner_covectorWedge_frame g (k + 1) x e he]
  have h := normalizedMetric_inner_covectorWedge_frame g k x e he j
    (b.curryLeft (e i)) a
  rw [(normalizedMetric g k).symm x (b.curryLeft (e i)) (a.curryLeft (e j)),
    (normalizedMetric g (k + 1)).symm x
      (covectorWedge (g.inner x (e j)) (b.curryLeft (e i))) a] at h
  rw [← h, ← map_add, curryLeft_covectorWedge_add, map_smul, smul_eq_mul, he]
  congr 1
  exact if_congr eq_comm rfl rfl


/-- All positive degrees: creation/contraction energy equals derivative energy plus mixed terms. -/
theorem normalizedMetric_frame_energy (g : SmoothRiemannianMetric I M)
    (k : ℕ) (x : M) (e : Module.Basis ι ℝ (TangentSpace I x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (A : ι → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    (normalizedMetric g (k + 2)).inner x
        (∑ i, covectorWedge (g.inner x (e i)) (A i))
        (∑ i, covectorWedge (g.inner x (e i)) (A i)) +
      (normalizedMetric g k).inner x (∑ i, (A i).curryLeft (e i))
        (∑ i, (A i).curryLeft (e i)) =
      ∑ i, (normalizedMetric g (k + 1)).inner x (A i) (A i) +
        ∑ i, ∑ j, ((normalizedMetric g k).inner x
            ((A i).curryLeft (e i)) ((A j).curryLeft (e j)) -
          (normalizedMetric g k).inner x ((A i).curryLeft (e j)) ((A j).curryLeft (e i))) := by
  have hw (i j : ι) : (normalizedMetric g (k + 2)).inner x
      (covectorWedge (g.inner x (e i)) (A i))
      (covectorWedge (g.inner x (e j)) (A j)) =
        (if i = j then 1 else 0) * (normalizedMetric g (k + 1)).inner x (A i) (A j) -
          (normalizedMetric g k).inner x ((A i).curryLeft (e j)) ((A j).curryLeft (e i)) := by
    linarith [normalizedMetric_covectorWedge_curryLeft g k x e he i j (A i) (A j)]
  have hs (l : ℕ) (B : ι → TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ) :
      (normalizedMetric g l).inner x (∑ i, B i) (∑ i, B i) =
        ∑ i, ∑ j, (normalizedMetric g l).inner x (B i) (B j) := by
    rw [_root_.map_sum ((normalizedMetric g l).inner x) B]
    simp only [_root_.sum_apply, _root_.map_sum]
    exact Finset.sum_comm
  rw [hs, hs]
  simp only [hw, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring


/-- The degree-zero frame energy identity, with no negative-degree convention. -/
theorem normalizedMetric_frame_energy_zero (g : SmoothRiemannianMetric I M)
    (x : M) (e : Module.Basis ι ℝ (TangentSpace I x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (A : ι → TangentSpace I x [⋀^Fin 0]→L[ℝ] ℝ) :
    (normalizedMetric g 1).inner x
        (∑ i, covectorWedge (g.inner x (e i)) (A i))
        (∑ i, covectorWedge (g.inner x (e i)) (A i)) =
      ∑ i, (normalizedMetric g 0).inner x (A i) (A i) := by
  rw [_root_.map_sum ((normalizedMetric g 1).inner x)]
  simp only [_root_.sum_apply, _root_.map_sum]
  simp_rw [normalizedMetric_inner_covectorWedge_frame g 0 x e he,
    curryLeft_covectorWedge_zero, map_smul, smul_eq_mul, he]
  simp

end DifferentialGeometry.DifferentialForm
