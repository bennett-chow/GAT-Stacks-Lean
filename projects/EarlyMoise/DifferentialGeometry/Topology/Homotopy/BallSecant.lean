import Mathlib.Analysis.Normed.Module.Ball.Action
import Mathlib.Topology.Homotopy.Basic

open Metric
open scoped unitInterval

namespace DifferentialGeometry.Topology

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [AddGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F] {r : ℝ}

private def ballSecantSource : C(I × sphere (0 : E) r, closedBall (0 : E) r) :=
  ⟨fun q => ⟨-(q.1 : ℝ) • q.2.val, by
    apply mem_closedBall_zero_iff.mpr
    rw [norm_smul, norm_neg, Real.norm_of_nonneg q.1.property.1]
    exact (mul_le_mul_of_nonneg_right q.1.property.2 (norm_nonneg _)).trans_eq
      (by rw [one_mul, mem_sphere_zero_iff_norm.mp q.2.property])⟩,
    by fun_prop⟩

def ballSecantFamily (f : C(closedBall (0 : E) r, F)) : C(I × sphere (0 : E) r, F) :=
  ⟨fun q => f ⟨q.2.val, sphere_subset_closedBall q.2.property⟩ -
    f (ballSecantSource q), by fun_prop⟩

@[simp]
theorem ballSecantFamily_zero (f : C(closedBall (0 : E) r, F)) (hr : 0 ≤ r)
    (x : sphere (0 : E) r) :
    ballSecantFamily f (0, x) =
      f ⟨x.val, sphere_subset_closedBall x.property⟩ - f ⟨0, mem_closedBall_self hr⟩ := by
  simp [ballSecantFamily, ballSecantSource]

@[simp]
theorem ballSecantFamily_one (f : C(closedBall (0 : E) r, F)) (x : sphere (0 : E) r) :
    ballSecantFamily f (1, x) =
      f ⟨x.val, sphere_subset_closedBall x.property⟩ -
        f ⟨(-x).val, sphere_subset_closedBall (-x).property⟩ := by
  simp [ballSecantFamily, ballSecantSource]

theorem ballSecantFamily_one_neg (f : C(closedBall (0 : E) r, F)) (x : sphere (0 : E) r) :
    ballSecantFamily f (1, -x) = -ballSecantFamily f (1, x) := by
  simp [ballSecantFamily_one, neg_sub]

theorem ballSecantFamily_ne_zero (f : C(closedBall (0 : E) r, F))
    (hf : Function.Injective f) (hr : 0 < r) (q : I × sphere (0 : E) r) :
    ballSecantFamily f q ≠ 0 := by
  intro h
  have he : q.2.val = -(q.1 : ℝ) • q.2.val :=
    congrArg Subtype.val (hf (sub_eq_zero.mp h))
  have hzero : (1 + (q.1 : ℝ)) • q.2.val = 0 := by
    calc
      (1 + (q.1 : ℝ)) • q.2.val = q.2.val + (q.1 : ℝ) • q.2.val := by
        rw [add_smul, one_smul]
      _ = -(q.1 : ℝ) • q.2.val + (q.1 : ℝ) • q.2.val :=
        congrArg (fun y => y + (q.1 : ℝ) • q.2.val) he
      _ = 0 := by rw [neg_smul, neg_add_cancel]
  have hscalar : (1 + (q.1 : ℝ)) ≠ 0 := ne_of_gt (by linarith [q.1.property.1])
  have hx : q.2.val = 0 := (smul_eq_zero.mp hzero).resolve_left hscalar
  have hnorm := mem_sphere_zero_iff_norm.mp q.2.property
  rw [hx, norm_zero] at hnorm
  exact hr.ne' hnorm.symm

def ballSecantHomotopy (f : C(closedBall (0 : E) r, F))
    (hf : Function.Injective f) (hr : 0 < r) : C(I × sphere (0 : E) r, ({0}ᶜ : Set F)) :=
  ⟨fun q => ⟨ballSecantFamily f q, ballSecantFamily_ne_zero f hf hr q⟩, by fun_prop⟩

@[simp]
theorem ballSecantHomotopy_apply (f : C(closedBall (0 : E) r, F))
    (hf : Function.Injective f) (hr : 0 < r) (q : I × sphere (0 : E) r) :
    (ballSecantHomotopy f hf hr q : F) = ballSecantFamily f q := rfl

end DifferentialGeometry.Topology
