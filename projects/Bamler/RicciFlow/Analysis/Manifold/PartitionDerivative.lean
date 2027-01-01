/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! # Derivative control for locally finite smooth partitions

Center local approximation errors by cancellation of partition derivatives.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff BigOperators NNReal

namespace SmoothPartitionOfUnity

variable {ι E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- Center local approximation errors using cancellation of partition derivatives. -/
theorem mfderiv_finsum_mul_eq_centered {s : Set M}
    (ρ : SmoothPartitionOfUnity ι I M s) {F : ι → M → ℝ} {x : M}
    (hx : x ∈ interior s)
    (hF : ∀ i, x ∈ tsupport (ρ i) → MDifferentiableAt I 𝓘(ℝ) (F i) x)
    (c : ℝ) (v : TangentSpace I x) :
    (show ℝ from mfderiv I 𝓘(ℝ) (fun y => ∑ᶠ i, ρ i y * F i y) x v) =
      ∑ i ∈ ρ.fintsupport x,
        (ρ i x * (show ℝ from mfderiv I 𝓘(ℝ) (F i) x v) +
          (F i x - c) * (show ℝ from mfderiv I 𝓘(ℝ) (ρ i) x v)) := by
  classical
  let t := ρ.fintsupport x
  have heq : (fun y => ∑ᶠ i, ρ i y * F i y) =ᶠ[𝓝 x]
      fun y => ∑ i ∈ t, ρ i y * F i y := by
    filter_upwards [ρ.eventually_fintsupport_subset x] with y hy
    apply finsum_eq_sum_of_support_subset
    intro i hi
    apply hy
    apply (ρ.mem_fintsupport_iff y i).2
    apply subset_tsupport (ρ i)
    intro hz
    exact hi (by change ρ i y * F i y = 0; rw [hz, zero_mul])
  have hone : (fun y => ∑ i ∈ t, ρ i y) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [ρ.eventually_finsupport_subset x, mem_interior_iff_mem_nhds.mp hx]
      with y hy hys
    exact ρ.sum_finsupport' y hys hy
  have hdρ := HasMFDerivAt.sum (t := t)
    (fun i _ => ((ρ i).contMDiff.mdifferentiable (by simp) x).hasMFDerivAt)
  have hzero : (∑ i ∈ t,
      (show TangentSpace I x →L[ℝ] ℝ from mfderiv I 𝓘(ℝ) (ρ i) x)) = 0 := by
    rw [← hdρ.mfderiv]
    rw [show (∑ i ∈ t, (ρ i : M → ℝ)) = (fun y => ∑ i ∈ t, ρ i y) by
      ext y; simp]
    rw [hone.mfderiv_eq, mfderiv_const, ContinuousLinearMap.comp_zero]
    rfl
  have hz : (∑ i ∈ t, (show ℝ from mfderiv I 𝓘(ℝ) (ρ i) x v)) = 0 := by
    have hh := congrArg (fun D : TangentSpace I x →L[ℝ] ℝ => D v) hzero
    change (∑ i ∈ t,
      (show TangentSpace I x →L[ℝ] ℝ from mfderiv I 𝓘(ℝ) (ρ i) x)) v = 0 at hh
    rw [_root_.sum_apply] at hh
    exact hh
  have hd (i : ι) (hi : i ∈ t) :=
    ((ρ i).contMDiff.mdifferentiable (by simp) x).hasMFDerivAt.mul
      (hF i ((ρ.mem_fintsupport_iff x i).1 hi)).hasMFDerivAt
  have hsum := (HasMFDerivAt.sum (t := t) hd).mfderiv
  rw [show (∑ i ∈ t, (ρ i : M → ℝ) * F i) =
      (fun y => ∑ i ∈ t, ρ i y * F i y) by ext y; simp] at hsum
  rw [heq.mfderiv_eq, hsum]
  change (∑ i ∈ t,
      (ρ i x • (show TangentSpace I x →L[ℝ] ℝ from mfderiv I 𝓘(ℝ) (F i) x) +
        F i x • (show TangentSpace I x →L[ℝ] ℝ from mfderiv I 𝓘(ℝ) (ρ i) x))) v = _
  simp only [_root_.sum_apply, _root_.add_apply]
  calc
    _ = (∑ i ∈ t, (ρ i x * (show ℝ from mfderiv I 𝓘(ℝ) (F i) x v) +
        (F i x - c) * (show ℝ from mfderiv I 𝓘(ℝ) (ρ i) x v))) +
        c * ∑ i ∈ t, (show ℝ from mfderiv I 𝓘(ℝ) (ρ i) x v) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      change ρ i x * (show ℝ from mfderiv I 𝓘(ℝ) (F i) x v) +
        F i x * (show ℝ from mfderiv I 𝓘(ℝ) (ρ i) x v) = _
      ring
    _ = _ := by rw [hz, mul_zero, add_zero]

/-- A locally finite smooth gluing preserves derivative bounds with summed local errors. -/
theorem abs_mfderiv_finsum_mul_le {s : Set M}
    (ρ : SmoothPartitionOfUnity ι I M s) {F : ι → M → ℝ} {x : M}
    (hx : x ∈ interior s)
    (hF : ∀ i, x ∈ tsupport (ρ i) → MDifferentiableAt I 𝓘(ℝ) (F i) x)
    (c : ℝ) (v : TangentSpace I x) (A : ℝ) (δ C : ι → ℝ≥0)
    (hC : ∀ i, x ∈ tsupport (ρ i) →
      |(show ℝ from mfderiv I 𝓘(ℝ) (ρ i) x v)| ≤ C i)
    (herr : ∀ i, x ∈ tsupport (ρ i) → |F i x - c| ≤ δ i)
    (hbound : ∀ i, x ∈ tsupport (ρ i) →
      |(show ℝ from mfderiv I 𝓘(ℝ) (F i) x v)| ≤ A) :
    |(show ℝ from mfderiv I 𝓘(ℝ) (fun y => ∑ᶠ i, ρ i y * F i y) x v)| ≤
      A + ∑ i ∈ ρ.fintsupport x, (δ i : ℝ) * C i := by
  classical
  rw [ρ.mfderiv_finsum_mul_eq_centered hx hF c v]
  have hi (i : ι) (hi : i ∈ ρ.fintsupport x) := (ρ.mem_fintsupport_iff x i).1 hi
  calc
    _ ≤ ∑ i ∈ ρ.fintsupport x,
        |ρ i x * (show ℝ from mfderiv I 𝓘(ℝ) (F i) x v) +
          (F i x - c) * (show ℝ from mfderiv I 𝓘(ℝ) (ρ i) x v)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ ρ.fintsupport x, (ρ i x * A + (δ i : ℝ) * C i) := by
      apply Finset.sum_le_sum
      intro i hit
      calc
        _ ≤ |ρ i x * (show ℝ from mfderiv I 𝓘(ℝ) (F i) x v)| +
            |(F i x - c) * (show ℝ from mfderiv I 𝓘(ℝ) (ρ i) x v)| := abs_add_le _ _
        _ = ρ i x * |(show ℝ from mfderiv I 𝓘(ℝ) (F i) x v)| +
            |F i x - c| * |(show ℝ from mfderiv I 𝓘(ℝ) (ρ i) x v)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (ρ.nonneg i x)]
        _ ≤ _ := add_le_add
          (mul_le_mul_of_nonneg_left (hbound i (hi i hit)) (ρ.nonneg i x))
          (mul_le_mul (herr i (hi i hit)) (hC i (hi i hit)) (abs_nonneg _) (δ i).coe_nonneg)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul,
        ρ.sum_finsupport' x (interior_subset hx) (ρ.finsupport_subset_fintsupport x), one_mul]

end SmoothPartitionOfUnity
