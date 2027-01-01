/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.Holder.ChartLimit
import DifferentialGeometry.Analysis.Calculus.Inverse.MatrixSmoothness

/-! # Differentiating the inverse of the limiting metric field -/

noncomputable section
open Set Filter Metric Manifold
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.HarmonicRadius
open Tensor.Coordinates

variable {n : ℕ}
local notation "E" => Coordinates n
local notation "I" => ModelIndex n

open scoped Matrix.Norms.Elementwise in
theorem contDiffOn_matrixInverse_entry {q : ℕ∞ω} {U : Set E} {Q : E → Matrix I I ℝ}
    (hQ : ∀ i j, ContDiffOn ℝ q (fun x => Q x i j) U) (hd : ∀ x ∈ U, (Q x).det ≠ 0) (i j : I) :
    ContDiffOn ℝ q (fun x => (Q x)⁻¹ i j) U := by
  classical
  have hdet {P : E → Matrix I I ℝ} (hP : ∀ a b, ContDiffOn ℝ q (fun x => P x a b) U) :
      ContDiffOn ℝ q (fun x => (P x).det) U :=
    (Matrix.contDiff_det (𝕜 := ℝ) (n := q)).comp_contDiffOn
      (contDiffOn_pi.mpr fun a => contDiffOn_pi.mpr (hP a))
  have hadj : ContDiffOn ℝ q (fun x => (Q x).adjugate i j) U := by
    simp_rw [Matrix.adjugate_apply]
    apply hdet
    intro a b
    by_cases ha : a = j
    · subst a
      simp only [Matrix.updateRow_self]
      exact contDiffOn_const
    · simp only [Matrix.updateRow_ne ha]
      exact hQ a b
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  exact ((hdet hQ).inv hd).mul hadj

theorem partialDeriv_inverse_entries {U : Set E} (hU : IsOpen U) {Q A : MatrixField n}
    (hQ : ∀ i j, DifferentiableOn ℝ (Q i j) U) (hA : ∀ i j, DifferentiableOn ℝ (A i j) U)
    (hId : ∀ x ∈ U, let P : Matrix I I ℝ := fun i j => Q i j x
      let B : Matrix I I ℝ := fun i j => A i j x
      P * B = 1 ∧ B * P = 1) {x : E} (hx : x ∈ U) (k i j : I) :
    partialDeriv k (A i j) x = -(∑ a, ∑ b, A i a x * partialDeriv k (Q a b) x * A b j x) := by
  let P : Matrix I I ℝ := fun i j => Q i j x
  let B : Matrix I I ℝ := fun i j => A i j x
  let D : Matrix I I ℝ := fun i j => partialDeriv k (Q i j) x
  let F : Matrix I I ℝ := fun i j => partialDeriv k (A i j) x
  have hsum a b : EqOn (fun y => ∑ l, Q a l y * A l b y) (fun _ => (1 : Matrix I I ℝ) a b) U :=
    fun y hy => congrArg (fun M : Matrix I I ℝ => M a b) (hId y hy).1
  have hd : D * B + P * F = 0 := by
    ext a b
    have hzero := ((hsum a b).eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq (𝕜 := ℝ)
    rw [fderiv_fun_const] at hzero
    have hderiv := congrArg (fun p : E →L[ℝ] ℝ => p (modelBasis n k)) hzero
    rw [fderiv_fun_sum (A := fun l y => Q a l y * A l b y) (fun l _ =>
      ((hQ a l).differentiableAt (hU.mem_nhds hx)).mul
        ((hA l b).differentiableAt (hU.mem_nhds hx)))] at hderiv
    simp only [sum_apply] at hderiv
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, ← Finset.sum_add_distrib]
    apply Eq.trans _ hderiv
    refine Finset.sum_congr rfl fun l _ => ?_
    have h := partialDeriv_mul ((hQ a l).differentiableAt (hU.mem_nhds hx))
      ((hA l b).differentiableAt (hU.mem_nhds hx)) (i := k)
    change D a l * B l b + P a l * F l b = partialDeriv k (fun z => Q a l z * A l b z) x
    rw [h]
  have hF : F = -(B * (D * B)) := by
    have hh := congrArg (B * ·) hd
    rw [Matrix.mul_add, ← Matrix.mul_assoc B P F, show B * P = 1 from (hId x hx).2,
      Matrix.one_mul, Matrix.mul_zero] at hh
    exact eq_neg_of_add_eq_zero_right hh
  have hh := congrArg (fun W : Matrix I I ℝ => W i j) hF
  change F i j = -((B * (D * B)) i j) at hh
  rw [Matrix.mul_apply] at hh
  simp_rw [Matrix.mul_apply] at hh
  simpa only [Finset.mul_sum, mul_assoc, F, B, D] using hh

variable {r m L : ℝ} {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace (Coordinates n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} {o : ∀ i, M i}
    {φ : ∀ i, OpenPartialHomeomorph (Coordinates n) (M i)}
    {h : ∀ i, IsEllipticChart (g i) m L (o i) r (φ i)}
    {σ : ℕ → ℕ} {G : C(coordinateBall n r, MetricCoefficients n)}

theorem IsSobolevChartLimit.inverse_convergence (H : IsSobolevChartLimit h σ G)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ ball 0 r) (l t : I) :
    TendstoUniformlyOn (fun i => parameterScalar ((h (σ i)).chart.inverseEntry l t))
      (limitInverseEntry G l t) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := chartEntries_uniformCauchyOn h H.locallyUniform hK hKU (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with i hi x hx
  have hpt := (tendsto_chartEntries_at h H.locallyUniform (hKU hx) l t).2
  apply lt_of_le_of_lt _ (half_lt_self hε)
  rw [Real.dist_eq]
  apply le_of_tendsto (hpt.sub_const _).abs
  filter_upwards [eventually_ge_atTop N] with s hs using (hN s hs i hi x hx l t).2

theorem IsSobolevChartLimit.matrix_mul_inv (H : IsSobolevChartLimit h σ G) {x : E}
    (hx : x ∈ ball 0 r) : limitMatrix G x * (limitMatrix G x)⁻¹ = 1 := by
  ext i j
  let z : coordinateBall n r := ⟨x, hx⟩
  have hpt a b := tendsto_chartEntries_at h H.locallyUniform hx a b
  have hsum := tendsto_finsetSum Finset.univ fun k _ => (hpt i k).1.mul (hpt k j).2
  apply tendsto_nhds_unique hsum
  apply (tendsto_congr' (Eventually.of_forall fun s => ?_)).mpr tendsto_const_nhds
  change ∑ k, parameterScalar _ (z : E) * parameterScalar _ (z : E) = _
  simp only [parameterScalar_apply]
  exact congrArg (fun W : Matrix I I ℝ => W i j) (((h (σ s)).chart.entries_inverse z).1)

theorem IsHolderChartLimit.contDiff_inverse (H : IsHolderChartLimit h σ G) (i j : I) :
    ContDiffOn ℝ 1 (limitInverseEntry G i j) (ball 0 r) :=
  contDiffOn_matrixInverse_entry (Q := limitMatrix G) H.contDiff
    (fun _ hx => Matrix.det_ne_zero_of_right_inverse (H.matrix_mul_inv hx)) i j

end DifferentialGeometry.HarmonicRadius
