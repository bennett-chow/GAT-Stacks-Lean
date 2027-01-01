/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.RiemannianAsymptoticLipschitz
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.GradientEnergyMeasurability
import Mathlib.Topology.PartitionOfUnity

/-! Quantitative finite-partition gluing for local recovery functions. The actual
Riemannian gradient is bounded by the weighted local Lipschitz constants, plus
the scalar error times the sum of the partition constants. The reference
function may be a measurable pullback; its support lies in the interior of the
set where the partition sums to one. No varying-space energy convergence is
assumed or concluded here. -/

noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped NNReal ENNReal Manifold ContDiff Topology
namespace RicciFlow.Analysis.Estimates
open DifferentialGeometry Geometry.Operator Geometry.Riemannian Integral.Measure
open Analysis.Sobolev.IntrinsicLp Analysis.Sobolev.Chart
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [SigmaCompactSpace M] in
private theorem partition_derivative_cancel
    {ι : Type*} [Fintype ι] {S : Set M} (ρ : PartitionOfUnity ι M S)
    {f : M → ℝ} (hf : Function.support f ⊆ interior S) (x : M)
    (hρ : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℝ) (ρ i) x) (v : TangentSpace I x) :
    f x * (∑ i, (show ℝ from mfderiv I 𝓘(ℝ, ℝ) (ρ i) x v)) = 0 := by
  classical
  by_cases hx : f x = 0
  · rw [hx, zero_mul]
  · have heq : (fun y => ∑ i, ρ i y) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [isOpen_interior.mem_nhds (hf hx)] with y hy
      simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (interior_subset hy)
    have hd := HasMFDerivAt.sum (t := Finset.univ) (fun i _ => (hρ i).hasMFDerivAt)
    have he : (∑ i, (show TangentSpace I x →L[ℝ] ℝ from mfderiv I 𝓘(ℝ, ℝ) (ρ i) x)) = 0 := by
      rw [← hd.mfderiv]
      rw [show (∑ i, (ρ i : M → ℝ)) = (fun y => ∑ i, ρ i y) by ext y; simp]
      rw [heq.mfderiv_eq, mfderiv_const, ContinuousLinearMap.comp_zero]
      rfl
    have hev := congrArg (fun A : TangentSpace I x →L[ℝ] ℝ => A v) he
    have hs := _root_.sum_apply Finset.univ
      (fun i => (show TangentSpace I x →L[ℝ] ℝ from mfderiv I 𝓘(ℝ, ℝ) (ρ i) x)) v
    have hz : (∑ i, (show ℝ from mfderiv I 𝓘(ℝ, ℝ) (ρ i) x v)) = 0 :=
      hs.symm.trans hev
    exact mul_eq_zero_of_right (f x) hz

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [SigmaCompactSpace M] in
private theorem finite_partition_mul_derivative
    {ι : Type*} [Fintype ι] {S : Set M} (ρ : PartitionOfUnity ι M S)
    {F : ι → M → ℝ} (x : M)
    (hρ : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℝ) (ρ i) x)
    (hF : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℝ) (F i) x) :
    mfderiv I 𝓘(ℝ, ℝ) (fun y => ∑ i, ρ i y * F i y) x =
      ∑ i, (ρ i x • (show TangentSpace I x →L[ℝ] ℝ from mfderiv I 𝓘(ℝ, ℝ) (F i) x) +
        F i x • (show TangentSpace I x →L[ℝ] ℝ from mfderiv I 𝓘(ℝ, ℝ) (ρ i) x)) := by
  classical
  have hd (i : ι) := (hρ i).hasMFDerivAt.mul (hF i).hasMFDerivAt
  have hsum := (HasMFDerivAt.sum (t := Finset.univ) (fun i _ => hd i)).mfderiv
  rw [show (∑ i, (ρ i : M → ℝ) * F i) = (fun y => ∑ i, ρ i y * F i y) by
    ext y; simp] at hsum
  exact hsum

omit [SigmaCompactSpace M] in
private theorem finite_partition_scalar_error
    {ι : Type*} [Fintype ι] {S : Set M} (ρ : PartitionOfUnity ι M S)
    {F : ι → M → ℝ} {f : M → ℝ} (hf : Function.support f ⊆ S)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (herr : ∀ i x, x ∈ tsupport (ρ i) → |F i x - f x| ≤ δ) (x : M) :
    |(∑ i, ρ i x * F i x) - f x| ≤ δ := by
  classical
  have he : (∑ i, ρ i x * F i x) - f x = ∑ i, ρ i x * (F i x - f x) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    by_cases hx : f x = 0
    · simp only [hx, mul_zero, sub_zero]
    · have hs : ∑ i, ρ i x = 1 := by
        simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (hf hx)
      rw [hs, one_mul]
  rw [he]
  calc
    _ ≤ ∑ i, |ρ i x * (F i x - f x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ρ i x * δ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (ρ.nonneg i x)]
      by_cases hx : x ∈ tsupport (ρ i)
      · exact mul_le_mul_of_nonneg_left (herr i x hx) (ρ.nonneg i x)
      · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]
    _ = (∑ i, ρ i x) * δ := (Finset.sum_mul _ _ _).symm
    _ ≤ δ := by
      have hs : ∑ i, ρ i x ≤ 1 := by
        simpa only [finsum_eq_sum_of_fintype] using ρ.sum_le_one x
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hs hδ

/-- Finite Lipschitz partitions preserve a uniform scalar approximation and
retain the weighted local gradient bounds. The reference function need not be continuous. -/
theorem lipschitz_partition_scalar_gradient_bounds
    {ι : Type*} [Fintype ι] (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    {S : Set M} (ρ : PartitionOfUnity ι M S) (C L : ι → ℝ≥0)
    (hρ : ∀ i, LipschitzWith (C i) (ρ i)) {F : ι → M → ℝ}
    (hF : ∀ i, LipschitzWith (L i) (F i)) {f : M → ℝ}
    (hf : Function.support f ⊆ interior S) {δ : ℝ} (hδ : 0 ≤ δ)
    (herr : ∀ i x, x ∈ tsupport (ρ i) → |F i x - f x| ≤ δ) :
    (∀ x, |(∑ i, ρ i x * F i x) - f x| ≤ δ) ∧
      ∀ᵐ x ∂riemannianVolumeMeasure I M g,
        normGradSqFun g (fun y => ∑ i, ρ i y * F i y) x ≤
          ((∑ i, ρ i x * (L i : ℝ)) + δ * ∑ i, (C i : ℝ)) ^ 2 := by
  classical
  refine ⟨finite_partition_scalar_error ρ (hf.trans interior_subset) hδ herr, ?_⟩
  have hρi (i : ι) : ∀ x y, edist (ρ i x) (ρ i y) ≤
      (C i : ℝ≥0∞) * riemannianEDistOf g x y := by
    intro x y
    simpa only [← hmetric] using hρ i x y
  have hFi (i : ι) : ∀ x y, edist (F i x) (F i y) ≤
      (L i : ℝ≥0∞) * riemannianEDistOf g x y := by
    intro x y
    simpa only [← hmetric] using hF i x y
  have hρae := ae_all_iff.mpr (fun i => ae_mdiff_of_lip g (hρi i))
  have hFae := ae_all_iff.mpr (fun i => ae_mdiff_of_lip g (hFi i))
  filter_upwards [hρae, hFae] with x hρx hFx
  let B : ℝ := (∑ i, ρ i x * (L i : ℝ)) + δ * ∑ i, (C i : ℝ)
  have hbound (v : TangentSpace I x) :
      |(show ℝ from mfderiv I 𝓘(ℝ, ℝ) (fun y => ∑ i, ρ i y * F i y) x v)| ≤
        B * Real.sqrt (g.inner x v v) := by
    let dF (i : ι) : ℝ := mfderiv I 𝓘(ℝ, ℝ) (F i) x v
    let dρ (i : ι) : ℝ := mfderiv I 𝓘(ℝ, ℝ) (ρ i) x v
    let r := Real.sqrt (g.inner x v v)
    have hr : 0 ≤ r := Real.sqrt_nonneg _
    let ev : (TangentSpace I x →L[ℝ] ℝ) →+ ℝ :=
      { toFun := fun A => A v
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hd : (show ℝ from mfderiv I 𝓘(ℝ, ℝ) (fun y => ∑ i, ρ i y * F i y) x v) =
        ∑ i, (ρ i x * dF i + F i x * dρ i) := by
      have he := congrArg ev (finite_partition_mul_derivative ρ x hρx hFx)
      rw [map_sum] at he
      exact he
    have hcancel : f x * ∑ i, dρ i = 0 := partition_derivative_cancel ρ hf x hρx v
    have heq : (∑ i, (ρ i x * dF i + F i x * dρ i)) =
        ∑ i, (ρ i x * dF i + (F i x - f x) * dρ i) := by
      calc
        _ = (∑ i, (ρ i x * dF i + (F i x - f x) * dρ i)) + f x * ∑ i, dρ i := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = _ := by rw [hcancel, add_zero]
    have hdF (i : ι) : |dF i| ≤ (L i : ℝ) * r := by
      rw [show dF i = g.inner x (gradFun g (F i) x) v from (inner_gradFun g _ _ _).symm]
      exact (abs_inner_le_sqrt_mul_sqrt g x (gradFun g (F i) x) v).trans
        (mul_le_mul_of_nonneg_right (grad_norm_le_lip_all g (hFi i) (x := x)) hr)
    have hdρ (i : ι) : |dρ i| ≤ (C i : ℝ) * r := by
      rw [show dρ i = g.inner x (gradFun g (ρ i) x) v from (inner_gradFun g _ _ _).symm]
      exact (abs_inner_le_sqrt_mul_sqrt g x (gradFun g (ρ i) x) v).trans
        (mul_le_mul_of_nonneg_right (grad_norm_le_lip_all g (hρi i) (x := x)) hr)
    have hi (i : ι) : |ρ i x * dF i + (F i x - f x) * dρ i| ≤
        ρ i x * ((L i : ℝ) * r) + δ * ((C i : ℝ) * r) := by
      by_cases hx : x ∈ tsupport (ρ i)
      · calc
          _ ≤ |ρ i x * dF i| + |(F i x - f x) * dρ i| := abs_add_le _ _
          _ = ρ i x * |dF i| + |F i x - f x| * |dρ i| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (ρ.nonneg i x)]
          _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hdF i) (ρ.nonneg i x))
            (mul_le_mul (herr i x hx) (hdρ i) (abs_nonneg _) hδ)
      · have hz := image_eq_zero_of_notMem_tsupport hx
        have heρ : (ρ i : M → ℝ) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
          notMem_tsupport_iff_eventuallyEq.mp hx
        have hz' : dρ i = 0 := by
          dsimp only [dρ]
          rw [heρ.mfderiv_eq, mfderiv_const]
          rfl
        simp only [hz, hz', mul_zero, zero_mul, add_zero, abs_zero, zero_add]
        positivity
    rw [hd, heq]
    calc
      _ ≤ ∑ i, |ρ i x * dF i + (F i x - f x) * dρ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, (ρ i x * ((L i : ℝ) * r) + δ * ((C i : ℝ) * r)) :=
        Finset.sum_le_sum fun i _ => hi i
      _ = B * r := by
        dsimp only [B]
        simp only [← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        ring
  let U := fun y => ∑ i, ρ i y * F i y
  have h := hbound (gradFun g U x)
  rw [← inner_gradFun] at h
  change |normGradSqFun g U x| ≤ B * Real.sqrt (normGradSqFun g U x) at h
  rw [abs_of_nonneg (normGradSqFun_nonneg g U x)] at h
  have he := Real.sq_sqrt (normGradSqFun_nonneg g U x)
  have hs := sq_nonneg (Real.sqrt (normGradSqFun g U x) - B)
  change normGradSqFun g U x ≤ B ^ 2
  nlinarith only [h, he, hs]

end RicciFlow.Analysis.Estimates
