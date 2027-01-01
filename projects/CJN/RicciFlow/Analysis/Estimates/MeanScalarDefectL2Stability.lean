/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.MeanScalarDefectStability
import RicciFlow.MeasureTheory.Integral.ScalarL2Approximation

/-! Actual L2 stability of the quarter-mean squared-distance-defect normalization.
The exact error is the centered scalar squared error plus one sixteenth of the
squared Dirichlet-energy error. All integrals use the same observation measure. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ProbabilityTheory
namespace RicciFlow.Analysis.Estimates
open DifferentialGeometry Geometry.Operator
open RicciFlow.Analysis.Integration RicciFlow.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]

omit [I.Boundaryless] [T2Space M] [BorelSpace M] in
/-- The exact L2 error of quarter-mean normalization consists of the centered
scalar error and one sixteenth of the squared Dirichlet-energy error. -/
theorem integral_sq_meanSquaredDistanceDefect_normalization_sub_eq
    (g : SmoothRiemannianMetric I M) {μ : Measure M} [IsProbabilityMeasure μ]
    {f h : M → ℝ} (hf : MemLp f 2 μ) (hh : MemLp h 2 μ)
    (hfi : Integrable (normGradSqFun g f) μ) (hhi : Integrable (normGradSqFun g h) μ) :
    (∫ x, ((h x + (∫ y, squaredDistanceDefect g h y ∂μ) / 4) -
      (f x + (∫ y, squaredDistanceDefect g f y ∂μ) / 4)) ^ 2 ∂μ) =
      (∫ x, (h x - f x) ^ 2 ∂μ) - (∫ x, h x - f x ∂μ) ^ 2 +
        ((∫ x, normGradSqFun g h x ∂μ) - ∫ x, normGradSqFun g f x ∂μ) ^ 2 / 16 := by
  have hfs : Integrable f μ := hf.integrable (by norm_num)
  have hhs : Integrable h μ := hh.integrable (by norm_num)
  have hmeanf : (∫ x, squaredDistanceDefect g f x ∂μ) =
      (∫ x, normGradSqFun g f x ∂μ) - 4 * ∫ x, f x ∂μ := by
    unfold squaredDistanceDefect
    rw [integral_sub hfi (hfs.const_mul 4), integral_const_mul]
  have hmeanh : (∫ x, squaredDistanceDefect g h x ∂μ) =
      (∫ x, normGradSqFun g h x ∂μ) - 4 * ∫ x, h x ∂μ := by
    unfold squaredDistanceDefect
    rw [integral_sub hhi (hhs.const_mul 4), integral_const_mul]
  let w := fun x => h x - f x
  let c := ((∫ x, normGradSqFun g h x ∂μ) - ∫ x, normGradSqFun g f x ∂μ) / 4 -
    ∫ x, w x ∂μ
  have hw2 : MemLp w 2 μ := hh.sub hf
  have hws : Integrable w μ := hhs.sub hfs
  have heq : (fun x => ((h x + (∫ y, squaredDistanceDefect g h y ∂μ) / 4) -
      (f x + (∫ y, squaredDistanceDefect g f y ∂μ) / 4)) ^ 2) =
      fun x => w x ^ 2 + (2 * c) * w x + c ^ 2 := by
    funext x
    rw [hmeanh, hmeanf]
    dsimp only [w, c]
    rw [integral_sub hhs hfs]
    ring
  have hsum : Integrable (fun x => w x ^ 2 + (2 * c) * w x) μ :=
    hw2.integrable_sq.add (hws.const_mul (2 * c))
  rw [heq]
  rw [integral_add hsum (integrable_const (c ^ 2)),
    integral_add hw2.integrable_sq (hws.const_mul (2 * c)), integral_const_mul,
    integral_const, probReal_univ, one_smul]
  dsimp only [c, w]
  ring

/-- Scalar L2 error and actual gradient error quantitatively control the L2
error of the quarter-mean normalization on the same finite observation. -/
theorem integral_sq_meanSquaredDistanceDefect_normalization_sub_le
    (g : SmoothRiemannianMetric I M) {μ : Measure M} {U : Set M} (hU : IsOpen U)
    (hU0 : μ U ≠ 0) (hUfin : μ U ≠ ⊤)
    {f h : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U)
    (hf2 : MemLp f 2 (μ.restrict U))
    (hw2 : MemLp (fun x => h x - f x) 2 (μ.restrict U))
    (hfi : IntegrableOn (normGradSqFun g f) U μ)
    (hwi : IntegrableOn (normGradSqFun g (fun y => h y - f y)) U μ)
    {F W S : ℝ} (hF : (∫ x, normGradSqFun g f x ∂μ[|U]) ≤ F)
    (hW : (∫ x, normGradSqFun g (fun y => h y - f y) x ∂μ[|U]) ≤ W)
    (hS : (∫ x, (h x - f x) ^ 2 ∂μ[|U]) ≤ S) :
    (∫ x, ((h x + (∫ y, squaredDistanceDefect g h y ∂μ[|U]) / 4) -
      (f x + (∫ y, squaredDistanceDefect g f y ∂μ[|U]) / 4)) ^ 2 ∂μ[|U]) ≤
        S + (3 * F + 2 * W) * W / 8 := by
  let P := μ[|U]
  let : IsProbabilityMeasure P := ProbabilityTheory.cond_isProbabilityMeasure_of_finite hU0 hUfin
  have hf2c : MemLp f 2 P := hf2.smul_measure (ENNReal.inv_ne_top.mpr hU0)
  have hw2c : MemLp (fun x => h x - f x) 2 P :=
    hw2.smul_measure (ENNReal.inv_ne_top.mpr hU0)
  have hh2c : MemLp h 2 P := by
    convert hw2c.add hf2c using 1
    funext x
    change h x = (h x - f x) + f x
    ring
  have hgi := (average_normGradSq_le_input_add_difference g hU hf hh hfi hwi).1
  have hfic : Integrable (normGradSqFun g f) P := hfi.smul_measure (ENNReal.inv_ne_top.mpr hU0)
  have hhic : Integrable (normGradSqFun g h) P := hgi.smul_measure (ENNReal.inv_ne_top.mpr hU0)
  have hidentity := integral_sq_meanSquaredDistanceDefect_normalization_sub_eq g hf2c hh2c hfic hhic
  have henergy := conditional_normGradSq_energy_difference_sq_le g hU hU0 hf hh hfi hwi hF hW
  change (∫ x, ((h x + (∫ y, squaredDistanceDefect g h y ∂P) / 4) -
    (f x + (∫ y, squaredDistanceDefect g f y ∂P) / 4)) ^ 2 ∂P) ≤ _
  rw [hidentity]
  have hm := sq_nonneg (∫ x, h x - f x ∂P)
  change (∫ x, (h x - f x) ^ 2 ∂P) ≤ S at hS
  change ((∫ x, normGradSqFun g h x ∂P) - ∫ x, normGradSqFun g f x ∂P) ^ 2 ≤ _ at henergy
  linarith only [henergy, hS, hm]

/-- Vanishing scalar and gradient L2 errors preserve the quarter-mean
normalization in L2, also on varying measured observation domains. -/
theorem tendsto_integral_sq_meanSquaredDistanceDefect_normalization_sub_zero
    {ι : Type*} (N : ι → Type*)
    [∀ i, TopologicalSpace (N i)] [∀ i, ChartedSpace H (N i)]
    [∀ i, IsManifold I ∞ (N i)] [∀ i, T2Space (N i)]
    [∀ i, MeasurableSpace (N i)] [∀ i, BorelSpace (N i)]
    (g : ∀ i, SmoothRiemannianMetric I (N i)) (μ : ∀ i, Measure (N i))
    (U : ∀ i, Set (N i)) (hU : ∀ i, IsOpen (U i))
    (hU0 : ∀ i, μ i (U i) ≠ 0) (hUfin : ∀ i, μ i (U i) ≠ ⊤)
    (f h : ∀ i, N i → ℝ)
    (hf : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (f i) (U i))
    (hh : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (h i) (U i))
    (hf2 : ∀ i, MemLp (f i) 2 ((μ i).restrict (U i)))
    (hw2 : ∀ i, MemLp (fun x => h i x - f i x) 2 ((μ i).restrict (U i)))
    (hfi : ∀ i, IntegrableOn (normGradSqFun (g i) (f i)) (U i) (μ i))
    (hwi : ∀ i, IntegrableOn (normGradSqFun (g i) (fun y => h i y - f i y)) (U i) (μ i))
    {F : ℝ} {W S : ι → ℝ}
    (hF : ∀ i, (∫ x, normGradSqFun (g i) (f i) x ∂(μ i)[|U i]) ≤ F)
    (hW : ∀ i, (∫ x, normGradSqFun (g i) (fun y => h i y - f i y) x ∂(μ i)[|U i]) ≤ W i)
    (hS : ∀ i, (∫ x, (h i x - f i x) ^ 2 ∂(μ i)[|U i]) ≤ S i)
    {l : Filter ι} (hWlim : Tendsto W l (𝓝 0)) (hSlim : Tendsto S l (𝓝 0)) :
    Tendsto (fun i => ∫ x,
      ((h i x + (∫ y, squaredDistanceDefect (g i) (h i) y ∂(μ i)[|U i]) / 4) -
        (f i x + (∫ y, squaredDistanceDefect (g i) (f i) y ∂(μ i)[|U i]) / 4)) ^ 2
          ∂(μ i)[|U i]) l (𝓝 0) := by
  have hcoef : Tendsto (fun i => 3 * F + 2 * W i) l (𝓝 (3 * F)) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := 3 * F)).add (hWlim.const_mul 2)
  have hlim : Tendsto (fun i => S i + (3 * F + 2 * W i) * W i / 8) l (𝓝 0) := by
    simpa only [mul_zero, zero_div, add_zero] using hSlim.add ((hcoef.mul hWlim).div_const 8)
  apply squeeze_zero (fun i => integral_nonneg (fun _ => sq_nonneg _)) _ hlim
  intro i
  exact integral_sq_meanSquaredDistanceDefect_normalization_sub_le (g i) (hU i)
    (hU0 i) (hUfin i) (hf i) (hh i) (hf2 i) (hw2 i) (hfi i) (hwi i) (hF i) (hW i) (hS i)

end RicciFlow.Analysis.Estimates
