/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenBranchBoundsSlice
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenGramStepChildren
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenPrefixDropAlgebra
import RicciFlow.Bamler.Structure.StrongSplittingGradientLp
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.JacobianIdentity
import RicciFlow.Geometry.Operator.Gradient.FiniteCombinations
import RicciFlow.MeasureTheory.Integral.PowerHolder

/-! # Old-slice energy and Jacobian mass on a strong prefix branch

Bamler III, arXiv:2009.03243v2, `Lem_transformation_estimates` (induction step of
`Prop_Transformation_Theorem`). This file proves the child
`SplitPrefixBranchBoundsStatementGen` of the prefix Gram step over one named child,
`BranchBoundsRelativeGrowthStatement`: the sharp relative growth of the normalizers on a
strong branch, with no smoothness assumed outside the branch bands.

* (old-slice energy) at the age `t - s = r'²` the normalizer `Q` at `r'` makes `Q z` strong,
  so row `i` of `P (Q z)`, `P = B Q⁻¹`, has energy at most
  `|P_i|² (1 + (l + 1) η / (η⁻¹ - 1)) ≤ (10 / 9) ‖P‖²`
  (`IsStrongSplittingMap.linearAction_slice_energy_le`), and `‖P‖² ≤ 2 ((t - s) / r²)^η`;
* (Jacobian mass) with `Q` at `R`: `det B = det P det Q`, `det P ≤ ‖P‖^{l+1} ≤ 2 (R / r)²`,
  `det Q |ω_{l+1}(y)| = |ω_{l+1}(Q z)| ≤ Π_i |∇ (Q z)_i|` (Hadamard,
  `normSq_orderedCotangentForm_le`), AM–GM and the `L^{l+1}` gradient bounds
  (`IsStrongSplittingMap.gradient_lp_sq_le_of_time_ratio`) give the slice bound
  `det Q ∫ |ω_{l+1}| dν ≤ 2^{l+1}`, hence the mass constant `2^{l+1}`.

## Why the growth is a child

The library growth `positiveLowerSplittingGramNormalizer_relative_growth_of_strong_branch`
asks for smoothness of the coordinates on `[t - 4 R² / η, t]`. In the frozen statement the
coordinates are only known to be smooth on the original band `[-δ⁻¹, -δ]` and on the branch
bands `[t - R² / η, t - η r²]`; for small `η` the window `[t - 4 R² / η, t - R² / η)` may lie
before `-δ⁻¹`, where `y` is arbitrary. The comparison proof only evaluates the coordinates on
common slabs inside the branch bands, so the growth holds without that hypothesis.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix RicciFlow.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff ENNReal NNReal Topology Matrix BigOperators
open scoped Matrix.Norms.L2Operator
universe u uE v w
namespace RicciFlow.Bamler.Structure

/-- **Child (relative growth on a strong branch, branch smoothness only).** As
`positiveLowerSplittingGramNormalizer_relative_growth_of_strong_branch`, but without the
smoothness hypothesis on `[T - R² / δ, T]`, `δ ≤ η / 4`: only the kernel slab reaches the
largest branch band, `a ≤ splittingStart T η R`.

Why true: the library proof chains `positiveLowerSplittingGramNormalizer_comparable_radii`
over radii `ρ ≤ r ≤ r' ≤ 2 r ≤ R`; each comparison evaluates the coordinates only on the
common slab `[T - r² / (4 η), T - 4 η r²]`, inside the `η`-band of `r`, where `y = A⁻¹ (A y)`
is smooth because `A y` is strong. The kernel and metric hypotheses there are used on the
same slabs, which lie after `splittingStart T η R`. -/
def BranchBoundsRelativeGrowthStatement : Prop :=
  ∀ n : ℕ, ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 / 10 ∧
  ∀ η : ℝ, 0 < η → η ≤ η₀ →
  ∀ (E : Type uE) (H : Type v) (M : Type w)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] [I.Boundaryless],
  ∀ (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M) (a b T : ℝ),
  IsEvolvingHeatKernel g a b K → MetricFamilyLocallySmoothOn g a b → T ≤ b →
  ∀ (p : M) (k : ℕ), k ≤ n →
  ∀ y : Fin k → ℝ → M → ℝ,
  ∀ ρ R : ℝ, 0 < ρ → ρ ≤ R → a ≤ splittingStart T η R →
  ∀ A B : Matrix (Fin k) (Fin k) ℝ,
  IsPositiveLowerGramNormalizer (averagedSplittingGram g K T η ρ p y) A →
  IsPositiveLowerGramNormalizer (averagedSplittingGram g K T η R p y) B →
  (∀ r ∈ Icc ρ R, ∃ Q : Matrix (Fin k) (Fin k) ℝ,
    IsPositiveLowerGramNormalizer (averagedSplittingGram g K T η r p y) Q ∧
    IsStrongSplittingMap g K T η r p (splittingLinearAction Q y)) →
  ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) (A * B⁻¹)‖ ≤
      Real.rpow 2 η * Real.rpow (R / ρ) η ∧
  ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) (B * A⁻¹)‖ ≤
      Real.rpow 2 η * Real.rpow (R / ρ) η

/-! ## Finite-dimensional algebra -/

private theorem bb_row_sq_le {k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ) (i : Fin k) :
    (∑ j, P i j ^ 2) ≤ ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) P‖ ^ 2 := by
  classical
  have h1 := abs_entry_le_toEuclideanCLM_norm (P * Pᴴ) i i
  have h2 : ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) (P * Pᴴ)‖ =
      ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) P‖ ^ 2 := by
    rw [Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_toEuclideanCLM]
    have h := Matrix.l2_opNorm_conjTranspose_mul_self Pᴴ
    rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at h
    rw [h, sq]
  have h3 : (P * Pᴴ) i i = ∑ j, P i j ^ 2 := by
    simp [Matrix.mul_apply, sq]
  rw [h3, h2] at h1
  exact (le_abs_self _).trans h1

private theorem bb_det_le_norm_pow {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ)
    (hP : P.IsLowerTriangular) :
    P.det ≤ ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) P‖ ^ m := by
  rw [Matrix.det_of_isLowerTriangular P hP]
  calc (∏ i, P i i) ≤ |∏ i, P i i| := le_abs_self _
    _ = ∏ i, |P i i| := Finset.abs_prod _ _
    _ ≤ ∏ _i : Fin m, ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) P‖ :=
        Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
          (fun i _ => abs_entry_le_toEuclideanCLM_norm P i i)
    _ = _ := by simp

private theorem bb_norm_sq {η x N : ℝ} (hη2 : η ≤ 1 / 2)
    (hx : 0 ≤ x) (hN0 : 0 ≤ N) (hN : N ≤ Real.rpow 2 η * Real.rpow x η) :
    N ^ 2 ≤ 2 * (x ^ 2) ^ η := by
  simp only [Real.rpow_eq_pow] at hN
  have h2 : (2 : ℝ) ^ η ≤ Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hη2
  have h2' : ((2 : ℝ) ^ η) ^ 2 ≤ 2 := by
    have := pow_le_pow_left₀ (by positivity) h2 2
    rwa [Real.sq_sqrt (by norm_num)] at this
  calc
    N ^ 2 ≤ ((2 : ℝ) ^ η * x ^ η) ^ 2 := pow_le_pow_left₀ hN0 hN 2
    _ = ((2 : ℝ) ^ η) ^ 2 * (x ^ η) ^ 2 := mul_pow _ _ _
    _ ≤ 2 * (x ^ η) ^ 2 := by gcongr
    _ = 2 * (x ^ 2) ^ η := by rw [Real.rpow_pow_comm hx]

/-- `‖P‖^{m} ≤ 2 (R / r)²` from the sharp growth, once `η m ≤ 1`. -/
private theorem bb_norm_pow_le {η N R r : ℝ} {m : ℕ}
    (hm : η * m ≤ 1) (hr : 0 < r) (hrR : r ≤ R) (hN0 : 0 ≤ N)
    (hN : N ≤ Real.rpow 2 η * Real.rpow (R / r) η) :
    N ^ m ≤ 2 * (R / r) ^ 2 := by
  simp only [Real.rpow_eq_pow] at hN
  have hRr : 1 ≤ R / r := by rw [le_div_iff₀ hr]; linarith
  have hx : 1 ≤ 2 * (R / r) := by linarith
  have hmul : (2 : ℝ) ^ η * (R / r) ^ η = (2 * (R / r)) ^ η :=
    (Real.mul_rpow (by norm_num) (by linarith)).symm
  rw [hmul] at hN
  calc N ^ m ≤ ((2 * (R / r)) ^ η) ^ m := pow_le_pow_left₀ hN0 hN m
    _ = (2 * (R / r)) ^ (η * m) := (Real.rpow_mul_natCast (by linarith) η m).symm
    _ ≤ (2 * (R / r)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx hm
    _ = 2 * (R / r) := Real.rpow_one _
    _ ≤ 2 * (R / r) ^ 2 := by nlinarith

section Hadamard
variable {F H M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Hadamard's inequality for the actual gradient Gram matrix. -/
private theorem bb_sqrt_det_gram_le_prod (g : SmoothRiemannianMetric I M) {m : ℕ}
    (f : Fin m → M → ℝ) (x : M) :
    Real.sqrt (Matrix.of fun i j : Fin m =>
        g.inner x (gradientFun g (f i) x) (gradientFun g (f j) x)).det ≤
      ∏ i, Real.sqrt (normGradSqFun g (f i) x) := by
  have h1 := normSq_ordered_differentials_eq_factorial_gram g f x
  have h2 := normSq_orderedCotangentForm_le g x m
    (fun i => differential1FormFun (I := I) (f i) x)
  rw [h1] at h2
  simp only [normSq_differential_eq_normGradSq_gen] at h2
  have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hdet := le_of_mul_le_mul_left h2 hfac
  have hprod : (∏ i, Real.sqrt (normGradSqFun g (f i) x)) ^ 2 =
      ∏ i, normGradSqFun g (f i) x := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => Real.sq_sqrt (normGradSqFun_nonneg g (f i) x)
  rw [← hprod] at hdet
  calc _ ≤ Real.sqrt ((∏ i, Real.sqrt (normGradSqFun g (f i) x)) ^ 2) :=
        Real.sqrt_le_sqrt hdet
    _ = _ := Real.sqrt_sq (Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _)

end Hadamard

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- The gradient Gram matrix of `Q (y - y(q, t))` at any time `v` is `Q Gram(y) Qᵀ`. -/
private theorem bb_gram_linearAction {k : ℕ} (X : ClosedUnitRicciSource.{u} E)
    (y : Fin k → ℝ → X.data.M → ℝ) (Q : Matrix (Fin k) (Fin k) ℝ) (t v : ℝ)
    (q w : X.data.M) (hy : ∀ j, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (y j v) w) :
    (Matrix.of fun i i' : Fin k => (X.data.S.base.metric v).inner w
      (gradientFun (X.data.S.base.metric v)
        (splittingLinearAction Q (poleShiftedCoordinates y t q) i v) w)
      (gradientFun (X.data.S.base.metric v)
        (splittingLinearAction Q (poleShiftedCoordinates y t q) i' v) w)) =
      Q * Matrix.of (fun a b => (X.data.S.base.metric v).inner w
        (gradientFun (X.data.S.base.metric v) (y a v) w)
        (gradientFun (X.data.S.base.metric v) (y b v) w)) * Q.transpose := by
  ext i i'
  rw [Matrix.of_apply]
  set g := X.data.S.base.metric v
  have hsub (j : Fin k) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
      (fun w' => y j v w' - y j t q) w := (hy j).sub mdifferentiableAt_const
  have hf (m : Fin k) : splittingLinearAction Q (poleShiftedCoordinates y t q) m v =
      ∑ j, Q m j • (fun w' => y j v w' - y j t q) := by
    funext w'
    simp [splittingLinearAction, poleShiftedCoordinates, Finset.sum_apply]
  have hgrad (j : Fin k) : gradientFun g (fun w' => y j v w' - y j t q) w =
      gradientFun g (y j v) w := by
    rw [gradientFun_sub g (hy j) mdifferentiableAt_const, gradientFun_const, sub_zero]
  have key := gradient_pairing_sum_smul g (f := fun j w' => y j v w' - y j t q)
    (h := fun j w' => y j v w' - y j t q) hsub hsub (fun j => Q i j) (fun j => Q i' j)
  rw [hf i, hf i']
  refine key.trans ?_
  simp only [hgrad, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring


private theorem bb_context (X : ClosedUnitRicciSource.{u} E) (htime : X.time = 0)
    (hJ : Icc X.kernelStart 0 ⊆ X.domain.regular) :
    IsEvolvingHeatKernel X.data.S.base.metric X.kernelStart 0 X.kernel ∧
    MetricFamilyLocallySmoothOn X.data.S.base.metric X.kernelStart 0 :=
  ⟨by simpa only [htime] using X.isKernel,
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ⟩

/-- Old-slice energy of a matrix action on a strong map at the physical age `r'²`: the
squared operator norm budget `2 V` gives energy `< 10 V`, for any number `k ≤ η⁻¹` of
coordinates. -/
private theorem bb_old_slice_energy {k : ℕ} (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) (hJ : Icc X.kernelStart 0 ⊆ X.domain.regular) {η t r' V : ℝ}
    (hη0 : 0 < η) (hη10 : η ≤ 1 / 10) (hkη : (k : ℝ) * η ≤ 1) (ht0 : t ≤ 0) (hr' : 0 < r')
    (hst : X.kernelStart ≤ splittingStart t η r') {q : X.data.M}
    {w : Fin k → ℝ → X.data.M → ℝ}
    (hw : IsStrongSplittingMap X.data.S.base.metric X.kernel t η r' q w)
    (P : Matrix (Fin k) (Fin k) ℝ) (hV : 0 < V)
    (hP : ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) P‖ ^ 2 ≤ 2 * V) (i : Fin k) :
    (∫ x, normGradSqFun (X.data.S.base.metric (t - r' ^ 2))
      (splittingLinearAction P w i (t - r' ^ 2)) x
      ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t q (t - r' ^ 2)) < 10 * V := by
  obtain ⟨hK, hg⟩ := bb_context X htime hJ
  have hη1 : η < 1 := by linarith
  have hηinv10 : 10 ≤ η⁻¹ := by
    have hh := inv_anti₀ hη0 hη10
    norm_num at hh
    exact hh
  have hr'2 : 0 < r' ^ 2 := by positivity
  have hend : splittingEnd t η r' ≤ 0 := by dsimp only [splittingEnd]; nlinarith
  have hsin : t - r' ^ 2 ∈ Ioo (splittingStart t η r') (splittingEnd t η r') := by
    constructor <;> dsimp only [splittingStart, splittingEnd]
    · nlinarith
    · nlinarith
  have hreg : Ioo (splittingStart t η r') (splittingEnd t η r') ⊆ X.domain.regular :=
    fun v hv => hJ ⟨hst.trans hv.1.le, hv.2.le.trans hend⟩
  have hcar : Icc (splittingStart t η r') (splittingEnd t η r') ⊆ X.domain.carrier :=
    fun v hv => X.domain.regular_subset (hJ ⟨hst.trans hv.1, hv.2.trans hend⟩)
  have hen := hw.linearAction_slice_energy_le X.data.isSolution hK hg hst ht0 hreg hcar
    ⟨hη0, hη1⟩ hr' hsin P i
  have hden : t - r' ^ 2 - splittingStart t η r' = (η⁻¹ - 1) * r' ^ 2 := by
    dsimp only [splittingStart]; ring
  have hden0 : 0 < (η⁻¹ - 1) * r' ^ 2 := by nlinarith
  rw [hden] at hen
  have hfac0 : 0 ≤ (k : ℝ) * η * r' ^ 2 / ((η⁻¹ - 1) * r' ^ 2) :=
    div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hη0.le) hr'2.le) hden0.le
  have hfac : (k : ℝ) * η * r' ^ 2 / ((η⁻¹ - 1) * r' ^ 2) ≤ 1 / 9 := by
    rw [div_le_iff₀ hden0]
    have h1 : (k : ℝ) * η * r' ^ 2 ≤ r' ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hkη hr'2.le]
    have h2 : r' ^ 2 ≤ 1 / 9 * ((η⁻¹ - 1) * r' ^ 2) := by nlinarith
    linarith
  have hrow := bb_row_sq_le P i
  calc _ ≤ _ := hen
    _ ≤ ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) P‖ ^ 2 * (1 + 1 / 9) :=
        mul_le_mul hrow (by linarith) (by linarith) (sq_nonneg _)
    _ < 10 * V := by nlinarith

/-- The `L^{l+1}` gradient bound on the half-age band of an `η`-strong map at `R`:
`∫ |∇ w_i|^{l+1} dν_v ≤ 2^{l+1}` for `t - R² ≤ v ≤ t - R² / 2`. -/
private theorem bb_lp_pow {k : ℕ} (X : ClosedUnitRicciSource.{u} E) (htime : X.time = 0)
    (hJ : Icc X.kernelStart 0 ⊆ X.domain.regular) {l : ℕ} {η t R v : ℝ}
    (hη0 : 0 < η) (hη10 : η ≤ 1 / 10) (hLinv : 2 * ((l : ℝ) + 2) ≤ η⁻¹) (ht0 : t ≤ 0)
    (hR : 0 < R) (hstR : X.kernelStart ≤ splittingStart t η R) {q : X.data.M}
    {w : Fin k → ℝ → X.data.M → ℝ}
    (hw : IsStrongSplittingMap X.data.S.base.metric X.kernel t η R q w)
    (hv : v ∈ Icc (t - R ^ 2) (t - R ^ 2 / 2)) (i : Fin k) :
    (∫ x, Real.sqrt (normGradSqFun (X.data.S.base.metric v) (w i v) x) ^ (l + 1)
      ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t q v) ≤ 2 ^ (l + 1) := by
  obtain ⟨hK, hg⟩ := bb_context X htime hJ
  have hη1 : η < 1 := by linarith
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hR2 : 0 < R ^ 2 := by positivity
  have hend : splittingEnd t η R ≤ 0 := by dsimp only [splittingEnd]; nlinarith
  have hi1 : 1 ≤ η⁻¹ := by linarith
  have hvb : v ∈ Icc (splittingStart t η R) (splittingEnd t η R) := by
    constructor <;> dsimp only [splittingStart, splittingEnd]
    · nlinarith [hv.1, mul_le_mul_of_nonneg_right hi1 hR2.le]
    · nlinarith [hv.2]
  have hbc : Continuous (fun x => Real.sqrt (normGradSqFun (X.data.S.base.metric v)
      (w i v) x)) :=
    (normGradSqFun_continuous _ (splitting_component_contMDiff (hw.smooth i) hvb)).sqrt
  have hc : t - ((l : ℝ) + 2) * R ^ 2 ∈
      Ioo (splittingStart t η R) (splittingEnd t η R) := by
    constructor <;> dsimp only [splittingStart, splittingEnd]
    · nlinarith [mul_le_mul_of_nonneg_right hLinv hR2.le]
    · nlinarith
  have hcv : t - ((l : ℝ) + 2) * R ^ 2 < v := by nlinarith [hv.1]
  have htv : 0 < t - v := by linarith [hv.2]
  have hratio : max 2 ((l + 1 : ℕ) : ℝ) - 1 ≤
      (t - (t - ((l : ℝ) + 2) * R ^ 2)) / (t - v) := by
    rw [le_div_iff₀ htv]
    have hm : max 2 ((l + 1 : ℕ) : ℝ) ≤ (l : ℝ) + 2 :=
      max_le (by linarith) (by push_cast; linarith)
    have h1 := mul_le_mul_of_nonneg_right (sub_le_sub_right hm 1) htv.le
    have h2 : t - v ≤ R ^ 2 := by linarith [hv.1]
    nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ (l : ℝ) + 1)]
  have hreg : Ioo (splittingStart t η R) t ⊆ X.domain.regular :=
    fun v hv => hJ ⟨hstR.trans hv.1.le, hv.2.le.trans ht0⟩
  have hcar : Icc (splittingStart t η R) (splittingEnd t η R) ⊆ X.domain.carrier :=
    fun v hv => X.domain.regular_subset (hJ ⟨hstR.trans hv.1, hv.2.trans hend⟩)
  have hlp := hw.gradient_lp_sq_le_of_time_ratio X.data.isSolution hK hg hstR ht0
    hreg hcar ⟨hη0, hη1⟩ hR hc hvb hcv hratio i
  have hden : t - ((l : ℝ) + 2) * R ^ 2 - splittingStart t η R =
      (η⁻¹ - ((l : ℝ) + 2)) * R ^ 2 := by
    dsimp only [splittingStart]; ring
  have hden0 : 0 < (η⁻¹ - ((l : ℝ) + 2)) * R ^ 2 := by nlinarith
  have hq : η * R ^ 2 / (t - ((l : ℝ) + 2) * R ^ 2 - splittingStart t η R) ≤ 1 := by
    rw [hden, div_le_one hden0]; nlinarith
  set N := lpNorm (fun x => Real.sqrt (normGradSqFun (X.data.S.base.metric v)
    (w i v) x)) (ENNReal.ofReal ((l + 1 : ℕ) : ℝ))
    (conjugateKernelMeasure X.data.S.base.metric X.kernel t q v) with hN
  have hN0 : 0 ≤ N := lpNorm_nonneg
  have hN2 : N ≤ 2 := by nlinarith
  have heq := lpNorm_rpow_eq_integral_of_nonneg
    (μ := conjugateKernelMeasure X.data.S.base.metric X.kernel t q v)
    hbc.aestronglyMeasurable (fun x => Real.sqrt_nonneg _)
    (p := ((l + 1 : ℕ) : ℝ)) (by positivity)
  rw [← hN] at heq
  simp only [Real.rpow_natCast] at heq
  rw [← heq]
  exact pow_le_pow_left₀ hN0 hN2 _

/-- The slice Jacobian bound `det Q ∫ |ω_{l+1}(y)| dν_v ≤ 2^{l+1}` on the half-age band:
Hadamard for `Q z`, AM–GM, and the `L^{l+1}` gradient bounds. -/
private theorem bb_mass_slice (X : ClosedUnitRicciSource.{u} E) (htime : X.time = 0)
    (hJ : Icc X.kernelStart 0 ⊆ X.domain.regular) {n l : ℕ} (hl : l + 1 ≤ n - 2)
    {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 512)) {y : Fin (n - 2) → ℝ → X.data.M → ℝ}
    (hy : IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y)
    {η t R : ℝ} (hη0 : 0 < η) (hη10 : η ≤ 1 / 10) (hLinv : 2 * ((l : ℝ) + 2) ≤ η⁻¹)
    (ht : t ∈ Icc (-2 : ℝ) (-1)) (hR : 0 < R) (hR1 : R ≤ 1)
    (hstR : X.kernelStart ≤ splittingStart t η R) (q : X.data.M)
    (Q : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ) (hdetQ : 0 < Q.det)
    (hQs : IsStrongSplittingMap X.data.S.base.metric X.kernel t η R q
      (splittingLinearAction Q (poleShiftedCoordinates (gramPrefixGen hl y) t q)))
    (v : ℝ) (hv : v ∈ Icc (t - R ^ 2) (t - R ^ 2 / 2)) :
    (∫ x, splitPrefixJacobianGen X y ⟨l + 1, by omega⟩ v x
      ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t q v) ≤
      (Q.det)⁻¹ * 2 ^ (l + 1) := by
  obtain ⟨hK, -⟩ := bb_context X htime hJ
  set z := poleShiftedCoordinates (gramPrefixGen hl y) t q with hz
  have hR2 : 0 < R ^ 2 := by positivity
  have hR21 : R ^ 2 ≤ 1 := by nlinarith
  have ht0 : t ≤ 0 := by linarith [ht.2]
  have hi1 : 1 ≤ η⁻¹ := by
    have := Nat.cast_nonneg (α := ℝ) l
    linarith
  have hvb : v ∈ Icc (splittingStart t η R) (splittingEnd t η R) := by
    constructor <;> dsimp only [splittingStart, splittingEnd]
    · nlinarith [hv.1, mul_le_mul_of_nonneg_right hi1 hR2.le]
    · nlinarith [hv.2]
  have hvy : v ∈ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    have hδinv : 512 ≤ δ⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ hδ.1]; linarith [hδ.2]
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub, mem_Icc]
    constructor
    · linarith [hv.1, ht.1]
    · linarith [hv.2, ht.2, hδ.2, hR2]
  have hνp : IsProbabilityMeasure
      (conjugateKernelMeasure X.data.S.base.metric X.kernel t q v) :=
    hK.isProbabilityMeasure_conjugate (hstR.trans hvb.1) (by linarith [hv.2]) ht0 q
  have hWs (i : Fin (l + 1)) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (splittingLinearAction Q z i v) :=
    splitting_component_contMDiff (hQs.smooth i) hvb
  have hyd (j : Fin (l + 1)) (x : X.data.M) :
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (gramPrefixGen hl y j v) x :=
    (splitting_component_contMDiff (hy.smooth (Fin.castLE hl j)) hvy).mdifferentiableAt
      (by simp)
  have hbc (i : Fin (l + 1)) : Continuous (fun x => Real.sqrt (normGradSqFun
      (X.data.S.base.metric v) (splittingLinearAction Q z i v) x)) :=
    (normGradSqFun_continuous _ (hWs i)).sqrt
  -- the pointwise Hadamard and AM-GM bound
  have hpt (x : X.data.M) : splitPrefixJacobianGen X y ⟨l + 1, by omega⟩ v x ≤
      (Q.det)⁻¹ * ((∑ i, Real.sqrt (normGradSqFun (X.data.S.base.metric v)
        (splittingLinearAction Q z i v) x) ^ (l + 1)) / ((l : ℝ) + 1)) := by
    have hG := bb_gram_linearAction X (gramPrefixGen hl y) Q t v q x (fun j => hyd j x)
    have hdetW := congrArg Matrix.det hG
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdetW
    have hJ : splitPrefixJacobianGen X y ⟨l + 1, by omega⟩ v x =
        Real.sqrt (Matrix.of fun a b : Fin (l + 1) => (X.data.S.base.metric v).inner x
          (gradientFun (X.data.S.base.metric v) (gramPrefixGen hl y a v) x)
          (gradientFun (X.data.S.base.metric v) (gramPrefixGen hl y b v) x)).det := rfl
    have hhad := bb_sqrt_det_gram_le_prod (X.data.S.base.metric v)
      (fun i => splittingLinearAction Q z i v) x
    rw [hdetW, show ∀ a b : ℝ, a * b * a = a ^ 2 * b from fun a b => by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hdetQ.le, ← hJ] at hhad
    have hamgm := prod_le_sum_pow_card_div_gen Finset.univ
      (fun i => Real.sqrt (normGradSqFun (X.data.S.base.metric v)
        (splittingLinearAction Q z i v) x)) (fun i _ => Real.sqrt_nonneg _)
      Finset.univ_nonempty
    simp only [Finset.card_univ, Fintype.card_fin] at hamgm
    push_cast at hamgm
    calc splitPrefixJacobianGen X y ⟨l + 1, by omega⟩ v x =
        (Q.det)⁻¹ * (Q.det * splitPrefixJacobianGen X y ⟨l + 1, by omega⟩ v x) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hhad.trans hamgm) (inv_nonneg.mpr hdetQ.le)
  have hint (i : Fin (l + 1)) : Integrable (fun x => Real.sqrt (normGradSqFun
      (X.data.S.base.metric v) (splittingLinearAction Q z i v) x) ^ (l + 1))
      (conjugateKernelMeasure X.data.S.base.metric X.kernel t q v) :=
    ((hbc i).pow _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hRi : Integrable (fun x => (Q.det)⁻¹ * ((∑ i, Real.sqrt (normGradSqFun
      (X.data.S.base.metric v) (splittingLinearAction Q z i v) x) ^ (l + 1)) /
        ((l : ℝ) + 1))) (conjugateKernelMeasure X.data.S.base.metric X.kernel t q v) :=
    ((integrable_finsetSum _ fun i _ => hint i).div_const _).const_mul _
  have hmono := integral_mono_of_nonneg (ae_of_all _ fun x => Real.sqrt_nonneg _) hRi
    (ae_of_all _ hpt)
  refine hmono.trans ?_
  rw [integral_const_mul, integral_div, integral_finsetSum _ fun i _ => hint i]
  have hl1 : (0 : ℝ) < (l : ℝ) + 1 := by positivity
  calc (Q.det)⁻¹ * ((∑ i, ∫ x, Real.sqrt (normGradSqFun (X.data.S.base.metric v)
        (splittingLinearAction Q z i v) x) ^ (l + 1)
          ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t q v) / ((l : ℝ) + 1))
      ≤ (Q.det)⁻¹ * ((∑ _i : Fin (l + 1), (2 : ℝ) ^ (l + 1)) / ((l : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (Finset.sum_le_sum fun i _ => bb_lp_pow X htime hJ hη0 hη10 hLinv ht0 hR hstR
            hQs hv i) hl1.le) (inv_nonneg.mpr hdetQ.le)
    _ = (Q.det)⁻¹ * 2 ^ (l + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        rw [mul_div_cancel_left₀ _ hl1.ne']

/-- **Old-slice energy and Jacobian mass on a strong prefix branch**, over the relative
growth child `BranchBoundsRelativeGrowthStatement`. The mass constant is `2^{l+1}`. -/
theorem splitPrefixBranchBoundsGen_of_relativeGrowth
    (hgrow : BranchBoundsRelativeGrowthStatement.{uE, uE, u}) (n l : ℕ) :
    SplitPrefixBranchBoundsStatementGen.{u} E n l := by
  classical
  intro _hdim _hn hl
  obtain ⟨η₀, hη₀, hη₀10, hgr⟩ := hgrow (l + 1)
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  refine ⟨min η₀ (1 / (2 * ((l : ℝ) + 2))), lt_min hη₀ (by positivity), 2 ^ (l + 1),
    by positivity, ?_⟩
  intro η hη X htime δ hδ _ha hJ y hy t ht q r R hr hrR hR1 hsR hbr B hB
  have hη0 : 0 < η := hη.1
  have hηη₀ : η ≤ η₀ := hη.2.trans (min_le_left _ _)
  have hη10 : η ≤ 1 / 10 := hηη₀.trans hη₀10
  have hLη : 2 * ((l : ℝ) + 2) * η ≤ 1 := by
    have h := hη.2.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at h
  have hlη : ((l + 1 : ℕ) : ℝ) * η ≤ 1 := by push_cast; nlinarith
  have hLinv : 2 * ((l : ℝ) + 2) ≤ η⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hη0]; linarith
  have hR : 0 < R := hr.trans_le hrR
  have hr2 : 0 < r ^ 2 := by positivity
  have ht0 : t ≤ 0 := by linarith [ht.2]
  obtain ⟨hK, hg⟩ := bb_context X htime hJ
  have hstart (r' : ℝ) (hr'R : r' ≤ R) (hr' : 0 < r') :
      X.kernelStart ≤ splittingStart t η r' := by
    refine hsR.trans ?_
    dsimp only [splittingStart]
    have hinv : (η / 4)⁻¹ = 4 * η⁻¹ := by rw [inv_div]; field_simp
    rw [hinv]
    have hi : 0 < η⁻¹ := inv_pos.mpr hη0
    have hsq : r' ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr'.le hr'R 2
    nlinarith [mul_le_mul_of_nonneg_left hsq hi.le, sq_nonneg R]
  set z := poleShiftedCoordinates (gramPrefixGen hl y) t q with hz
  have hbranch (r' : ℝ) (hr'R : r' ≤ R) : ∀ ρ ∈ Icc r r', ∃ Q : Matrix (Fin (l + 1))
      (Fin (l + 1)) ℝ,
      IsPositiveLowerGramNormalizer
        (averagedSplittingGram X.data.S.base.metric X.kernel t η ρ q z) Q ∧
      IsStrongSplittingMap X.data.S.base.metric X.kernel t η ρ q
        (splittingLinearAction Q z) := by
    intro ρ hρ
    obtain ⟨Q', h1, h2, -⟩ := hbr ρ ⟨hρ.1, hρ.2.trans hr'R⟩
    exact ⟨Q', h1, h2⟩
  refine ⟨fun s hs1 hs2 i => ?_, ?_⟩
  · -- old-slice energy
    have hTs : r ^ 2 ≤ t - s := by linarith
    set r' := Real.sqrt (t - s) with hr'def
    have hr'sq : r' ^ 2 = t - s := Real.sq_sqrt (by linarith)
    have hrr' : r ≤ r' := Real.le_sqrt_of_sq_le hTs
    have hr'R : r' ≤ R := by
      rw [hr'def]
      exact Real.sqrt_le_iff.mpr ⟨hR.le, by linarith⟩
    have hr'pos : 0 < r' := hr.trans_le hrr'
    have hsr' : s = t - r' ^ 2 := by linarith
    obtain ⟨Q, hQn, hQs, -, -, -⟩ := hbr r' ⟨hrr', hr'R⟩
    have hgr' := (hgr η hη0 hηη₀ E E X.data.M 𝓘(ℝ, E) X.data.S.base.metric X.kernel
      X.kernelStart 0 t hK hg ht0 q (l + 1) le_rfl z r r' hr hrr' (hstart r' hr'R hr'pos)
      B Q hB hQn (hbranch r' hr'R)).1
    have hV : 0 < ((t - s) / r ^ 2) ^ η :=
      Real.rpow_pos_of_pos (div_pos (hr2.trans_le hTs) hr2) η
    have hA : ‖Matrix.toEuclideanCLM (n := Fin (l + 1)) (𝕜 := ℝ) (B * Q⁻¹)‖ ^ 2 ≤
        2 * ((t - s) / r ^ 2) ^ η := by
      have h := bb_norm_sq (by linarith) (div_nonneg hr'pos.le hr.le) (norm_nonneg _) hgr'
      rwa [div_pow, hr'sq] at h
    have hen := bb_old_slice_energy X htime hJ hη0 hη10 hlη ht0 hr'pos
      (hstart r' hr'R hr'pos) hQs (B * Q⁻¹) hV hA i
    let : Invertible Q := invertibleOfRightInverse Q
      (averagedSplittingGram X.data.S.base.metric X.kernel t η r' q z * Q.transpose)
      (by simpa only [Matrix.mul_assoc] using hQn.2.2)
    have hBQ : splittingLinearAction (B * Q⁻¹) (splittingLinearAction Q z) =
        splittingLinearAction B z := by
      rw [← splittingLinearAction_mul, Matrix.inv_mul_cancel_right_of_invertible]
    rw [hBQ, ← hsr'] at hen
    exact hen
  · -- Jacobian mass
    obtain ⟨Q, hQn, hQs, -, -, -⟩ := hbr R ⟨hrR, le_rfl⟩
    have hgr' := (hgr η hη0 hηη₀ E E X.data.M 𝓘(ℝ, E) X.data.S.base.metric X.kernel
      X.kernelStart 0 t hK hg ht0 q (l + 1) le_rfl z r R hr hrR (hstart R le_rfl hR)
      B Q hB hQn (hbranch R le_rfl)).1
    let : Invertible Q := invertibleOfRightInverse Q
      (averagedSplittingGram X.data.S.base.metric X.kernel t η R q z * Q.transpose)
      (by simpa only [Matrix.mul_assoc] using hQn.2.2)
    have hBPQ : B = (B * Q⁻¹) * Q := by
      simp only [Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.mul_one]
    have hPl : (B * Q⁻¹).IsLowerTriangular :=
      hB.1.mul (Matrix.blockTriangular_inv_of_blockTriangular hQn.1)
    have hdetP : (B * Q⁻¹).det ≤ 2 * (R / r) ^ 2 :=
      (bb_det_le_norm_pow _ hPl).trans (bb_norm_pow_le (by push_cast at hlη ⊢; linarith)
        hr hrR (norm_nonneg _) hgr')
    have hdetQ : 0 < Q.det := by
      rw [Matrix.det_of_isLowerTriangular Q hQn.1]
      exact Finset.prod_pos fun i _ => hQn.2.1 i
    have hdetB : 0 < B.det := by
      rw [Matrix.det_of_isLowerTriangular B hB.1]
      exact Finset.prod_pos fun i _ => hB.2.1 i
    have hslice := bb_mass_slice X htime hJ hl hδ hy hη0 hη10 hLinv ht hR hR1
      (hstart R le_rfl hR) q Q hdetQ hQs
    have hband : (∫ v in (t - R ^ 2)..(t - R ^ 2 / 2), ∫ x,
        splitPrefixJacobianGen X y ⟨l + 1, by omega⟩ v x
          ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t q v) ≤
        R ^ 2 / 2 * ((Q.det)⁻¹ * 2 ^ (l + 1)) := by
      by_cases hint : IntervalIntegrable (fun v => ∫ x,
          splitPrefixJacobianGen X y ⟨l + 1, by omega⟩ v x
            ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t q v)
          volume (t - R ^ 2) (t - R ^ 2 / 2)
      · have h := intervalIntegral.integral_mono_on (by nlinarith) hint
          intervalIntegrable_const hslice
        rw [intervalIntegral.integral_const, smul_eq_mul] at h
        have he : t - R ^ 2 / 2 - (t - R ^ 2) = R ^ 2 / 2 := by ring
        rwa [he] at h
      · rw [intervalIntegral.integral_undef hint]
        have := inv_pos.mpr hdetQ
        positivity
    refine (mul_le_mul_of_nonneg_left hband hdetB.le).trans ?_
    have hdet : B.det * (R ^ 2 / 2 * ((Q.det)⁻¹ * 2 ^ (l + 1))) =
        (B * Q⁻¹).det * (R ^ 2 / 2 * 2 ^ (l + 1)) := by
      conv_lhs => rw [hBPQ, Matrix.det_mul]
      field_simp
    rw [hdet]
    calc (B * Q⁻¹).det * (R ^ 2 / 2 * 2 ^ (l + 1))
        ≤ (2 * (R / r) ^ 2) * (R ^ 2 / 2 * 2 ^ (l + 1)) :=
          mul_le_mul_of_nonneg_right hdetP (by positivity)
      _ = 2 ^ (l + 1) * (R / r) ^ 2 * R ^ 2 := by ring

end RicciFlow.Bamler.Structure
