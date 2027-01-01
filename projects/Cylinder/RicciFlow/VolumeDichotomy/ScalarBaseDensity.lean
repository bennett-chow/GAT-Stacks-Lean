import RicciFlow.VolumeDichotomy.HighPowerDensity
import RicciFlow.VolumeDichotomy.ScalarTailIntegratedError

/-! # The actual density in the scalar cutoff identity

Source: `VolumeDichotomy02.tex`, §3, `eq:scalar-cut` and `eq:scalar-base`.
The cutoff error below uses the actual multiplier, including its low-scalar part.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
section Geometry
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Both actual cutoff derivative terms, for an arbitrary scalar multiplier. -/
def scalarBaseCutoffError (g : SmoothRiemannianMetric I M)
    (f ξ : C^∞⟮I, M; ℝ⟯) (h : ℝ → ℝ) (x : M) : ℝ :=
  -(h (metricScalarAt g x) * metricScalarAt g x / 2 - 1) *
    weightedLaplacian g f ξ x - h (metricScalarAt g x) *
      g.inner x (gradientFun g (metricScalarAt g) x) (gradientFun g ξ x)

/-- The geometric integrand on the right side of `eq:scalar-cut`. -/
def scalarBaseDensity (g : SmoothRiemannianMetric I M)
    (f ξ : C^∞⟮I, M; ℝ⟯) (h : ℝ → ℝ) (T : ℝ) (x : M) : ℝ :=
  ξ x * scalarWeightDensity g f h T x + (1 - ξ x) * (1 - metricScalarAt g x) +
    scalarBaseCutoffError g f ξ h x

/-- On the exact power range the actual error agrees with the error already
controlled by the transition-moment theorem. -/
theorem scalarBaseCutoffError_eq_tail (g : SmoothRiemannianMetric I M)
    (f ξ : C^∞⟮I, M; ℝ⟯) (h : ℝ → ℝ) {C p : ℝ} (x : M)
    (hh : h (metricScalarAt g x) = C * metricScalarAt g x ^ (-p)) :
    scalarBaseCutoffError g f ξ h x = scalarTailCutoffError g f
      ⟨metricScalarAt g, metricScalar_smooth g⟩ ξ p C x := by
  simp only [scalarBaseCutoffError, scalarTailCutoffError, hh]
  rfl
/-- Continuity of the actual multiplier error, without a power-tail assumption. -/
theorem continuous_scalarBaseCutoffError (g : SmoothRiemannianMetric I M)
    (f ξ : C^∞⟮I, M; ℝ⟯) (h : ℝ → ℝ) (hh : Continuous h) :
    Continuous (scalarBaseCutoffError g f ξ h) := by
  let S : C^∞⟮I, M; ℝ⟯ := ⟨metricScalarAt g, metricScalar_smooth g⟩
  have hi : (fun x => g.inner x (gradientFun g S x) (gradientFun g ξ x)) =
      fun x => (weightedLaplacian g f (S * ξ) x - S x * weightedLaplacian g f ξ x -
        ξ x * weightedLaplacian g f S x) / 2 := by
    funext x
    have hw := weightedLaplacian_mul g f S ξ x
    simp only [Connection.gradient_eq_gradFun] at ⊢
    linarith
  have hic : Continuous (fun x => g.inner x (gradientFun g S x) (gradientFun g ξ x)) := by
    rw [hi]
    exact (((weightedLaplacian_contMDiff g f (S * ξ)).continuous.sub
      (S.contMDiff.continuous.mul (weightedLaplacian_contMDiff g f ξ).continuous)).sub
      (ξ.contMDiff.continuous.mul (weightedLaplacian_contMDiff g f S).continuous)).div_const 2
  have hs := S.contMDiff.continuous
  exact (((((hh.comp hs).mul hs).div_const 2).sub continuous_const).neg.mul
    (weightedLaplacian_contMDiff g f ξ).continuous).sub ((hh.comp hs).mul hic)

omit [T2Space M] in
/-- Outside the transition both genuine cutoff derivatives vanish. -/
theorem scalarBaseCutoffError_eq_zero (g : SmoothRiemannianMetric I M)
    (f ξ : C^∞⟮I, M; ℝ⟯) (h : ℝ → ℝ) (x : M)
    (hlap : weightedLaplacian g f ξ x = 0) (hgrad : gradientFun g ξ x = 0) :
    scalarBaseCutoffError g f ξ h x = 0 := by
  simp only [scalarBaseCutoffError, hlap, hgrad, map_zero, mul_zero, sub_self]

/-- The low-scalar part of the actual error is supported in potential
sublevel eight, independently of the multiplier. -/
theorem scalarBaseCutoffError_low_scalar_eq_zero (g : SmoothRiemannianMetric I M)
    (f ξ : C^∞⟮I, M; ℝ⟯) (h : ℝ → ℝ) (hf0 : ∀ x, 0 ≤ f x)
    (hξ : ξ = scalarTailCutoffMap ⟨metricScalarAt g, metricScalar_smooth g⟩
      (ContMDiffMap.const 1 + f) (fun x => by change 0 < 1 + f x; linarith [hf0 x]))
    (x : M) (hS : metricScalarAt g x < 3) (hf : 8 < f x) :
    scalarBaseCutoffError g f ξ h x = 0 := by
  let S : C^∞⟮I, M; ℝ⟯ := ⟨metricScalarAt g, metricScalar_smooth g⟩
  let V : C^∞⟮I, M; ℝ⟯ := ContMDiffMap.const 1 + f
  have hV (y : M) : 0 < V y := by change 0 < 1 + f y; linarith [hf0 y]
  have hout : ¬ (Real.sqrt (V x) ≤ S x ∧ S x ≤ 2 * Real.sqrt (V x)) := by
    intro hh
    have hh' : Real.sqrt (1 + f x) ≤ metricScalarAt g x := hh.1
    have hle := low_scalar_transition_potential_le_eight (hf0 x) hh' hS.le
    linarith
  have hz := scalarTailCutoffMap_derivatives_zero_outside_transition g f S V hV x hout
  apply scalarBaseCutoffError_eq_zero
  · simpa only [hξ] using hz.2
  · simpa only [hξ] using hz.1

end Geometry

section Measure
variable {X : Type*} [MeasurableSpace X]

/-- Away from a compact core the scalar-base density is bounded by the
low-scalar density plus the absolute derivative error. -/
theorem scalar_base_pointwise_comparison {S ξ B E : ℝ} (hξ1 : ξ ≤ 1)
    (hone : S ≤ 4 → ξ = 1) (hnegative : 4 < S → ξ * B ≤ 0) :
    ξ * B + (1 - ξ) * (1 - S) + E ≤ (if S ≤ 4 then B else 0) + |E| := by
  by_cases hS : S ≤ 4
  · rw [ite_eq_left hS, hone hS]
    simpa using le_abs_self E
  · rw [ite_eq_right hS]
    have hS' : 4 < S := lt_of_not_ge hS
    have h1 : ξ * B ≤ 0 := hnegative hS'
    have h2 : (1 - ξ) * (1 - S) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith [le_abs_self E]

/-- Integral assembly with explicit, separate integrability obligations for
the signed geometric terms. The core discrepancy is a pointwise envelope,
not an assumed integral inequality. -/
theorem integral_scalar_base_density_le (μ : Measure X)
    (S ξ B E w G : X → ℝ) (K : Set X)
    (hS : Measurable S) (hw : ∀ x, 0 ≤ w x)
    (hξB : Integrable (fun x => ξ x * B x * w x) μ)
    (hconstant : Integrable (fun x => (1 - ξ x) * (1 - S x) * w x) μ)
    (hE : Integrable (fun x => E x * w x) μ)
    (hB : IntegrableOn (fun x => B x * w x) {x | S x ≤ 4} μ)
    (hG : Integrable (fun x => K.indicator G x * w x) μ)
    (hcore : ∀ x ∈ K, ξ x * B x + (1 - ξ x) * (1 - S x) ≤
      (if S x ≤ 4 then B x else 0) + G x)
    (hexterior : ∀ x ∉ K, 0 ≤ ξ x ∧ ξ x ≤ 1 ∧
      (S x ≤ 4 → ξ x = 1) ∧ (4 < S x → ξ x * B x ≤ 0)) :
    Integrable (fun x => (ξ x * B x + (1 - ξ x) * (1 - S x) + E x) * w x) μ ∧
    (∫ x, (ξ x * B x + (1 - ξ x) * (1 - S x) + E x) * w x ∂μ) ≤
      (∫ x in {x | S x ≤ 4}, B x * w x ∂μ) +
      (∫ x, K.indicator G x * w x ∂μ) + (∫ x, |E x| * w x ∂μ) := by
  have hlow : MeasurableSet {x | S x ≤ 4} := measurableSet_le hS measurable_const
  have hi := (hξB.add hconstant).add hE
  have hid : (fun x => ξ x * B x * w x + (1 - ξ x) * (1 - S x) * w x + E x * w x) =
      (fun x => (ξ x * B x + (1 - ξ x) * (1 - S x) + E x) * w x) := by
    funext x; ring
  change Integrable (fun x => ξ x * B x * w x + (1 - ξ x) * (1 - S x) * w x + E x * w x) μ at hi
  rw [hid] at hi
  have heabs : Integrable (fun x => |E x| * w x) μ := by
    simpa only [abs_mul, abs_of_nonneg (hw _)] using hE.abs
  have hlo := hB.integrable_indicator hlow
  have hpoint (x : X) :
      (ξ x * B x + (1 - ξ x) * (1 - S x) + E x) * w x ≤
      {y | S y ≤ 4}.indicator (fun y => B y * w y) x +
        K.indicator G x * w x + |E x| * w x := by
    have hh : ξ x * B x + (1 - ξ x) * (1 - S x) + E x ≤
        (if S x ≤ 4 then B x else 0) + K.indicator G x + |E x| := by
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        linarith [hcore x hx, le_abs_self (E x)]
      · rw [indicator_of_notMem hx, add_zero]
        obtain ⟨_, h1, hone, hneg⟩ := hexterior x hx
        exact scalar_base_pointwise_comparison h1 hone hneg
    have hh' := mul_le_mul_of_nonneg_right hh (hw x)
    convert hh' using 1
    split_ifs <;> simp_all [indicator_of_mem, indicator_of_notMem] <;> ring
  refine ⟨hi, ?_⟩
  have hcomp := integral_mono hi ((hlo.add hG).add heabs) hpoint
  have hadd := integral_add (hlo.add hG) heabs
  have hadd' := integral_add hlo hG
  change (∫ x, {y | S y ≤ 4}.indicator (fun y => B y * w y) x +
    K.indicator G x * w x + |E x| * w x ∂μ) = _ at hadd
  change (∫ x, {y | S y ≤ 4}.indicator (fun y => B y * w y) x +
    K.indicator G x * w x ∂μ) = _ at hadd'
  simp only [Pi.add_apply] at hadd hadd'
  rw [hadd', integral_indicator hlow] at hadd
  exact hcomp.trans_eq hadd

/-- Reconstruct the full cutoff error from its high-scalar part and a
fixed integrable core. This keeps the low-scalar multiplier correction. -/
theorem integrated_error_of_high_scalar_and_core (μ : Measure X)
    (S E w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hhigh : Integrable (fun x => {y | 3 ≤ S y}.indicator E x * w x) μ)
    (hcore : Integrable (fun x => {y | S y < 3}.indicator E x * w x) μ) :
    Integrable (fun x => E x * w x) μ ∧
      (∫ x, |E x| * w x ∂μ) =
        (∫ x, |{y | 3 ≤ S y}.indicator E x| * w x ∂μ) +
        (∫ x, |{y | S y < 3}.indicator E x| * w x ∂μ) := by
  have heq (x : X) : E x * w x =
      {y | 3 ≤ S y}.indicator E x * w x +
      {y | S y < 3}.indicator E x * w x := by
    by_cases hx : 3 ≤ S x
    · simp [Set.indicator, hx, not_lt.mpr hx]
    · simp [Set.indicator, hx, lt_of_not_ge hx]
  have hi : Integrable (fun x => E x * w x) μ := by
    have hh := hhigh.add hcore
    change Integrable (fun x => {y | 3 ≤ S y}.indicator E x * w x +
      {y | S y < 3}.indicator E x * w x) μ at hh
    simpa only [← heq] using hh
  have ha : (fun x => |E x| * w x) = fun x =>
      |{y | 3 ≤ S y}.indicator E x| * w x +
      |{y | S y < 3}.indicator E x| * w x := by
    funext x
    by_cases hx : 3 ≤ S x
    · simp [Set.indicator, hx, not_lt.mpr hx]
    · simp [Set.indicator, hx, lt_of_not_ge hx]
  refine ⟨hi, ?_⟩
  rw [ha]
  apply integral_add
  · simpa only [abs_mul, abs_of_nonneg (hw _)] using hhigh.abs
  · simpa only [abs_mul, abs_of_nonneg (hw _)] using hcore.abs

end Measure
section CompactCore
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]

/-- A low-scalar error supported in a fixed compact potential core has a
uniform Gaussian L¹ bound. The support condition follows from vanishing
cutoff derivatives off the scalar transition. -/
theorem gaussian_low_scalar_core_error (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (f S E : X → ℝ) (hf : Measurable f) (hS : Measurable S)
    (hf0 : ∀ x, 0 ≤ f x) (hE : Continuous E) {K : Set X} (hK : IsCompact K)
    (hzero : ∀ x, S x < 3 → x ∉ K → E x = 0) {T : ℝ} (hT : 0 < T) :
    Integrable (fun x => {y | S y < 3}.indicator E x * gaussianWeight f T x) μ ∧
      (∫ x, |{y | S y < 3}.indicator E x| * gaussianWeight f T x ∂μ) ≤
      ∫ x, |(K ∩ {y | S y < 3}).indicator E x| ∂μ := by
  have hm : MeasurableSet (K ∩ {y | S y < 3}) :=
    hK.measurableSet.inter (measurableSet_lt hS measurable_const)
  have heq : {y | S y < 3}.indicator E = (K ∩ {y | S y < 3}).indicator E := by
    funext x
    by_cases hs : S x < 3
    · by_cases hk : x ∈ K
      · simp [Set.indicator, hs, hk]
      · simp [Set.indicator, hs, hk, hzero x hs hk]
    · simp [Set.indicator, hs]
  rw [heq]
  exact gaussian_compact_core_bound μ f E hf hf0 hE hK hm inter_subset_left hT
/-- The exact full error inherits the high-scalar temperature saving;
the low-scalar correction contributes only a fixed compact-core constant. -/
theorem integrated_full_scalar_error_bound (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (f S E : X → ℝ) (hf : Measurable f) (hS : Measurable S)
    (hf0 : ∀ x, 0 ≤ f x) (hE : Continuous E) {K : Set X} (hK : IsCompact K)
    (hzero : ∀ x, S x < 3 → x ∉ K → E x = 0) {p D : ℝ}
    (hp : p ≤ 1) (hD : 0 < D)
    (hhigh : ∀ T : ℝ, 1 ≤ T →
      Integrable (fun x => {y | 3 ≤ S y}.indicator E x * gaussianWeight f T x) μ ∧
      (∫ x, |{y | 3 ≤ S y}.indicator E x| * gaussianWeight f T x ∂μ) ≤
        D * T ^ (1 - p / 4)) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      Integrable (fun x => E x * gaussianWeight f T x) μ ∧
      (∫ x, |E x| * gaussianWeight f T x ∂μ) ≤ C * T ^ (1 - p / 4) := by
  let L := ∫ x, |(K ∩ {y | S y < 3}).indicator E x| ∂μ
  refine ⟨D + |L| + 1, by positivity, ?_⟩
  intro T hT
  have hTp : 0 < T := by linarith
  obtain ⟨hlo, hlob⟩ := gaussian_low_scalar_core_error μ f S E hf hS hf0 hE hK hzero hTp
  obtain ⟨hhi, hhib⟩ := hhigh T hT
  obtain ⟨hi, heq⟩ := integrated_error_of_high_scalar_and_core μ S E
    (gaussianWeight f T) (fun x => (Real.exp_pos _).le) hhi hlo
  refine ⟨hi, ?_⟩
  rw [heq]
  have hpow : 1 ≤ T ^ (1 - p / 4) := Real.one_le_rpow hT (by linarith)
  have hL : (∫ x, |{y | S y < 3}.indicator E x| * gaussianWeight f T x ∂μ) ≤ |L| :=
    hlob.trans (le_abs_self L)
  nlinarith [mul_le_mul_of_nonneg_left hpow (abs_nonneg L)]
end CompactCore
end RicciFlow.VolumeDichotomy
