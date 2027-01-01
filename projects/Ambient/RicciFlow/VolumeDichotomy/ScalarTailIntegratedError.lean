/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ScalarTailError
import RicciFlow.VolumeDichotomy.ScalarTailSoliton
import RicciFlow.VolumeDichotomy.TransitionMoment

/-! # Integration of the actual scalar cutoff error

Source: `VolumeDichotomy02.tex`, §3, `eq:scalar-cut` and the last paragraph
of the proof of `lem:tail`. Pointwise cutoff error is combined with the
proved Li–Wang transition moment. This does not assert the integrated
product identity or remove exterior integration-by-parts cutoffs.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

section Measure
variable {X : Type*} [MeasurableSpace X]

/-- Sublevel scalar moments give an integrable Gaussian domination for any
measurable transition error. Both absolute integrability and the uniform
temperature power are derived, rather than assumed. -/
theorem gaussian_transition_error_of_sublevel_moment
    (μ : Measure X) (f S E : X → ℝ) (hf : Measurable f) (hS : Measurable S)
    (hE : Measurable E) (hf0 : ∀ x, 0 ≤ f x) {m : ℝ} (hm : 0 < m)
    (hlower : ∀ x, m ≤ S x)
    (hmoment : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      IntegrableOn (fun x => S x ^ (2 - ε)) {x | f x ≤ t} μ ∧
      (∫ x in {x | f x ≤ t}, S x ^ (2 - ε) ∂μ) ≤ C * (1 + t) ^ (1 + ε))
    {p C : ℝ} (hp : 0 < p) (hp1 : p < 1) (hC : 0 ≤ C)
    (hzero : ∀ x, ¬ Real.sqrt (1 + f x) ≤ S x → E x = 0)
    (hbound : ∀ x, Real.sqrt (1 + f x) ≤ S x → |E x| ≤ C * S x ^ (2 - p)) :
    ∃ D : ℝ, 0 < D ∧ ∀ T : ℝ, 1 ≤ T →
      Integrable (fun x => E x * gaussianWeight f T x) μ ∧
      (∫ x, |E x| * gaussianWeight f T x ∂μ) ≤ D * T ^ (1 - p / 4) := by
  obtain ⟨K, hK, hmomentT⟩ := gaussian_transition_moment_of_sublevel_moment
    μ f S hf hS hf0 hm hlower hmoment hp hp1
  refine ⟨C * K + 1, by positivity, ?_⟩
  intro T hT
  let R := {x | Real.sqrt (1 + f x) ≤ S x}
  let v := fun x => S x ^ (2 - p) * gaussianWeight f T x
  let u := fun x => E x * gaussianWeight f T x
  have hRm : MeasurableSet R := measurableSet_le
    (Real.continuous_sqrt.measurable.comp (measurable_const.add hf)) hS
  have hv : Integrable (R.indicator v) μ := (hmomentT T hT).1.integrable_indicator hRm
  have hw (x : X) : 0 ≤ gaussianWeight f T x := (Real.exp_pos _).le
  have hum : AEStronglyMeasurable u μ :=
    (hE.mul (Real.measurable_exp.comp (hf.neg.div_const T))).aestronglyMeasurable
  have hdom (x : X) : |u x| ≤ C * R.indicator v x := by
    dsimp only [u]
    rw [abs_mul, abs_of_nonneg (hw x)]
    by_cases hx : x ∈ R
    · rw [indicator_of_mem hx]
      exact (mul_le_mul_of_nonneg_right (hbound x hx) (hw x)).trans_eq (by dsimp [v]; ring)
    · rw [indicator_of_notMem hx, hzero x hx]
      simp
  have hui : Integrable u μ := (hv.const_mul C).mono' hum
    (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using hdom x))
  have huabs : (fun x => |E x| * gaussianWeight f T x) = fun x => |u x| := by
    funext x
    simp only [u, abs_mul, abs_of_nonneg (hw x)]
  refine ⟨hui, ?_⟩
  rw [huabs]
  calc
    (∫ x, |u x| ∂μ) ≤ ∫ x, C * R.indicator v x ∂μ :=
      integral_mono hui.abs (hv.const_mul C) hdom
    _ = C * ∫ x in R, v x ∂μ := by rw [integral_const_mul, integral_indicator hRm]
    _ ≤ C * (K * T ^ (1 - p / 4)) :=
      mul_le_mul_of_nonneg_left (hmomentT T hT).2 hC
    _ ≤ (C * K + 1) * T ^ (1 - p / 4) := by
      nlinarith [Real.rpow_nonneg (show 0 ≤ T by linarith) (1 - p / 4)]

/-- Any fixed integrable core correction costs a bounded amount uniformly
in positive temperature. In particular this applies to bounded corrections
supported in a compact set of finite volume. -/
theorem gaussian_integrable_core_bound (μ : Measure X) (f G : X → ℝ)
    (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hG : Integrable G μ)
    {T : ℝ} (hT : 0 < T) :
    Integrable (fun x => G x * gaussianWeight f T x) μ ∧
      (∫ x, |G x| * gaussianWeight f T x ∂μ) ≤ ∫ x, |G x| ∂μ := by
  have hw0 (x : X) : 0 ≤ gaussianWeight f T x := (Real.exp_pos _).le
  have hw1 (x : X) : gaussianWeight f T x ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hf0 x)) hT.le)
  have hwmeas : Measurable (gaussianWeight f T) :=
    Real.measurable_exp.comp (hf.neg.div_const T)
  have hdom (x : X) : |G x * gaussianWeight f T x| ≤ |G x| := by
    rw [abs_mul, abs_of_nonneg (hw0 x)]
    exact mul_le_of_le_one_right (abs_nonneg _) (hw1 x)
  have hi : Integrable (fun x => G x * gaussianWeight f T x) μ := hG.abs.mono'
    (hG.aestronglyMeasurable.mul hwmeas.aestronglyMeasurable)
    (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using hdom x))
  refine ⟨hi, ?_⟩
  have heq : (fun x => |G x| * gaussianWeight f T x) =
      fun x => |G x * gaussianWeight f T x| := by
    funext x
    rw [abs_mul, abs_of_nonneg (hw0 x)]
  rw [heq]
  exact integral_mono hi.abs hG.abs hdom

end Measure

section CompactCore
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]

/-- A continuous error restricted to any measurable part of a fixed compact
core is automatically integrable and costs O(1) in the Gaussian pairing. -/
theorem gaussian_compact_core_bound (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (f G : X → ℝ) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hG : Continuous G)
    {K A : Set X} (hK : IsCompact K) (hA : MeasurableSet A) (hAK : A ⊆ K)
    {T : ℝ} (hT : 0 < T) :
    Integrable (fun x => A.indicator G x * gaussianWeight f T x) μ ∧
      (∫ x, |A.indicator G x| * gaussianWeight f T x ∂μ) ≤ ∫ x, |A.indicator G x| ∂μ := by
  have hi : Integrable (A.indicator G) μ :=
    ((hG.continuousOn.integrableOn_compact hK).mono_set hAK).integrable_indicator hA
  exact gaussian_integrable_core_bound μ f (A.indicator G) hf hf0 hi hT

end CompactCore

/-- The lower-scalar part of the transition lies in the fixed potential
sublevel eight. Thus only a fixed compact core is excluded by the exact
power-tail integration below. -/
theorem low_scalar_transition_potential_le_eight {S f : ℝ} (hf : 0 ≤ f)
    (hlo : Real.sqrt (1 + f) ≤ S) (hS : S ≤ 3) : f ≤ 8 := by
  have hroot := Real.sq_sqrt (show 0 ≤ 1 + f by linarith)
  have hroot0 := Real.sqrt_nonneg (1 + f)
  nlinarith


section Geometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual two terms in `eq:scalar-cut`, with the power-tail multiplier. -/
def scalarTailCutoffError (g : SmoothRiemannianMetric I M)
    (f S ξ : C^∞⟮I, M; ℝ⟯) (p C : ℝ) (x : M) : ℝ :=
  -(C * S x ^ (-p) * S x / 2 - 1) * weightedLaplacian g f ξ x -
    (C * S x ^ (-p)) * g.inner x (gradientFun g S x) (gradientFun g ξ x)

omit [SigmaCompactSpace M] in
private theorem continuous_scalarTailCutoffError (g : SmoothRiemannianMetric I M)
    (f S ξ : C^∞⟮I, M; ℝ⟯) (p C : ℝ) (hSpos : ∀ x, 0 < S x) :
    Continuous (scalarTailCutoffError g f S ξ p C) := by
  have hp : ContMDiff I 𝓘(ℝ) ∞ (fun x => S x ^ (-p)) := fun x =>
    (Real.contDiffAt_rpow_const_of_ne (p := -p) (hSpos x).ne').comp_contMDiffAt
      (S.contMDiff x)
  have hi : (fun x => g.inner x (gradientFun g S x) (gradientFun g ξ x)) =
      fun x => (weightedLaplacian g f (S * ξ) x - S x * weightedLaplacian g f ξ x -
        ξ x * weightedLaplacian g f S x) / 2 := by
    funext x
    have hh := weightedLaplacian_mul g f S ξ x
    simp only [Connection.gradient_eq_gradFun] at ⊢
    linarith
  have hic : Continuous (fun x => g.inner x (gradientFun g S x) (gradientFun g ξ x)) := by
    rw [hi]
    exact (((weightedLaplacian_contMDiff g f (S * ξ)).continuous.sub
      (S.contMDiff.continuous.mul (weightedLaplacian_contMDiff g f ξ).continuous)).sub
      (ξ.contMDiff.continuous.mul (weightedLaplacian_contMDiff g f S).continuous)).div_const 2
  exact (((((continuous_const.mul hp.continuous).mul S.contMDiff.continuous).div_const 2).sub
    continuous_const).neg.mul (weightedLaplacian_contMDiff g f ξ).continuous).sub
      ((continuous_const.mul hp.continuous).mul hic)

/-- The part where the actual multiplier is already its exact power tail. -/
def highScalarTailCutoffError (g : SmoothRiemannianMetric I M)
    (f S ξ : C^∞⟮I, M; ℝ⟯) (p C : ℝ) : M → ℝ :=
  {x | 3 ≤ S x}.indicator (scalarTailCutoffError g f S ξ p C)

/-- The actual normalized-shrinker cutoff error is absolutely Gaussian
integrable and has the manuscript's sublinear temperature power. Scalar
derivative estimates are only needed on the high-scalar transition. -/
theorem exists_integrated_normalized_scalar_tail_cutoff_error
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (hLW : LiWangMomentStatement g f) {m p C A B : ℝ} (hm : 0 < m)
    (hlower : ∀ x, m ≤ metricScalarAt g x) (hp : 0 < p) (hp1 : p < 1)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hscalarDeriv : ∀ x, 3 ≤ metricScalarAt g x →
      Real.sqrt (1 + f x) ≤ metricScalarAt g x →
      metricScalarAt g x ≤ 2 * Real.sqrt (1 + f x) →
      Real.sqrt (normGradSqFun g (metricScalarAt g) x) ≤
        A * metricScalarAt g x * Real.sqrt (metricScalarAt g x) ∧
      |weightedLaplacian g f ⟨metricScalarAt g, metricScalar_smooth g⟩ x| ≤
        B * metricScalarAt g x ^ 2) :
    let S : C^∞⟮I, M; ℝ⟯ := ⟨metricScalarAt g, metricScalar_smooth g⟩
    ∃ ξ : C^∞⟮I, M; ℝ⟯, ∃ D : ℝ, 0 < D ∧
      (∀ x, ξ x = scalarTailCutoff (metricScalarAt g x / Real.sqrt (1 + f x))) ∧
      ∀ T : ℝ, 1 ≤ T →
        Integrable (fun x => highScalarTailCutoffError g f S ξ p C x *
          gaussianWeight (f : M → ℝ) T x) (riemannianVolumeMeasure I M g) ∧
        (∫ x, |highScalarTailCutoffError g f S ξ p C x| * gaussianWeight (f : M → ℝ) T x
          ∂riemannianVolumeMeasure I M g) ≤ D * T ^ (1 - p / 4) := by
  let S : C^∞⟮I, M; ℝ⟯ := ⟨metricScalarAt g, metricScalar_smooth g⟩
  have hSpos (x : M) : 0 < S x := hm.trans_le (hlower x)
  have hscalar (x : M) : 0 ≤ metricScalarAt g x := (hSpos x).le
  have hf0 (x : M) : 0 ≤ f x := by
    have hh := hn.2.2 x
    linarith [normGradSqFun_nonneg g f x, hscalar x]
  let V : C^∞⟮I, M; ℝ⟯ := ContMDiffMap.const 1 + f
  have hV (x : M) : 0 < V x := by change 0 < 1 + f x; linarith [hf0 x]
  obtain ⟨ξ, K, hK, hξ, hξbounds⟩ := exists_normalized_shrinker_scalar_tail_cutoff
    hn hdim hscalar hA hB
  have hξeq : ξ = scalarTailCutoffMap S V hV := by
    apply ContMDiffMap.ext
    intro x
    exact (hξ x).trans (scalarTailCutoffMap_eq S V hV x).symm
  let E := highScalarTailCutoffError g f S ξ p C
  let Cerr := K * (C / 2 + 1) + C * A * K
  have hCerr : 0 ≤ Cerr := by dsimp [Cerr]; positivity
  have hEmeas : Measurable E :=
    (continuous_scalarTailCutoffError g f S ξ p C hSpos).measurable.indicator
      (measurableSet_le measurable_const S.contMDiff.continuous.measurable)
  have hrawzero (x : M)
      (hx : ¬ (Real.sqrt (1 + f x) ≤ S x ∧ S x ≤ 2 * Real.sqrt (1 + f x))) :
      scalarTailCutoffError g f S ξ p C x = 0 := by
    have hz := scalarTailCutoffMap_derivatives_zero_outside_transition g f S V hV x hx
    simp only [scalarTailCutoffError, hξeq, hz.1, hz.2, map_zero, mul_zero, sub_self]
  have hzero (x : M) (hx : ¬ Real.sqrt (1 + f x) ≤ S x) : E x = 0 := by
    dsimp [E, highScalarTailCutoffError]
    by_cases h3 : 3 ≤ S x
    · rw [indicator_of_mem (show x ∈ {y | 3 ≤ S y} from h3)]
      exact hrawzero x (fun h => hx h.1)
    · exact indicator_of_notMem (show x ∉ {y | 3 ≤ S y} from h3) _
  have hbound (x : M) (hx : Real.sqrt (1 + f x) ≤ S x) :
      |E x| ≤ Cerr * S x ^ (2 - p) := by
    by_cases h3 : 3 ≤ S x
    · change |{y | 3 ≤ S y}.indicator (scalarTailCutoffError g f S ξ p C) x| ≤ _
      rw [indicator_of_mem (show x ∈ {y | 3 ≤ S y} from h3)]
      by_cases hhi : S x ≤ 2 * Real.sqrt (1 + f x)
      · obtain ⟨hgrad, hlap⟩ := hscalarDeriv x h3 hx hhi
        obtain ⟨hξgrad, hξlap⟩ := hξbounds x hx hhi hgrad hlap
        exact scalar_tail_cutoff_error_abs_le g f S ξ x hp1.le hC hA
          (by linarith) hgrad hξgrad hξlap
      · rw [hrawzero x (fun h => hhi h.2), abs_zero]
        exact mul_nonneg hCerr (Real.rpow_nonneg (hSpos x).le _)
    · simp only [E, highScalarTailCutoffError,
        indicator_of_notMem (show x ∉ {y | 3 ≤ S y} from h3), abs_zero]
      exact mul_nonneg hCerr (Real.rpow_nonneg (hSpos x).le _)
  obtain ⟨D, hD, hDT⟩ := gaussian_transition_error_of_sublevel_moment
    (riemannianVolumeMeasure I M g) (f : M → ℝ) (S : M → ℝ) E
    f.contMDiff.continuous.measurable S.contMDiff.continuous.measurable hEmeas hf0
    hm hlower hLW hp hp1 hCerr hzero hbound
  exact ⟨ξ, D, hD, hξ, hDT⟩

end Geometry

end RicciFlow.VolumeDichotomy
