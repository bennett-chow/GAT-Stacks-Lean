/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorH1ProjectionApproximation
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.Dini

/-!
# Native H¹ finite time-test approximation

The same compact trial family approximates compact subsets and C¹ time paths,
including their derivatives. The metric is fixed and endpoint derivatives remain
within the closed time slab. All L² and energy errors use the native completion maps.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem uniform_norm_error (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M)
    (hU : DenseRange (fun n => compactVectorToH1 g (U n)))
    {K : Set (TensorH1Compl g 1 0)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n A => ‖vectorH1Projection g U n A - A‖)
      (fun _ => 0) atTop K := by
  apply Antitone.tendstoUniformlyOn_of_forall_tendsto hK
  · intro n
    exact ((vectorH1Projection g U n).continuous.sub continuous_id).norm.continuousOn
  · intro A _
    simpa only [norm_sub_rev] using vectorH1Projection_error_antitone g U A
  · exact continuousOn_const
  · intro A _
    simpa only [sub_self, norm_zero] using
      ((tendsto_vectorH1Projection g U hU A).sub_const A).norm

private theorem uniform_sq_error (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M)
    (hU : DenseRange (fun n => compactVectorToH1 g (U n)))
    {K : Set (TensorH1Compl g 1 0)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n A => ‖vectorH1Projection g U n A - A‖ ^ 2)
      (fun _ => 0) atTop K := by
  apply Antitone.tendstoUniformlyOn_of_forall_tendsto hK
  · intro n
    exact (((vectorH1Projection g U n).continuous.sub continuous_id).norm.pow 2).continuousOn
  · intro A _ m n hmn
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    simpa only [norm_sub_rev] using vectorH1Projection_error_antitone g U A hmn
  · exact continuousOn_const
  · intro A _
    exact (vectorH1Projection_recovery g U hU A).2.1

/-- The actual H¹ projections converge uniformly on each compact target set. -/
theorem tendstoUniformlyOn_vectorH1Projection (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M)
    (hU : DenseRange (fun n => compactVectorToH1 g (U n)))
    {K : Set (TensorH1Compl g 1 0)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n A => vectorH1Projection g U n A) id atTop K := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (uniform_norm_error g U hU hK) ε hε]
    with n hn A hA
  simpa only [id_eq, dist_eq_norm, zero_sub, norm_neg, norm_norm, norm_sub_rev] using hn A hA

/-- Uniform native approximation also gives uniform approximation through the true L² map. -/
theorem tendstoUniformlyOn_vectorH1Projection_toL2 (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M)
    (hU : DenseRange (fun n => compactVectorToH1 g (U n)))
    {K : Set (TensorH1Compl g 1 0)} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun n A => TensorH1ComplToTensorL2 g 1 0 (vectorH1Projection g U n A))
      (TensorH1ComplToTensorL2 g 1 0) atTop K := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (uniform_norm_error g U hU hK) ε hε]
    with n hn A hA
  have hb : ‖vectorH1Projection g U n A - A‖ < ε := by
    simpa only [dist_zero_left, norm_norm] using hn A hA
  rw [dist_eq_norm, ← map_sub]
  exact lt_of_le_of_lt (norm_vectorH1ToL2_le g _) (by simpa only [norm_sub_rev] using hb)

/-- The completed energy of the error vanishes uniformly on compact sets. -/
theorem tendstoUniformlyOn_vectorH1Projection_energy (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M)
    (hU : DenseRange (fun n => compactVectorToH1 g (U n)))
    {K : Set (TensorH1Compl g 1 0)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n A => vectorH1Energy g (vectorH1Projection g U n A - A))
      (fun _ => 0) atTop K := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (uniform_sq_error g U hU hK) ε hε]
    with n hn A hA
  have hb : ‖vectorH1Projection g U n A - A‖ ^ 2 < ε := by
    simpa only [dist_zero_left, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg ‖vectorH1Projection g U n A - A‖)] using hn A hA
  simpa only [dist_zero_left, Real.norm_eq_abs, abs_of_nonneg (vectorH1Energy_nonneg g _)] using
    lt_of_le_of_lt (vectorH1Energy_le_norm_sq g _) hb

/-- One index bound controls the H¹, true L², and energy errors on a compact set. -/
theorem eventually_vectorH1Projection_errors_lt (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M)
    (hU : DenseRange (fun n => compactVectorToH1 g (U n)))
    {K : Set (TensorH1Compl g 1 0)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ A ∈ K,
      ‖vectorH1Projection g U n A - A‖ < ε ∧
      ‖TensorH1ComplToTensorL2 g 1 0 (vectorH1Projection g U n A - A)‖ < ε ∧
      vectorH1Energy g (vectorH1Projection g U n A - A) < ε := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (uniform_norm_error g U hU hK) ε hε,
    Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_vectorH1Projection_energy g U hU hK) ε hε]
    with n hn he A hA
  have hb : ‖vectorH1Projection g U n A - A‖ < ε := by
    simpa only [dist_zero_left, norm_norm] using hn A hA
  refine ⟨hb, lt_of_le_of_lt (norm_vectorH1ToL2_le g _) hb, ?_⟩
  simpa only [dist_zero_left, Real.norm_eq_abs, abs_of_nonneg (vectorH1Energy_nonneg g _)]
    using he A hA

/-- The actual finite H¹ projection of a completed time path. -/
def vectorH1TimeProjection (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M) (n : ℕ)
    (β : ℝ → TensorH1Compl g 1 0) : ℝ → TensorH1Compl g 1 0 :=
  fun t => vectorH1Projection g U n (β t)

/-- The time-dependent coefficient in the literal finite H¹ span. -/
def vectorH1TimeCoefficient (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M) (n : ℕ)
    (β : ℝ → TensorH1Compl g 1 0) : ℝ → vectorH1CountableSpan g U n :=
  fun t => vectorH1ProjectionCoeff g U n (β t)

/-- The native completed time error. -/
def vectorH1TimeError (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M) (n : ℕ)
    (β : ℝ → TensorH1Compl g 1 0) (t : ℝ) : TensorH1Compl g 1 0 :=
  vectorH1TimeProjection g U n β t - β t

/-- Squared native H¹ time error. -/
def vectorH1TimeH1ErrorSq (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M) (n : ℕ)
    (β : ℝ → TensorH1Compl g 1 0) (t : ℝ) : ℝ := ‖vectorH1TimeError g U n β t‖ ^ 2

/-- Squared error through the true native H¹-to-L² map. -/
def vectorH1TimeL2ErrorSq (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M) (n : ℕ)
    (β : ℝ → TensorH1Compl g 1 0) (t : ℝ) : ℝ :=
  ‖TensorH1ComplToTensorL2 g 1 0 (vectorH1TimeError g U n β t)‖ ^ 2

/-- Completed covariant energy of the time error. -/
def vectorH1TimeEnergyError (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M) (n : ℕ)
    (β : ℝ → TensorH1Compl g 1 0) (t : ℝ) : ℝ :=
  vectorH1Energy g (vectorH1TimeError g U n β t)

/-- Projection and coefficient paths retain the exact within-slab derivative. -/
theorem vectorH1TimeProjection_regular (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M) (a b : ℝ)
    (β β' : ℝ → TensorH1Compl g 1 0)
    (hβ : ContinuousOn β (Icc a b)) (hβ' : ContinuousOn β' (Icc a b))
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt β (β' t) (Icc a b) t) (n : ℕ) :
    ContinuousOn (vectorH1TimeProjection g U n β) (Icc a b) ∧
    ContinuousOn (vectorH1TimeCoefficient g U n β) (Icc a b) ∧
    ContinuousOn (vectorH1TimeProjection g U n β') (Icc a b) ∧
    ContinuousOn (vectorH1TimeCoefficient g U n β') (Icc a b) ∧
    ∀ t ∈ Icc a b,
      HasDerivWithinAt (vectorH1TimeProjection g U n β)
        (vectorH1TimeProjection g U n β' t) (Icc a b) t ∧
      HasDerivWithinAt (vectorH1TimeCoefficient g U n β)
        (vectorH1TimeCoefficient g U n β' t) (Icc a b) t := by
  refine ⟨(vectorH1Projection g U n).continuous.comp_continuousOn hβ,
    (vectorH1ProjectionCoeff g U n).continuous.comp_continuousOn hβ,
    (vectorH1Projection g U n).continuous.comp_continuousOn hβ',
    (vectorH1ProjectionCoeff g U n).continuous.comp_continuousOn hβ', ?_⟩
  intro t ht
  exact ⟨(vectorH1Projection g U n).hasFDerivAt.comp_hasDerivWithinAt t (hd t ht),
    (vectorH1ProjectionCoeff g U n).hasFDerivAt.comp_hasDerivWithinAt t (hd t ht)⟩

/-- One index controls a path and its derivative on the whole closed slab. -/
theorem eventually_vectorH1TimeProjection_errors_lt (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M)
    (hU : DenseRange (fun n => compactVectorToH1 g (U n))) (a b : ℝ)
    (β β' : ℝ → TensorH1Compl g 1 0)
    (hβ : ContinuousOn β (Icc a b)) (hβ' : ContinuousOn β' (Icc a b))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc a b,
      ‖vectorH1TimeError g U n β t‖ < ε ∧ ‖vectorH1TimeError g U n β' t‖ < ε ∧
      ‖TensorH1ComplToTensorL2 g 1 0 (vectorH1TimeError g U n β t)‖ < ε ∧
      ‖TensorH1ComplToTensorL2 g 1 0 (vectorH1TimeError g U n β' t)‖ < ε ∧
      vectorH1TimeEnergyError g U n β t < ε ∧ vectorH1TimeEnergyError g U n β' t < ε := by
  filter_upwards [eventually_vectorH1Projection_errors_lt g U hU
    (isCompact_Icc.image_of_continuousOn hβ) hε,
    eventually_vectorH1Projection_errors_lt g U hU
    (isCompact_Icc.image_of_continuousOn hβ') hε] with n hn hn' t ht
  have h := hn (β t) (mem_image_of_mem β ht)
  have h' := hn' (β' t) (mem_image_of_mem β' ht)
  exact ⟨h.1, h'.1, h.2.1, h'.2.1, h.2.2, h'.2.2⟩

private theorem uniform_zero_of_nonneg_le {α : Type*} {S : Set α}
    {F G : ℕ → α → ℝ} (hG : TendstoUniformlyOn G (fun _ => 0) atTop S)
    (hFG : ∀ n, ∀ x ∈ S, 0 ≤ F n x ∧ F n x ≤ G n x) :
    TendstoUniformlyOn F (fun _ => 0) atTop S := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hG ε hε] with n hn x hx
  have hb : G n x < ε := by
    exact lt_of_le_of_lt (le_abs_self _)
      (by simpa only [dist_zero_left, Real.norm_eq_abs] using hn x hx)
  simpa only [dist_zero_left, Real.norm_eq_abs, abs_of_nonneg (hFG n x hx).1] using
    lt_of_le_of_lt (hFG n x hx).2 hb

/-- All three native time error densities are continuous, integrable and uniformly
vanishing, and their interval integrals tend to zero. -/
theorem vectorH1TimeProjection_error_laws (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M)
    (hU : DenseRange (fun n => compactVectorToH1 g (U n))) {a b : ℝ} (hab : a ≤ b)
    (β : ℝ → TensorH1Compl g 1 0) (hβ : ContinuousOn β (Icc a b)) :
    (∀ n, ContinuousOn (vectorH1TimeH1ErrorSq g U n β) (Icc a b) ∧
      ContinuousOn (vectorH1TimeL2ErrorSq g U n β) (Icc a b) ∧
      ContinuousOn (vectorH1TimeEnergyError g U n β) (Icc a b) ∧
      IntervalIntegrable (vectorH1TimeH1ErrorSq g U n β) volume a b ∧
      IntervalIntegrable (vectorH1TimeL2ErrorSq g U n β) volume a b ∧
      IntervalIntegrable (vectorH1TimeEnergyError g U n β) volume a b ∧
      ∀ t, 0 ≤ vectorH1TimeEnergyError g U n β t) ∧
    TendstoUniformlyOn (fun n => vectorH1TimeH1ErrorSq g U n β) (fun _ => 0) atTop (Icc a b) ∧
    TendstoUniformlyOn (fun n => vectorH1TimeL2ErrorSq g U n β) (fun _ => 0) atTop (Icc a b) ∧
    TendstoUniformlyOn (fun n => vectorH1TimeEnergyError g U n β) (fun _ => 0) atTop (Icc a b) ∧
    Tendsto (fun n => ∫ t in a..b, vectorH1TimeH1ErrorSq g U n β t) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ t in a..b, vectorH1TimeL2ErrorSq g U n β t) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ t in a..b, vectorH1TimeEnergyError g U n β t) atTop (𝓝 0) := by
  have hc n : ContinuousOn (vectorH1TimeError g U n β) (Icc a b) :=
    ((vectorH1Projection g U n).continuous.comp_continuousOn hβ).sub hβ
  have hH n : ContinuousOn (vectorH1TimeH1ErrorSq g U n β) (Icc a b) := (hc n).norm.pow 2
  have hL n : ContinuousOn (vectorH1TimeL2ErrorSq g U n β) (Icc a b) :=
    ((TensorH1ComplToTensorL2 g 1 0).continuous.comp_continuousOn (hc n)).norm.pow 2
  have hE n : ContinuousOn (vectorH1TimeEnergyError g U n β) (Icc a b) :=
    (continuous_vectorH1Energy g).comp_continuousOn (hc n)
  have uH : TendstoUniformlyOn (fun n => vectorH1TimeH1ErrorSq g U n β)
      (fun _ => 0) atTop (Icc a b) := by
    exact ((uniform_sq_error g U hU (isCompact_Icc.image_of_continuousOn hβ)).comp β).mono
      (fun t ht => mem_image_of_mem β ht)
  have uL : TendstoUniformlyOn (fun n => vectorH1TimeL2ErrorSq g U n β)
      (fun _ => 0) atTop (Icc a b) := by
    apply uniform_zero_of_nonneg_le uH
    intro n t _
    exact ⟨sq_nonneg _, (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_vectorH1ToL2_le g _)⟩
  have uE : TendstoUniformlyOn (fun n => vectorH1TimeEnergyError g U n β)
      (fun _ => 0) atTop (Icc a b) := by
    apply uniform_zero_of_nonneg_le uH
    intro n t _
    exact ⟨vectorH1Energy_nonneg g _, vectorH1Energy_le_norm_sq g _⟩
  have integral_limit (f : ℕ → ℝ → ℝ) (hf : ∀ n, ContinuousOn (f n) (Icc a b))
      (hu : TendstoUniformlyOn f (fun _ => 0) atTop (Icc a b)) :
      Tendsto (fun n => ∫ t in a..b, f n t) atTop (𝓝 0) := by
    have hc' : ∀ᶠ n in (atTop : Filter ℕ), ContinuousOn (f n) (uIcc a b) :=
      Eventually.of_forall fun n => by simpa only [uIcc_of_le hab] using hf n
    have hu' : TendstoUniformlyOn f (fun _ => 0) atTop (uIcc a b) := by
      simpa only [uIcc_of_le hab] using hu
    simpa only [intervalIntegral.integral_zero] using
      TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn hc' hu'
  refine ⟨?_, uH, uL, uE, integral_limit _ hH uH, integral_limit _ hL uL,
    integral_limit _ hE uE⟩
  intro n
  exact ⟨hH n, hL n, hE n, (hH n).intervalIntegrable_of_Icc hab,
    (hL n).intervalIntegrable_of_Icc hab, (hE n).intervalIntegrable_of_Icc hab,
    fun t => vectorH1Energy_nonneg g _⟩

/-- The canonical compact realization sends zero completed data to the zero field. -/
@[simp] theorem vectorH1ProjectionField_zero (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M)
    (J : ∀ n, vectorH1CountableSpan g U n →ₗ[ℝ]
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ n v, HasCompactSupport (J n v : ∀ x, TangentSpace I x)) (n : ℕ) :
    vectorH1ProjectionField g U J hJ n 0 = 0 := by
  apply Subtype.ext
  change J n (vectorH1ProjectionCoeff g U n 0) = 0
  simp only [map_zero]

/-- Path coefficients have exactly the canonical compact field and native images. -/
theorem vectorH1TimeProjection_realization (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M)
    (J : ∀ n, vectorH1CountableSpan g U n →ₗ[ℝ]
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ n v, HasCompactSupport (J n v : ∀ x, TangentSpace I x))
    (hF : VectorH1ProjectionFamily g U J hJ) (β : ℝ → TensorH1Compl g 1 0) (n : ℕ) (t : ℝ) :
    (vectorH1ProjectionField g U J hJ n (β t)).val = J n (vectorH1TimeCoefficient g U n β t) ∧
    compactVectorToH1 g (vectorH1ProjectionField g U J hJ n (β t)) =
      vectorH1TimeProjection g U n β t ∧
    TensorH1ComplToTensorL2 g 1 0 (vectorH1TimeProjection g U n β t) =
      compactVectorToL2 g (vectorH1ProjectionField g U J hJ n (β t)) := by
  have hr := compactVectorToH1_vectorH1ProjectionField g U J hJ hF.2.2.2.1 n (β t)
  refine ⟨rfl, hr, ?_⟩
  change TensorH1ComplToTensorL2 g 1 0 (vectorH1Projection g U n (β t)) = _
  rw [← hr, TensorH1ComplToTensorL2_compactVectorToH1]

/-- At any zero time the finite projection, coefficient and compact field are exactly zero. -/
theorem vectorH1TimeProjection_at_zero (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M)
    (J : ∀ n, vectorH1CountableSpan g U n →ₗ[ℝ]
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ n v, HasCompactSupport (J n v : ∀ x, TangentSpace I x))
    (β : ℝ → TensorH1Compl g 1 0) (n : ℕ) {t : ℝ} (ht : β t = 0) :
    vectorH1TimeProjection g U n β t = 0 ∧ vectorH1TimeCoefficient g U n β t = 0 ∧
    vectorH1ProjectionField g U J hJ n (β t) = 0 := by
  simp only [vectorH1TimeProjection, vectorH1TimeCoefficient, ht, map_zero,
    vectorH1ProjectionField_zero, and_self]

/-- Exact zero-set preservation holds with no regularity premise on the path. -/
theorem vectorH1TimeProjection_eqOn_zero (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M)
    (J : ∀ n, vectorH1CountableSpan g U n →ₗ[ℝ]
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ n v, HasCompactSupport (J n v : ∀ x, TangentSpace I x))
    (β : ℝ → TensorH1Compl g 1 0) {s : Set ℝ} (hs : EqOn β 0 s) (n : ℕ) :
    EqOn (vectorH1TimeProjection g U n β) 0 s ∧
    EqOn (vectorH1TimeCoefficient g U n β) 0 s ∧
    EqOn (fun t => vectorH1ProjectionField g U J hJ n (β t)) 0 s := by
  exact ⟨fun t ht => (vectorH1TimeProjection_at_zero g U J hJ β n (hs ht)).1,
    fun t ht => (vectorH1TimeProjection_at_zero g U J hJ β n (hs ht)).2.1,
    fun t ht => (vectorH1TimeProjection_at_zero g U J hJ β n (hs ht)).2.2⟩

/-- Every prescribed zero neighborhood is preserved literally by the finite paths. -/
theorem vectorH1TimeProjection_eventually_zero (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M)
    (J : ∀ n, vectorH1CountableSpan g U n →ₗ[ℝ]
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ n v, HasCompactSupport (J n v : ∀ x, TangentSpace I x))
    (β : ℝ → TensorH1Compl g 1 0) {t : ℝ} (ht : β =ᶠ[𝓝 t] 0) (n : ℕ) :
    vectorH1TimeProjection g U n β =ᶠ[𝓝 t] 0 ∧
    vectorH1TimeCoefficient g U n β =ᶠ[𝓝 t] 0 ∧
    (fun s => vectorH1ProjectionField g U J hJ n (β s)) =ᶠ[𝓝 t] 0 := by
  exact ⟨ht.mono fun _ hs => (vectorH1TimeProjection_at_zero g U J hJ β n hs).1,
    ht.mono fun _ hs => (vectorH1TimeProjection_at_zero g U J hJ β n hs).2.1,
    ht.mono fun _ hs => (vectorH1TimeProjection_at_zero g U J hJ β n hs).2.2⟩

/-- Uniform convergence on each compact subset of the actual completion. -/
def VectorH1CompactUniform (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M) : Prop :=
  ∀ K : Set (TensorH1Compl g 1 0), IsCompact K →
    TendstoUniformlyOn (fun n A => vectorH1Projection g U n A) id atTop K ∧
    TendstoUniformlyOn
      (fun n A => TensorH1ComplToTensorL2 g 1 0 (vectorH1Projection g U n A))
      (TensorH1ComplToTensorL2 g 1 0) atTop K ∧
    TendstoUniformlyOn (fun n A => vectorH1Energy g (vectorH1Projection g U n A - A))
      (fun _ => 0) atTop K ∧
    (∀ n A, 0 ≤ vectorH1Energy g (vectorH1Projection g U n A - A)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ A ∈ K,
      ‖vectorH1Projection g U n A - A‖ < ε ∧
      ‖TensorH1ComplToTensorL2 g 1 0 (vectorH1Projection g U n A - A)‖ < ε ∧
      vectorH1Energy g (vectorH1Projection g U n A - A) < ε

/-- C¹ regularity on the closed slab, retaining within-derivatives at endpoints. -/
def VectorH1TimeRegularity (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M) (a b : ℝ)
    (β β' : ℝ → TensorH1Compl g 1 0) : Prop :=
  ∀ n, ContinuousOn (vectorH1TimeProjection g U n β) (Icc a b) ∧
    ContinuousOn (vectorH1TimeCoefficient g U n β) (Icc a b) ∧
    ContinuousOn (vectorH1TimeProjection g U n β') (Icc a b) ∧
    ContinuousOn (vectorH1TimeCoefficient g U n β') (Icc a b) ∧
    ∀ t ∈ Icc a b,
      HasDerivWithinAt (vectorH1TimeProjection g U n β)
        (vectorH1TimeProjection g U n β' t) (Icc a b) t ∧
      HasDerivWithinAt (vectorH1TimeCoefficient g U n β)
        (vectorH1TimeCoefficient g U n β' t) (Icc a b) t

/-- Exact compact realizations for a path; the same statement is required for its derivative. -/
def VectorH1TimeRealization (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M)
    (J : ∀ n, vectorH1CountableSpan g U n →ₗ[ℝ]
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ n v, HasCompactSupport (J n v : ∀ x, TangentSpace I x))
    (β : ℝ → TensorH1Compl g 1 0) : Prop :=
  ∀ n t,
    (vectorH1ProjectionField g U J hJ n (β t)).val = J n (vectorH1TimeCoefficient g U n β t) ∧
    compactVectorToH1 g (vectorH1ProjectionField g U J hJ n (β t)) =
      vectorH1TimeProjection g U n β t ∧
    TensorH1ComplToTensorL2 g 1 0 (vectorH1TimeProjection g U n β t) =
      compactVectorToL2 g (vectorH1ProjectionField g U J hJ n (β t))

/-- Both path and derivative errors are uniformly small on the same slab. -/
def VectorH1SlabUniform (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M) (a b : ℝ)
    (β β' : ℝ → TensorH1Compl g 1 0) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Icc a b,
    ‖vectorH1TimeError g U n β t‖ < ε ∧ ‖vectorH1TimeError g U n β' t‖ < ε ∧
    ‖TensorH1ComplToTensorL2 g 1 0 (vectorH1TimeError g U n β t)‖ < ε ∧
    ‖TensorH1ComplToTensorL2 g 1 0 (vectorH1TimeError g U n β' t)‖ < ε ∧
    vectorH1TimeEnergyError g U n β t < ε ∧ vectorH1TimeEnergyError g U n β' t < ε

/-- Continuous, integrable and uniformly vanishing time error densities and their integrals. -/
def VectorH1TimeErrorLaws (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M) (a b : ℝ)
    (β : ℝ → TensorH1Compl g 1 0) : Prop :=
  (∀ n, ContinuousOn (vectorH1TimeH1ErrorSq g U n β) (Icc a b) ∧
    ContinuousOn (vectorH1TimeL2ErrorSq g U n β) (Icc a b) ∧
    ContinuousOn (vectorH1TimeEnergyError g U n β) (Icc a b) ∧
    IntervalIntegrable (vectorH1TimeH1ErrorSq g U n β) volume a b ∧
    IntervalIntegrable (vectorH1TimeL2ErrorSq g U n β) volume a b ∧
    IntervalIntegrable (vectorH1TimeEnergyError g U n β) volume a b ∧
    ∀ t, 0 ≤ vectorH1TimeEnergyError g U n β t) ∧
  TendstoUniformlyOn (fun n => vectorH1TimeH1ErrorSq g U n β) (fun _ => 0) atTop (Icc a b) ∧
  TendstoUniformlyOn (fun n => vectorH1TimeL2ErrorSq g U n β) (fun _ => 0) atTop (Icc a b) ∧
  TendstoUniformlyOn (fun n => vectorH1TimeEnergyError g U n β) (fun _ => 0) atTop (Icc a b) ∧
  Tendsto (fun n => ∫ t in a..b, vectorH1TimeH1ErrorSq g U n β t) atTop (𝓝 0) ∧
  Tendsto (fun n => ∫ t in a..b, vectorH1TimeL2ErrorSq g U n β t) atTop (𝓝 0) ∧
  Tendsto (fun n => ∫ t in a..b, vectorH1TimeEnergyError g U n β t) atTop (𝓝 0)

/-- Literal zero sets and zero neighborhoods are preserved for fields and coefficients. -/
def VectorH1TimeZeroPreservation (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M)
    (J : ∀ n, vectorH1CountableSpan g U n →ₗ[ℝ]
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ n v, HasCompactSupport (J n v : ∀ x, TangentSpace I x))
    (β : ℝ → TensorH1Compl g 1 0) : Prop :=
  (∀ s : Set ℝ, EqOn β 0 s → ∀ n,
    EqOn (vectorH1TimeProjection g U n β) 0 s ∧ EqOn (vectorH1TimeCoefficient g U n β) 0 s ∧
    EqOn (fun t => vectorH1ProjectionField g U J hJ n (β t)) 0 s) ∧
  ∀ t, β =ᶠ[𝓝 t] 0 → ∀ n,
    vectorH1TimeProjection g U n β =ᶠ[𝓝 t] 0 ∧ vectorH1TimeCoefficient g U n β =ᶠ[𝓝 t] 0 ∧
    (fun s => vectorH1ProjectionField g U J hJ n (β s)) =ᶠ[𝓝 t] 0

/-- Entire geometry-only native time-test theorem, with one family before all targets. -/
theorem exists_vectorH1TimeTest_family (g : SmoothRiemannianMetric I M) :
  ∃ U : ℕ → compactlySupportedSmoothTangentSections I M,
    ∃ (J : ∀ n, vectorH1CountableSpan g U n →ₗ[ℝ]
        Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
      (hJ : ∀ n v, HasCompactSupport (J n v : ∀ x, TangentSpace I x)),
      VectorH1ProjectionFamily g U J hJ ∧ VectorH1CompactUniform g U ∧
      (∀ β : ℝ → TensorH1Compl g 1 0, VectorH1TimeZeroPreservation g U J hJ β) ∧
      ∀ a b : ℝ, a < b → ∀ β β' : ℝ → TensorH1Compl g 1 0,
        ContinuousOn β (Icc a b) → ContinuousOn β' (Icc a b) →
        (∀ t ∈ Icc a b, HasDerivWithinAt β (β' t) (Icc a b) t) →
        VectorH1TimeRegularity g U a b β β' ∧
        VectorH1TimeRealization g U J hJ β ∧ VectorH1TimeRealization g U J hJ β' ∧
        VectorH1SlabUniform g U a b β β' ∧
        VectorH1TimeErrorLaws g U a b β ∧ VectorH1TimeErrorLaws g U a b β' ∧
        ∀ n,
          (β a = 0 → vectorH1TimeProjection g U n β a = 0 ∧ vectorH1TimeCoefficient g U n β a = 0 ∧
            vectorH1ProjectionField g U J hJ n (β a) = 0) ∧
          (β b = 0 → vectorH1TimeProjection g U n β b = 0 ∧ vectorH1TimeCoefficient g U n β b = 0 ∧
            vectorH1ProjectionField g U J hJ n (β b) = 0) := by
  obtain ⟨U, J, hJ, hF, _⟩ := exists_vectorH1Projection_family g
  refine ⟨U, J, hJ, hF, ?_, ?_, ?_⟩
  · intro K hK
    exact ⟨tendstoUniformlyOn_vectorH1Projection g U hF.1 hK,
      tendstoUniformlyOn_vectorH1Projection_toL2 g U hF.1 hK,
      tendstoUniformlyOn_vectorH1Projection_energy g U hF.1 hK,
      fun _ _ => vectorH1Energy_nonneg g _,
      fun _ hε => eventually_vectorH1Projection_errors_lt g U hF.1 hK hε⟩
  · intro β
    exact ⟨fun _ hs n => vectorH1TimeProjection_eqOn_zero g U J hJ β hs n,
      fun _ ht n => vectorH1TimeProjection_eventually_zero g U J hJ β ht n⟩
  · intro a b hab β β' hβ hβ' hd
    exact ⟨vectorH1TimeProjection_regular g U a b β β' hβ hβ' hd,
      vectorH1TimeProjection_realization g U J hJ hF β,
      vectorH1TimeProjection_realization g U J hJ hF β',
      fun _ hε => eventually_vectorH1TimeProjection_errors_lt g U hF.1 a b β β' hβ hβ' hε,
      vectorH1TimeProjection_error_laws g U hF.1 hab.le β hβ,
      vectorH1TimeProjection_error_laws g U hF.1 hab.le β' hβ',
      fun n => ⟨fun ha => vectorH1TimeProjection_at_zero g U J hJ β n ha,
        fun hb => vectorH1TimeProjection_at_zero g U J hJ β n hb⟩⟩

end DifferentialGeometry.Integral.L2
