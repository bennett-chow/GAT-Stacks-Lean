/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.RicciLimit.OriginalGramSequenceBounds
import RicciFlow.CheegerNaber2015.Splitting.Component
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Elliptic.OpenBallLastHessianLimit

/-! Actual local Gram limits yield all component splitting conditions. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ProbabilityTheory ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian Tensor0SBundle
  Integral.Measure Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

private theorem setIntegral_le_mul_mass_of_cond_lintegral_le
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (U : Set X)
    (hm0 : μ U ≠ 0) (hmfin : μ U ≠ ⊤) {q : X → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hq : AEStronglyMeasurable q (μ.restrict U)) (hq0 : 0 ≤ᵐ[μ.restrict U] q)
    (h : (∫⁻ x, ENNReal.ofReal (q x) ∂μ[|U]) ≤ ENNReal.ofReal c) :
    (∫ x in U, q x ∂μ) ≤ c * μ.real U := by
  have hh := mul_le_mul_right h (μ U)
  rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel hm0 hmfin, one_mul] at hh
  rw [integral_eq_lintegral_of_nonneg_ae hq0 hq]
  have ht : μ U * ENNReal.ofReal c ≠ ⊤ := ENNReal.mul_ne_top hmfin ENNReal.ofReal_ne_top
  have hr := ENNReal.toReal_mono ht hh
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, measureReal_def,
    mul_comm] using hr

/-- On varying original complete manifolds, local harmonicity, vanishing Ricci
 defects, local component bounds and vanishing first Gram errors imply actual
component splitting at every fixed radius and every positive tolerance.
Sharp pointwise gradient bounds, squared Gram errors and Hessian decay are outputs. -/
theorem eventually_componentSplitting_of_local_gram_limits
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E)
    (κ : ℕ → ℝ) (hκ : ∀ i, 0 ≤ κ i) (hκzero : Tendsto κ atTop (𝓝 0))
    {k : ℕ} (u : ∀ i, Fin k → M i → ℝ)
    (hgeom : ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) R) (-κ i) ∧
      (∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u i a) (riemannianBallOf (g i) (o i) R)) ∧
      ∀ a x, x ∈ riemannianBallOf (g i) (o i) R →
        laplacian (LeviCivita (g i)) (g i) (u i a) x = 0)
    (hbound : ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop,
      ∀ a x, x ∈ riemannianBallOf (g i) (o i) R →
        Real.sqrt ((g i).inner x (gradFun (g i) (u i a) x)
          (gradFun (g i) (u i a) x)) ≤ C) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    (∀ R : ℝ, 0 < R → ∀ a b, Tendsto (fun i => ∫⁻ x, ENNReal.ofReal
      |(g i).inner x (gradFun (g i) (u i a) x) (gradFun (g i) (u i b) x) -
        if a = b then 1 else 0|
      ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) R])
        atTop (𝓝 0)) →
    ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      IsComponentSplittingOnBall (g i) (u i) (o i) R ε := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hGram
  let vol := fun i => riemannianVolumeMeasure I (M i) (g i)
  let ball := fun i R => riemannianBallOf (g i) (o i) R
  let e := fun i a b x => (g i).inner x (gradFun (g i) (u i a) x)
    (gradFun (g i) (u i b) x) - if a = b then (1 : ℝ) else 0
  have hsq (R : ℝ) (hR : 0 < R) (a b : Fin k) :
      Tendsto (fun i => ∫⁻ x, ENNReal.ofReal (e i a b x ^ 2)
        ∂(vol i)[|ball i R]) atTop (𝓝 0) := by
    obtain ⟨C, hC, hbound⟩ := hbound R hR
    let D := C ^ 2 + 1
    have hD : 0 ≤ D := by dsimp [D]; positivity
    have ht := ENNReal.Tendsto.const_mul (hGram R hR a b)
      (Or.inr (ENNReal.ofReal_ne_top : ENNReal.ofReal D ≠ ⊤))
    rw [mul_zero] at ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => bot_le)
    filter_upwards [hbound] with i hi
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    apply ProbabilityTheory.ae_cond_of_forall_mem
      (isOpen_lt (continuous_riemannianEDist (g i) (o i)) continuous_const).measurableSet
    intro x hx
    have hab : |(g i).inner x (gradFun (g i) (u i a) x)
        (gradFun (g i) (u i b) x)| ≤ C ^ 2 := by
      calc
        _ ≤ Real.sqrt ((g i).inner x (gradFun (g i) (u i a) x)
              (gradFun (g i) (u i a) x)) *
            Real.sqrt ((g i).inner x (gradFun (g i) (u i b) x)
              (gradFun (g i) (u i b) x)) := abs_inner_le_sqrt_mul_sqrt (g i) x _ _
        _ ≤ C * C := mul_le_mul (hi a x hx) (hi b x hx) (Real.sqrt_nonneg _) hC
        _ = C ^ 2 := (pow_two C).symm
    have herr : |e i a b x| ≤ D := by
      have hh := abs_sub ( (g i).inner x (gradFun (g i) (u i a) x)
        (gradFun (g i) (u i b) x)) (if a = b then (1 : ℝ) else 0)
      have hc : |if a = b then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
      dsimp only [e, D]
      linarith
    rw [← ENNReal.ofReal_mul hD]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [abs_nonneg (e i a b x), sq_abs (e i a b x)]
  have hdata (R : ℝ) (hR : 0 < R) (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ i in atTop,
      (∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u i a) (ball i R)) ∧
      (∀ a x, x ∈ ball i R → laplacian (LeviCivita (g i)) (g i) (u i a) x = 0) ∧
      ricciBoundedBelowOn (g i) (ball i R)
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-δ)) ∧
      ∀ a b, (∫ x in ball i R, e i a b x ^ 2 ∂vol i) ≤ δ ^ 2 * (vol i).real (ball i R) := by
    have hN : (0 : ℝ) < ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < Module.finrank ℝ E - 1 by omega)
    have hevent : ∀ᶠ i in atTop, ∀ a b,
        (∫⁻ x, ENNReal.ofReal (e i a b x ^ 2) ∂(vol i)[|ball i R]) <
          ENNReal.ofReal (δ ^ 2) := by
      apply eventually_all.mpr
      intro a
      apply eventually_all.mpr
      intro b
      exact (hsq R hR a b).eventually_lt_const (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hδ))
    filter_upwards [hgeom R hR, hevent,
      hκzero.eventually_lt_const (mul_pos hN hδ)] with i hi herr hki
    refine ⟨hi.2.1, hi.2.2, ?_, ?_⟩
    · intro x hx z
      exact (mul_le_mul_of_nonneg_right (by linarith :
        ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-δ) ≤ -κ i)
        (metric_inner_self_nonneg (g i) x z)).trans (hi.1 x hx z)
    · intro a b
      have hm := riemannianBall_volume_ne_zero_ne_top (g i) (hg i) (o i) hR
      have hU := isOpen_lt (continuous_riemannianEDist (g i) (o i))
        (continuous_const (y := ENNReal.ofReal R))
      have hc := ((contMDiffOn_inner_gradFun (g i) hU (hi.2.1 a) (hi.2.1 b)).continuousOn.sub
        (continuousOn_const (c := if a = b then (1 : ℝ) else 0))).pow 2
      exact setIntegral_le_mul_mass_of_cond_lintegral_le (vol i) (ball i R)
        hm.1 hm.2 (sq_nonneg δ) (hc.aestronglyMeasurable hU.measurableSet)
        (Eventually.of_forall fun x => sq_nonneg _) (herr a b).le
  have hsharp := (original_gram_errors_give_local_gradient_and_vector_lipschitz_bounds
    M g hg o hn u hdata).1
  have hhess (R : ℝ) (hR : 0 < R) (a : Fin k) :
      Tendsto (fun i => ∫⁻ x, ENNReal.ofReal
        (normSq0S (g i) x 2 (hessTensorAt (g i) (u i a) x))
        ∂(vol i)[|ball i R]) atTop (𝓝 0) := by
    apply tendsto_hessian_zero_of_eventual_open_ball_gradient_oscillation
      M g hg o hn hR κ hκ hκzero (fun i => u i a)
    · filter_upwards [hgeom (5 * R) (by positivity)] with i hi
      exact ⟨hi.1, hi.2.1 a, hi.2.2 a⟩
    · simpa only [ite_true] using hGram (5 * R) (by positivity) a a
  intro R hR ε hε
  have hG : ∀ᶠ i in atTop, ∀ a b,
      (∫⁻ x, ENNReal.ofReal (e i a b x ^ 2) ∂(vol i)[|ball i R]) <
        ENNReal.ofReal (ε ^ 2) := by
    apply eventually_all.mpr
    intro a
    apply eventually_all.mpr
    intro b
    exact (hsq R hR a b).eventually_lt_const (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε))
  have hH : ∀ᶠ i in atTop, ∀ a, ENNReal.ofReal (R ^ 2) *
      (∫⁻ x, ENNReal.ofReal (normSq0S (g i) x 2 (hessTensorAt (g i) (u i a) x))
        ∂(vol i)[|ball i R]) < ENNReal.ofReal (ε ^ 2) := by
    apply eventually_all.mpr
    intro a
    have ht := ENNReal.Tendsto.const_mul (hhess R hR a)
      (Or.inr (ENNReal.ofReal_ne_top : ENNReal.ofReal (R ^ 2) ≠ ⊤))
    rw [mul_zero] at ht
    exact ht.eventually_lt_const (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε))
  filter_upwards [hgeom R hR, hsharp R hR ε hε, hG, hH] with i hi hgrad hGi hHi
  have hm := riemannianBall_volume_ne_zero_ne_top (g i) (hg i) (o i) hR
  exact ⟨hR, hε, hm.1, hm.2, hi.2.1, hi.2.2, hgrad, hGi, hHi⟩
end DifferentialGeometry
