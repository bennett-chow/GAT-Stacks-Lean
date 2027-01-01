/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.MeasureTheory.NormalizedReferenceGramLimit
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.RicciLimit.ComponentSplittingLimit
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.ScaledGradientShear
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientExteriorNorm
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientExteriorRegularity
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.LinearAlgebra.LastRowCorrection

/-! Actual reference integrals construct a positive triangular splitting correction. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology ProbabilityTheory ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Integral.Measure Geometry.Riemannian.VolumeComparison Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Actual mixed reference means and the positive wedge reference mean produce
an explicit positive triangular correction of the original harmonic coordinates.
Local prefix Gram limits and centered square oscillations imply every component
splitting condition at every fixed radius. Neither reference averages nor
correction matrices are assumed to converge. -/
theorem eventually_componentSplitting_after_reference_last_correction
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E)
    (κ : ℕ → ℝ) (hκ : ∀ i, 0 ≤ κ i) (hκzero : Tendsto κ atTop (𝓝 0))
    {n : ℕ} (u : ∀ i, Fin n → M i → ℝ) (f : ∀ i, M i → ℝ)
    {C δ : ℝ} (hC : 0 ≤ C) (hδ : δ < 1)
    (hgeom : ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) R) (-κ i) ∧
      (∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u i a) (riemannianBallOf (g i) (o i) R)) ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (f i) (riemannianBallOf (g i) (o i) R) ∧
      (∀ a x, x ∈ riemannianBallOf (g i) (o i) R →
        laplacian (LeviCivita (g i)) (g i) (u i a) x = 0) ∧
      ∀ x ∈ riemannianBallOf (g i) (o i) R,
        laplacian (LeviCivita (g i)) (g i) (f i) x = 0)
    (hbound : ∀ R : ℝ, 0 < R → ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ᶠ i in atTop,
      ∀ x ∈ riemannianBallOf (g i) (o i) R,
        (∀ a, Real.sqrt ((g i).inner x (gradFun (g i) (u i a) x)
          (gradFun (g i) (u i a) x)) ≤ A) ∧
        Real.sqrt ((g i).inner x (gradFun (g i) (f i) x) (gradFun (g i) (f i) x)) ≤ B) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    ∀ (ν ρ : ∀ i, Measure (M i)),
    (∀ i, IsProbabilityMeasure (ν i)) → (∀ i, IsProbabilityMeasure (ρ i)) →
    let μ := fun i R => (riemannianVolumeMeasure I (M i) (g i))[|
      riemannianBallOf (g i) (o i) R]
    let c := fun i a => ∫ x, (g i).inner x (gradFun (g i) (u i a) x)
      (gradFun (g i) (f i) x) ∂ν i
    let F := fun i (x : M i) =>
      letI : RiemannianBundle (TangentSpace I : M i → Type _) := ⟨(g i).toRiemannianMetric⟩
      letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
      letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
      ‖exteriorPower.ιMulti ℝ (n + 1) (show Fin (n + 1) → TangentSpace I x →L[ℝ] ℝ from
        fun a => mfderiv I 𝓘(ℝ, ℝ) (Fin.snoc (α := fun _ => M i → ℝ) (u i) (f i) a) x)‖
    let m := fun i => ∫ x, F i x ∂ρ i
    (∀ᶠ i in atTop, ∀ a, MemLp (fun x => (g i).inner x
      (gradFun (g i) (u i a) x) (gradFun (g i) (f i) x)) 2 (ν i) ∧
      (∫ x, ((g i).inner x (gradFun (g i) (u i a) x)
        (gradFun (g i) (f i) x)) ^ 2 ∂ν i) ≤ C ^ 2) →
    (∀ᶠ i in atTop, Integrable (F i) (ρ i) ∧ (∫ x, |F i x - 1| ∂ρ i) ≤ δ) →
    (∀ R : ℝ, 0 < R → ∀ a b, Tendsto (fun i => ∫⁻ x, ENNReal.ofReal
      |(g i).inner x (gradFun (g i) (u i a) x) (gradFun (g i) (u i b) x) -
        if a = b then 1 else 0| ∂μ i R) atTop (𝓝 0)) →
    (∀ R : ℝ, 0 < R → ∀ a, Tendsto (fun i => ∫⁻ x,
      ‖(g i).inner x (gradFun (g i) (u i a) x) (gradFun (g i) (f i) x) - c i a‖ₑ ^ 2
        ∂μ i R) atTop (𝓝 0)) →
    (∀ R : ℝ, 0 < R → Tendsto (fun i => ∫⁻ x, ‖F i x - m i‖ₑ ^ 2 ∂μ i R)
      atTop (𝓝 0)) →
    ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      (Matrix.lastRowCorrection (c i) (m i)⁻¹).IsLowerTriangular ∧
      (∀ a, 0 < Matrix.lastRowCorrection (c i) (m i)⁻¹ a a) ∧
      IsComponentSplittingOnBall (g i)
        (Fin.snoc (α := fun _ => M i → ℝ) (u i)
          (fun x => (m i)⁻¹ * (f i x - ∑ a, c i a * u i a x))) (o i) R ε := by
  classical
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro ν ρ hν hρ href hrefF hGzero hosc hFosc
  let : ∀ i, IsProbabilityMeasure (ν i) := hν
  let : ∀ i, IsProbabilityMeasure (ρ i) := hρ
  let : ∀ i, RiemannianBundle (fun x : M i => TangentSpace I x) :=
    fun i => ⟨(g i).toRiemannianMetric⟩
  let ball := fun i R => riemannianBallOf (g i) (o i) R
  let vol := fun i => riemannianVolumeMeasure I (M i) (g i)
  let μ := fun i R => (vol i)[|ball i R]
  let v := fun i (x : M i) a => gradFun (g i) (u i a) x
  let w := fun i (x : M i) => gradFun (g i) (f i) x
  let c := fun i a => ∫ x, (g i).inner x (v i x a) (w i x) ∂ν i
  let F := fun i (x : M i) =>
    letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
    letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
    ‖exteriorPower.ιMulti ℝ (n + 1) (show Fin (n + 1) → TangentSpace I x →L[ℝ] ℝ from
      fun a => mfderiv I 𝓘(ℝ, ℝ) (Fin.snoc (α := fun _ => M i → ℝ) (u i) (f i) a) x)‖
  let m := fun i => ∫ x, F i x ∂ρ i
  let h := fun i x => (m i)⁻¹ * (f i x - ∑ a, c i a * u i a x)
  let q := fun i => Fin.snoc (α := fun _ => M i → ℝ) (u i) (h i)
  let z : ∀ (i : ℕ) (x : M i), Fin (n + 1) → TangentSpace I x := fun i x =>
    Fin.snoc (v i x) ((m i)⁻¹ • (w i x - ∑ a, c i a • v i x a))
  let S := (1 - δ)⁻¹
  have hS : 0 ≤ S := inv_nonneg.mpr (by linarith)
  have hU (i : ℕ) (R : ℝ) : IsOpen (ball i R) :=
    isOpen_lt (continuous_riemannianEDist (g i) (o i)) continuous_const
  have hF (i : ℕ) (x : M i) :
      ‖exteriorPower.ιMulti ℝ (n + 1) (Fin.snoc (v i x) (w i x))‖ = F i x := by
    have hh := norm_exterior_gradient_eq_norm_exterior_mfderiv
      (g i) (Fin.snoc (α := fun _ => M i → ℝ) (u i) (f i)) x
    change ‖exteriorPower.ιMulti ℝ (n + 1)
      ((fun b : M i → ℝ => gradFun (g i) b x) ∘
        Fin.snoc (α := fun _ => M i → ℝ) (u i) (f i))‖ = F i x at hh
    rw [Fin.comp_snoc] at hh
    exact hh
  have hlimits (R : ℝ) (hR : 0 < R) :
      (∀ᶠ i in atTop, (∀ a, |c i a| ≤ C) ∧ 0 < m i ∧ 0 < (m i)⁻¹ ∧
        (m i)⁻¹ ≤ S ∧ |(m i)⁻¹ - 1| ≤ δ / (1 - δ)) ∧
      ∀ a b, Tendsto (fun i => ∫⁻ x, ENNReal.ofReal
        |inner ℝ (z i x a) (z i x b) - if a = b then 1 else 0| ∂μ i R) atTop (𝓝 0) := by
    let μR := fun i => μ i R
    let : ∀ i, IsProbabilityMeasure (μR i) := fun i =>
      isProbabilityMeasure_cond_riemannianBall (g i) (hg i) (o i) hR
    obtain ⟨A, B, hA, hB, hb⟩ := hbound R hR
    have hcont (i : ℕ) {b : M i → ℝ} (hc : ContinuousOn b (ball i R)) :
        AEMeasurable b (μR i) := by
      have hv := riemannianBall_volume_ne_zero_ne_top (g i) (hg i) (o i) hR
      exact (aemeasurable_smul_measure_iff (ENNReal.inv_ne_zero.mpr hv.2)).mpr
        (hc.aestronglyMeasurable (hU i R).measurableSet).aemeasurable
    have hd : ∀ᶠ i in atTop,
        (∀ᵐ x ∂μR i, ∀ a, ‖v i x a‖ ≤ A) ∧
        (∀ᵐ x ∂μR i, ‖w i x‖ ≤ B) ∧
        (∀ a, AEMeasurable (fun x => inner ℝ (v i x a) (w i x)) (μR i)) ∧
        (∀ a b, AEMeasurable (fun x => inner ℝ (v i x a) (v i x b)) (μR i)) := by
      filter_upwards [hgeom R hR, hb] with i hi hbi
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact ProbabilityTheory.ae_cond_of_forall_mem (hU i R).measurableSet
          fun x hx a => (hbi x hx).1 a
      · exact ProbabilityTheory.ae_cond_of_forall_mem (hU i R).measurableSet
          fun x hx => (hbi x hx).2
      · intro a
        exact hcont i (contMDiffOn_inner_gradFun (g i) (hU i R)
          (hi.2.1 a) hi.2.2.1).continuousOn
      · intro a b
        exact hcont i (contMDiffOn_inner_gradFun (g i) (hU i R)
          (hi.2.1 a) (hi.2.1 b)).continuousOn
    have hFm : ∀ᶠ i in atTop, AEMeasurable (F i) (μR i) := by
      filter_upwards [hgeom R hR] with i hi
      have hfs (a : Fin (n + 1)) :
          ContMDiffOn I 𝓘(ℝ, ℝ) ∞
            (Fin.snoc (α := fun _ => M i → ℝ) (u i) (f i) a) (ball i R) := by
        refine Fin.lastCases ?_ (fun b => ?_) a
        · simpa only [Fin.snoc_last] using hi.2.2.1
        · simpa only [Fin.snoc_castSucc] using hi.2.1 b
      have he := contMDiffOn_norm_exterior_mfderiv_sq (g i)
        (Fin.snoc (α := fun _ => M i → ℝ) (u i) (f i)) (hU i R) hfs
      have hc : ContinuousOn (F i) (ball i R) := by
        simpa only [Real.sqrt_sq_eq_abs, abs_norm, F] using he.continuousOn.sqrt
      exact hcont i hc
    have hh := tendsto_normalized_reference_shear_gram_error
      μR ν ρ v w hA hB hC hδ hd href (hGzero R hR)
    simp_rw [hF] at hh
    exact hh (hosc R hR) hrefF hFm (hFosc R hR)
  have hp := (hlimits 1 (by norm_num)).1
  have hgrad (i : ℕ) (R : ℝ)
      (hu : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u i a) (ball i R))
      (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (f i) (ball i R))
      (x : M i) (hx : x ∈ ball i R) (a : Fin (n + 1)) :
      gradFun (g i) (q i a) x = z i x a := by
    refine Fin.lastCases ?_ (fun b => ?_) a
    · simp only [q, z, Fin.snoc_last]
      apply gradFun_scaled_sub_sum_coordinates
      · intro b
        exact ((hu b).contMDiffAt ((hU i R).mem_nhds hx)).mdifferentiableAt (by simp)
      · exact (hf.contMDiffAt ((hU i R).mem_nhds hx)).mdifferentiableAt (by simp)
    · simp only [q, z, Fin.snoc_castSucc]
      rfl
  have hsplit : ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      IsComponentSplittingOnBall (g i) (q i) (o i) R ε := by
    apply eventually_componentSplitting_of_local_gram_limits M g hg o hn κ hκ hκzero q
    · intro R hR
      filter_upwards [hgeom R hR] with i hi
      have hh := contMDiffOn_harmonic_scaled_sub_sum_coordinates
        (g i) (u i) (f i) (c i) (m i)⁻¹ (hU i R)
        hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2
      refine ⟨hi.1, ?_, ?_⟩
      · intro a
        refine Fin.lastCases ?_ (fun b => ?_) a
        · simpa only [q, Fin.snoc_last, h] using hh.1
        · simpa only [q, Fin.snoc_castSucc] using hi.2.1 b
      · intro a x hx
        refine Fin.lastCases ?_ (fun b => ?_) a
        · simpa only [q, Fin.snoc_last, h] using hh.2 x hx
        · simpa only [q, Fin.snoc_castSucc] using hi.2.2.2.1 b x hx
    · intro R hR
      obtain ⟨A, B, hA, hB, hb⟩ := hbound R hR
      let D := S * (B + (n : ℝ) * C * A)
      refine ⟨max A D, le_trans hA (le_max_left _ _), ?_⟩
      filter_upwards [hgeom R hR, hp, hb] with i hi hpi hbi
      intro a x hx
      change ‖gradFun (g i) (q i a) x‖ ≤ max A D
      rw [hgrad i R hi.2.1 hi.2.2.1 x hx a]
      refine Fin.lastCases ?_ (fun b => ?_) a
      · simp only [z, Fin.snoc_last]
        have hsum : ‖∑ b, c i b • v i x b‖ ≤ (n : ℝ) * C * A := by
          calc
            _ ≤ ∑ b, ‖c i b • v i x b‖ := norm_sum_le _ _
            _ ≤ ∑ _b : Fin n, C * A := by
              apply Finset.sum_le_sum
              intro b _
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul (hpi.1 b) ((hbi x hx).1 b) (norm_nonneg _) hC
            _ = _ := by simp [mul_assoc]
        have hw : ‖w i x - ∑ b, c i b • v i x b‖ ≤ B + (n : ℝ) * C * A :=
          (norm_sub_le _ _).trans (add_le_add (hbi x hx).2 hsum)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpi.2.2.1]
        exact (mul_le_mul hpi.2.2.2.1 hw (norm_nonneg _) hS).trans (le_max_right A D)
      · simp only [z, Fin.snoc_castSucc]
        exact ((hbi x hx).1 b).trans (le_max_left A D)
    · intro R hR a b
      apply ((hlimits R hR).2 a b).congr'
      filter_upwards [hgeom R hR] with i hi
      apply lintegral_congr_ae
      apply ProbabilityTheory.ae_cond_of_forall_mem (hU i R).measurableSet
      intro x hx
      change ENNReal.ofReal |inner ℝ (z i x a) (z i x b) - _| = _
      rw [← hgrad i R hi.2.1 hi.2.2.1 x hx a,
        ← hgrad i R hi.2.1 hi.2.2.1 x hx b]
      rfl
  intro R hR ε hε
  filter_upwards [hp, hsplit R hR ε hε] with i hpi hi
  have ht := Matrix.lastRowCorrection_triangular_positive_det (c i) hpi.2.2.1
  exact ⟨ht.1, ht.2.1, hi⟩
end DifferentialGeometry
