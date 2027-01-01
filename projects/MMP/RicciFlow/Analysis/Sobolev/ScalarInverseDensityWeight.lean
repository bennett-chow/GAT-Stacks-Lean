/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarH1Multiplier
import RicciFlow.Analysis.Sobolev.VectorH1WeightContinuity
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityFamily

/-! # Actual moving volume normalization on the native scalar H1 carrier -/
noncomputable section
universe uΩ
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology InnerProductSpace NNReal ENNReal
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] in
private lemma continuous_operator_time_L2 {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {K : Set ℝ} (W : K → V →L[ℝ] V)
    (hW : Continuous W) {N : ℝ} (hbound : ∀ t, ‖W t‖ ≤ N)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (τ : Ω → K)
    (hτ : Measurable τ) (u : Lp V 2 μ) :
    ∃ v : Lp V 2 μ, v =ᵐ[μ] (fun r => W (τ r) (u r)) ∧ ‖v‖ ≤ N * ‖u‖ := by
  have hc : Continuous (fun p : K × V => W p.1 p.2) :=
    (hW.comp continuous_fst).clm_apply continuous_snd
  have hm : AEStronglyMeasurable (fun r => W (τ r) (u r)) μ :=
    hc.comp_aestronglyMeasurable
      (hτ.aestronglyMeasurable.prodMk (Lp.memLp u).aestronglyMeasurable)
  have hb (r : Ω) : ‖W (τ r) (u r)‖ ≤ N * ‖u r‖ :=
    ((W (τ r)).le_opNorm (u r)).trans
      (mul_le_mul_of_nonneg_right (hbound _) (norm_nonneg _))
  have hmLp : MemLp (fun r => W (τ r) (u r)) 2 μ :=
    ((Lp.memLp u).norm.const_mul N).mono' hm (ae_of_all μ hb)
  refine ⟨hmLp.toLp _, hmLp.coeFn_toLp, ?_⟩
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hmLp.coeFn_toLp] with r hr
  rw [hr]
  exact hb r

private lemma scalar_opNorm (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |f x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)) ≤ B) :
    ‖scalarH1Mul g f hf A B hA hB ha hb‖ ≤ Real.sqrt (2 * (A ^ 2 + B ^ 2)) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro u
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact scalarH1Mul_norm_sq_le g f hf A B hA hB ha hb u

open private core_ext from RicciFlow.Analysis.Sobolev.ScalarH1Multiplier in
private lemma scalar_difference_bound (g : SmoothRiemannianMetric I M)
    (f h : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    {A B δ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (fa : ∀ x, |f x| ≤ A) (ha : ∀ x, |h x| ≤ A)
    (fb : ∀ x, Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)) ≤ B)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g h x) (gradFun g h x)) ≤ B)
    (da : ∀ x, |f x - h x| ≤ δ)
    (db : ∀ x, Real.sqrt (g.inner x (gradFun g (fun y => f y - h y) x)
      (gradFun g (fun y => f y - h y) x)) ≤ δ) :
    ‖scalarH1Mul g f hf A B hA hB fa fb - scalarH1Mul g h hh A B hA hB ha hb‖ ≤ 2 * δ := by
  let V := scalarH1Mul g (fun x => f x - h x) (hf.sub hh) δ δ hδ hδ da db
  have he : scalarH1Mul g f hf A B hA hB fa fb -
      scalarH1Mul g h hh A B hA hB ha hb = V := by
    apply scalarH1Mul_unique
    intro U
    simp only [sub_apply, scalarH1Mul_core]
    have hu : scalarH1MulCore g (fun x => f x - h x) (hf.sub hh) U =
        scalarH1MulCore g f hf U - scalarH1MulCore g h hh U := by
      apply core_ext g
      simp only [scalarH1MulCore, SmoothCcTensor.scalar0_ofScalar,
        SmoothCcTensorH1.toCcTensor_sub, SmoothCcTensor.toSection_sub, TensorRSField.scalar0_sub]
      ext x
      exact sub_mul _ _ _
    rw [hu]
    exact (map_sub (smoothToTensorH1Compl g 0 0) _ _).symm
  rw [he]
  refine (scalar_opNorm g _ _ δ δ hδ hδ da db).trans ?_
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · nlinarith

open private uniform_small_difference outside_support_zero
  from RicciFlow.Analysis.Sobolev.VectorH1WeightContinuity in
private lemma scalar_weight_continuous (g : SmoothRiemannianMetric I M)
    {J : Set ℝ} (hJ : IsOpen J) {φ : ℝ × M → ℝ}
    (hφ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ φ (J ×ˢ (univ : Set M)))
    {K : Set M} (hK : IsCompact K)
    (hsupp : ∀ t ∈ J, tsupport (fun x => φ (t, x)) ⊆ K)
    {a b : ℝ} (hab : Icc a b ⊆ J) :
    ∃ A B : ℝ, ∃ hA : 0 ≤ A, ∃ hB : 0 ≤ B,
    ∃ hs : ∀ t : Icc a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => φ (t, x)),
    ∃ ha : ∀ t : Icc a b, ∀ x, |φ (t, x)| ≤ A,
    ∃ hb : ∀ t : Icc a b, ∀ x,
      Real.sqrt (g.inner x (gradFun g (fun y => φ (t, y)) x)
        (gradFun g (fun y => φ (t, y)) x)) ≤ B,
    let W := fun t : Icc a b => scalarH1Mul g (fun x => φ (t, x)) (hs t) A B hA hB
      (ha t) (hb t)
    Continuous W ∧ (∀ t, ‖W t‖ ≤ Real.sqrt (2 * (A ^ 2 + B ^ 2))) := by
  obtain ⟨A, B, hA, hB, hs, ha, hb, _⟩ :=
    exists_vectorH1Weight_continuous g hJ hφ hK hsupp hab
  refine ⟨A, B, hA, hB, hs, ha, hb, ?_, ?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro t
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hδ : 0 < ε / 4 := by positivity
    have he := uniform_small_difference g hJ hφ hK (hab t.property) hδ
    have het := continuous_subtype_val.continuousAt.tendsto.eventually he
    filter_upwards [het] with r hr
    have hda : ∀ x, |φ (r, x) - φ (t, x)| ≤ ε / 4 := by
      intro x
      by_cases hx : x ∈ K
      · exact (hr x hx).1.le
      · rw [(outside_support_zero g (hsupp r (hab r.property)) hx).1,
          (outside_support_zero g (hsupp t (hab t.property)) hx).1]
        simpa using hδ.le
    have hdb : ∀ x, Real.sqrt
        (g.inner x (gradFun g (fun y => φ (r, y) - φ (t, y)) x)
          (gradFun g (fun y => φ (r, y) - φ (t, y)) x)) ≤ ε / 4 := by
      intro x
      by_cases hx : x ∈ K
      · exact (hr x hx).2.le
      · have hz : gradFun g (fun y => φ (r, y) - φ (t, y)) x = 0 := by
          rw [gradFun_sub g ((hs r).mdifferentiable (by simp) x)
            ((hs t).mdifferentiable (by simp) x),
            (outside_support_zero g (hsupp r (hab r.property)) hx).2,
            (outside_support_zero g (hsupp t (hab t.property)) hx).2, sub_self]
        rw [hz]
        simpa using hδ.le
    rw [dist_eq_norm]
    exact (scalar_difference_bound g _ _ (hs r) (hs t) hA hB hδ.le
      (ha r) (ha t) (hb r) (hb t) hda hdb).trans_lt (by linarith)
  · intro t
    exact scalar_opNorm g _ _ A B hA hB (ha t) (hb t)

/-- Actual inverse-volume normalization, uniformly before the input trajectory and clock. -/
def scalarInverseDensityWeightContract
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (χ : M → ℝ) (a b : ℝ) : Prop :=
  let w := fun t x => χ x * riemannianVolumeDensity (g t) q x
  ∃ A B : ℝ, ∃ hA : 0 ≤ A, ∃ hB : 0 ≤ B,
    ∃ hs : ∀ t : Icc a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (w t),
    ∃ ha : ∀ t : Icc a b, ∀ x, |w t x| ≤ A,
    ∃ hb : ∀ t : Icc a b, ∀ x,
      Real.sqrt (q.inner x (gradFun q (w t) x) (gradFun q (w t) x)) ≤ B,
    let W := fun t : Icc a b => scalarH1Mul q (w t) (hs t) A B hA hB (ha t) (hb t)
    let N := Real.sqrt (2 * (A ^ 2 + B ^ 2))
    Continuous W ∧ (∀ t, ‖W t‖ ≤ N) ∧
    ∀ {Ω : Type uΩ} [MeasurableSpace Ω] (μ : Measure Ω)
      (τ : Ω → Icc a b), Measurable τ →
      ∀ u : Lp (TensorH1Compl q 0 0) 2 μ,
        ∃! v : Lp (TensorH1Compl q 0 0) 2 μ,
          (v =ᵐ[μ] fun r => W (τ r) (u r)) ∧ ‖v‖ ≤ N * ‖u‖ ∧
          ∀ᵐ r ∂μ, scalarH1ToL2 q (v r) =ᵐ[riemannianVolumeMeasure I M q]
            fun x => χ x * riemannianVolumeDensity (g (τ r)) q x * scalarH1ToL2 q (u r) x

/-- Construct the actual inverse-volume weight without assuming regularity of its input. -/
theorem scalar_inverse_density_weight (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) (D : RealTimeInterval)
    (hg : MetricFamilySmoothOn D g) (χ : M → ℝ)
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) (hχc : HasCompactSupport χ)
    (a b : ℝ) (hab : Icc a b ⊆ D.regular) :
    scalarInverseDensityWeightContract.{uΩ, _, _, _} q g χ a b := by
  let G : MetricConnectionFamilyOn (I := I) (M := M) D :=
    ⟨g, fun t => leviCivitaConnectionOfMetric (g t),
      fun t => leviCivitaConnectionOfMetric_isMetricCompatible (g t)⟩
  let w := fun p : ℝ × M => χ p.2 * riemannianVolumeDensity (g p.1) q p.2
  have hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ w
      (D.regular ×ˢ (univ : Set M)) :=
    (hχ.comp contMDiff_snd).contMDiffOn.mul
      (riemannianVolumeDensity_swap_contMDiffOn_of_metricFamilySmoothOn (G := G) hg q)
  have hws : ∀ t ∈ D.regular, tsupport (fun x => w (t, x)) ⊆ tsupport χ := by
    intro t _
    exact tsupport_mul_subset_left
  obtain ⟨A, B, hA, hB, hs, ha, hb, hW, hN⟩ :=
    scalar_weight_continuous q D.regular_isOpen hw hχc hws hab
  refine ⟨A, B, hA, hB, hs, ha, hb, hW, hN, ?_⟩
  intro Ω _ μ τ hτ u
  let W := fun t : Icc a b => scalarH1Mul q (fun x => w (t, x)) (hs t) A B hA hB
    (ha t) (hb t)
  obtain ⟨v, hv, hvb⟩ := continuous_operator_time_L2 W hW hN μ τ hτ u
  refine ⟨v, ⟨hv, hvb, ?_⟩, ?_⟩
  · filter_upwards [hv] with r hr
    rw [hr]
    obtain ⟨hp, he⟩ := scalarH1Mul_scalar q _ (hs (τ r)) A B hA hB
      (ha (τ r)) (hb (τ r)) (u r)
    rw [he]
    exact hp.coeFn_toLp
  · intro v' hv'
    exact Lp.ext (hv'.1.trans hv.symm)

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
