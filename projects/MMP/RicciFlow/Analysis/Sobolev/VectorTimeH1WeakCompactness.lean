/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeUniformLocalQuotientTime
import RicciFlow.Analysis.Sobolev.ScalarH1WeakCompactness

/-! # Weak compactness of native vector Bochner H1 fields -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]

/-- Bounded native vector spatial-H1 Bochner fields with a strong native L2 limit
have a unique native H1 preimage, a weak subsequence and lower semicontinuous
norm and covariant-gradient energy on the original time measure. -/
def nativeVectorTimeH1WeakCompactnessContract (g : SmoothRiemannianMetric I M) (T : ℝ) : Prop :=
  let J := (TensorH1ComplToTensorL2 g 1 0).compLpL 2 (timeMeasure T)
  let G := (tensorCovGradL2Compl g 1 0).compLpL 2 (timeMeasure T)
  ∀ (s : ℕ → timeL2 (TensorH1Compl g 1 0) T)
    (u : timeL2 (TensorL2 1 0 g) T) (R : NNReal),
    (∀ n, ‖s n‖ ≤ (R : ℝ)) → Tendsto (fun n => J (s n)) atTop (𝓝 u) →
    ∃ (a : timeL2 (TensorH1Compl g 1 0) T) (φ : ℕ → ℕ),
      StrictMono φ ∧ J a = u ∧
      (∀ b : timeL2 (TensorH1Compl g 1 0) T, J b = u → b = a) ∧
      (∀ l : timeL2 (TensorH1Compl g 1 0) T →L[ℝ] ℝ,
        Tendsto (fun n => l (s (φ n))) atTop (𝓝 (l a))) ∧
      ‖a‖ ≤ (R : ℝ) ∧
      ‖a‖ ^ 2 ≤ Filter.liminf (fun n => ‖s n‖ ^ 2) atTop ∧
      ‖G a‖ ^ 2 ≤ Filter.liminf (fun n => ‖G (s n)‖ ^ 2) atTop

private lemma time_graph_norm (g : SmoothRiemannianMetric I M) (T : ℝ)
    (a : timeL2 (TensorH1Compl g 1 0) T) :
    ‖a‖ ^ 2 = ‖(TensorH1ComplToTensorL2 g 1 0).compLpL 2 (timeMeasure T) a‖ ^ 2 +
      ‖(tensorCovGradL2Compl g 1 0).compLpL 2 (timeMeasure T) a‖ ^ 2 := by
  let j := TensorH1ComplToTensorL2 g 1 0
  let d := tensorCovGradL2Compl g 1 0
  let J := j.compLpL 2 (timeMeasure T)
  let G := d.compLpL 2 (timeMeasure T)
  have hJ : Integrable (fun r => ‖J a r‖ ^ 2) (timeMeasure T) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (J a))).mp (Lp.memLp (J a))
  have hG : Integrable (fun r => ‖G a r‖ ^ 2) (timeMeasure T) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (G a))).mp (Lp.memLp (G a))
  calc
    ‖a‖ ^ 2 = ∫ r, ‖a r‖ ^ 2 ∂timeMeasure T :=
      DifferentialGeometry.Analysis.Parabolic.TimeSobolev.norm_sq_eq_integral a
    _ = ∫ r, (‖J a r‖ ^ 2 + ‖G a r‖ ^ 2) ∂timeMeasure T := by
      apply integral_congr_ae
      filter_upwards [j.coeFn_compLpL a, d.coeFn_compLpL a] with r hj hd
      rw [hj, hd]
      exact vectorH1_norm_sq_eq_mass_add_covGrad g (a r)
    _ = (∫ r, ‖J a r‖ ^ 2 ∂timeMeasure T) + (∫ r, ‖G a r‖ ^ 2 ∂timeMeasure T) :=
      integral_add hJ hG
    _ = ‖J a‖ ^ 2 + ‖G a‖ ^ 2 :=
      congrArg₂ (· + ·)
        (DifferentialGeometry.Analysis.Parabolic.TimeSobolev.norm_sq_eq_integral (J a)).symm
        (DifferentialGeometry.Analysis.Parabolic.TimeSobolev.norm_sq_eq_integral (G a)).symm

private lemma time_forget_injective (g : SmoothRiemannianMetric I M) (T : ℝ) :
    Function.Injective ((TensorH1ComplToTensorL2 g 1 0).compLpL 2 (timeMeasure T)) := by
  intro a b hab
  apply Lp.ext
  have he : ((TensorH1ComplToTensorL2 g 1 0).compLpL 2 (timeMeasure T) a) =ᵐ[timeMeasure T]
      ((TensorH1ComplToTensorL2 g 1 0).compLpL 2 (timeMeasure T) b) := by rw [hab]
  filter_upwards [(TensorH1ComplToTensorL2 g 1 0).coeFn_compLpL a,
    (TensorH1ComplToTensorL2 g 1 0).coeFn_compLpL b, he] with r ha hb hr
  exact vectorH1ToTensorL2_injective g (ha.symm.trans (hr.trans hb))

open private hilbert_weak_subsequence from RicciFlow.Analysis.Sobolev.ScalarH1WeakCompactness in
/-- Native vector Bochner weak compactness identifies the prescribed strong L2 limit
and retains lower bounds for the original sequence's covariant-gradient energy. -/
theorem native_vector_time_H1_weak_compactness (g : SmoothRiemannianMetric I M) (T : ℝ) :
    nativeVectorTimeH1WeakCompactnessContract g T := by
  unfold nativeVectorTimeH1WeakCompactnessContract
  intro J G s u R hs hu
  have hnorm0 (n : ℕ) : 0 ≤ ‖s n‖ ^ 2 := sq_nonneg _
  have hnormR (n : ℕ) : ‖s n‖ ^ 2 ≤ (R : ℝ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hs n) 2
  have hnlo : IsBoundedUnder (· ≥ ·) atTop (fun n => ‖s n‖ ^ 2) :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall hnorm0)
  have hnhi : IsBoundedUnder (· ≤ ·) atTop (fun n => ‖s n‖ ^ 2) :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall hnormR)
  obtain ⟨ψ, hψ, hψlim⟩ :=
    (MapClusterPt.liminf hnhi.isCoboundedUnder_ge hnlo).tendsto_subseq
  obtain ⟨a, θ, hθ, haR, hweak⟩ :=
    hilbert_weak_subsequence (fun n => s (ψ n)) R (fun n => hs (ψ n))
  let φ := ψ ∘ θ
  have hφ : StrictMono φ := hψ.comp hθ
  have hja : J a = u := by
    apply ext_inner_left ℝ
    intro v
    have hw := hweak ((innerSL ℝ v).comp J)
    have ht := ((innerSL ℝ v).continuous.tendsto u).comp (hu.comp hφ.tendsto_atTop)
    exact tendsto_nhds_unique hw ht
  have hsq : Tendsto (fun n => ‖s (φ n)‖ ^ 2) atTop
      (𝓝 (Filter.liminf (fun n => ‖s n‖ ^ 2) atTop)) :=
    hψlim.comp hθ.tendsto_atTop
  have hainner : Tendsto (fun n => ⟪a, s (φ n)⟫_ℝ) atTop (𝓝 (‖a‖ ^ 2)) := by
    simpa only [innerSL_apply_apply, real_inner_self_eq_norm_sq, φ, Function.comp_def] using
      hweak (innerSL ℝ a)
  have hpoint (n : ℕ) : 2 * ⟪a, s (φ n)⟫_ℝ ≤ ‖a‖ ^ 2 + ‖s (φ n)‖ ^ 2 := by
    have h := sq_nonneg ‖a - s (φ n)‖
    rw [norm_sub_sq_real] at h
    linarith
  have halower : ‖a‖ ^ 2 ≤ Filter.liminf (fun n => ‖s n‖ ^ 2) atTop := by
    have h := le_of_tendsto_of_tendsto' (hainner.const_mul 2)
      (tendsto_const_nhds.add hsq) hpoint
    linarith
  have hj0 (n : ℕ) : 0 ≤ ‖J (s n)‖ ^ 2 := sq_nonneg _
  have hd0 (n : ℕ) : 0 ≤ ‖G (s n)‖ ^ 2 := sq_nonneg _
  have hjR (n : ℕ) : ‖J (s n)‖ ^ 2 ≤ (R : ℝ) ^ 2 := by
    have hgraph := time_graph_norm g T (s n)
    change ‖s n‖ ^ 2 = ‖J (s n)‖ ^ 2 + ‖G (s n)‖ ^ 2 at hgraph
    linarith only [hgraph, hd0 n, hnormR n]
  have hdR (n : ℕ) : ‖G (s n)‖ ^ 2 ≤ (R : ℝ) ^ 2 := by
    have hgraph := time_graph_norm g T (s n)
    change ‖s n‖ ^ 2 = ‖J (s n)‖ ^ 2 + ‖G (s n)‖ ^ 2 at hgraph
    linarith only [hgraph, hj0 n, hnormR n]
  have hjlo : IsBoundedUnder (· ≥ ·) atTop (fun n => ‖J (s n)‖ ^ 2) :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall hj0)
  have hjhi : IsBoundedUnder (· ≤ ·) atTop (fun n => ‖J (s n)‖ ^ 2) :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall hjR)
  have hdlo : IsBoundedUnder (· ≥ ·) atTop (fun n => ‖G (s n)‖ ^ 2) :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall hd0)
  have hdhi : IsBoundedUnder (· ≤ ·) atTop (fun n => ‖G (s n)‖ ^ 2) :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall hdR)
  have hgrad : ‖G a‖ ^ 2 ≤ Filter.liminf (fun n => ‖G (s n)‖ ^ 2) atTop := by
    have h := liminf_add_le hjlo hjhi hdlo hdhi.isCoboundedUnder_ge
    have heq : (fun n => ‖J (s n)‖ ^ 2 + ‖G (s n)‖ ^ 2) =
        (fun n => ‖s n‖ ^ 2) := funext fun n => (time_graph_norm g T (s n)).symm
    change Filter.liminf (fun n => ‖J (s n)‖ ^ 2 + ‖G (s n)‖ ^ 2) atTop ≤ _ at h
    rw [heq, (hu.norm.pow 2).limsup_eq] at h
    have hgraph := time_graph_norm g T a
    change ‖a‖ ^ 2 = ‖J a‖ ^ 2 + ‖G a‖ ^ 2 at hgraph
    rw [hja] at hgraph
    linarith only [h, halower, hgraph]
  exact ⟨a, φ, hφ, hja, fun b hb => time_forget_injective g T (hb.trans hja.symm),
    hweak, haR, halower, hgrad⟩

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
