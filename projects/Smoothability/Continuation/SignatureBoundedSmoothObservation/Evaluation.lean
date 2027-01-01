import Continuation.SignatureBoundedSmoothObservation.Volume
import Continuation.SignatureAlternatingL2.FormRange
import Mathlib.Analysis.Normed.Operator.Banach

/-! Uniformly bounded continuous scalar evaluations of a smoothing operator into native forms. -/
noncomputable section
open Bundle MeasureTheory Set Filter DifferentialGeometry IndexTheory.Analysis
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

private theorem exists_bounded_lift {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (S : X →L[ℝ] Z) (j : Y →L[ℝ] Z) (hj : Function.Injective j)
    (h : ∀ x, ∃ y, j y = S x) : ∃ T : X →L[ℝ] Y, ∀ x, j (T x) = S x := by
  choose F hF using h
  let T : X →ₗ[ℝ] Y :=
    { toFun := F
      map_add' x y := hj (by rw [hF, map_add, map_add, hF, hF])
      map_smul' c x := hj (by rw [hF, map_smul, map_smul, hF]; rfl) }
  have he (x : X) : j (T x) = S x := hF x
  have hc : Continuous T := T.continuous_of_seq_closed_graph (fun v x y hx hy => by
    apply hj
    have h₁ := (j.continuous.tendsto y).comp hy
    have h₂ := (S.continuous.tendsto x).comp hx
    have h₃ : Tendsto (fun n => S (v n)) atTop (𝓝 (j y)) := by
      simpa only [Function.comp_def, he] using h₁
    rw [he]
    exact tendsto_nhds_unique h₃ h₂)
  exact ⟨⟨T, hc⟩, he⟩

/-- An L²-valued bounded operator whose values have continuous representatives has a
bounded lift for the compact-space uniform norm and the same finite full-support measure. -/
theorem exists_bounded_continuous_representatives {X M : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [TopologicalSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M)
    [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] (S : X →L[ℝ] Lp ℝ 2 μ)
    (hS : ∀ v, ∃ q : C(M, ℝ), S v =ᵐ[μ] q) :
    ∃ T : X →L[ℝ] C(M, ℝ), ∀ v, S v =ᵐ[μ] T v := by
  let j := ContinuousMap.toLp 2 μ ℝ (E := ℝ)
  have hj : Function.Injective j := ContinuousMap.toLp_injective (𝕜 := ℝ) (μ := μ) (p := 2)
  obtain ⟨T, hT⟩ := exists_bounded_lift S j hj (fun v => by
    obtain ⟨q, hq⟩ := hS v
    exact ⟨q, Lp.ext ((ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) q).trans hq.symm)⟩)
  refine ⟨T, fun v => ?_⟩
  rw [← hT v]
  exact ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) (T v)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) := tangentSpaceNormedSpace x

/-- A bounded native operator with smooth range has bounded scalar evaluation in the uniform
norm for every smooth covariant test. Evaluation agrees with every smooth representative. -/
theorem exists_bounded_smooth_observation {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (g : SmoothRiemannianMetric I M) {k : ℕ}
    (S : X →L[ℝ] (tensorL2AlternatingProjection g k).range)
    (hS : ∀ v, ∃ α : DifferentialForm I M k, smoothFormToAlternatingL2 g k α = S v)
    (B : Tensor0SField ∞ k (I := I) (M := M)) :
    ∃ T : X →L[ℝ] C(M, ℝ), ∀ v (α : DifferentialForm I M k),
      smoothFormToAlternatingL2 g k α = S v → ∀ x,
        T v x = inner0S g x k ((α x).toContinuousMultilinearMap) (B x) := by
  let μ := riemannianVolumeMeasure I M g
  let _ : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let _ : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  let j := ContinuousMap.toLp 2 μ ℝ (E := ℝ)
  have hj : Function.Injective j := ContinuousMap.toLp_injective (𝕜 := ℝ) (μ := μ) (p := 2)
  obtain ⟨O, hO⟩ := exists_tensorL2VolumeObservation g B
  let Z := O.comp ((tensorL2AlternatingProjection g k).range.subtypeL.comp S)
  let c := fun α : DifferentialForm I M k =>
    (⟨smoothTensorObservation g B ⟨smoothFormToTensor g α⟩,
      (contMDiff_smoothTensorObservation g B ⟨smoothFormToTensor g α⟩).continuous⟩ : C(M, ℝ))
  have he (v : X) (α : DifferentialForm I M k) (hα : smoothFormToAlternatingL2 g k α = S v) :
      j (c α) = Z v := by
    apply Lp.ext
    have hz : Z v = O ((smoothFormToTensor g α : SmoothCcTensor g 0 k) : TensorL2 0 k g) := by
      change O (S v : TensorL2 0 k g) = _
      rw [← hα, smoothFormToAlternatingL2_coe]
    rw [hz]
    exact (ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) (c α)).trans
      (hO (smoothFormToTensor g α)).symm
  obtain ⟨T, hT⟩ := exists_bounded_lift Z j hj (fun v => by
    obtain ⟨α, hα⟩ := hS v
    exact ⟨c α, he v α hα⟩)
  refine ⟨T, fun v α hα x => ?_⟩
  have hv : T v = c α := hj ((hT v).trans (he v α hα).symm)
  rw [hv]
  change inner0S g x k (MixedSection.toMultilinearSection ∞ (smoothFormToTensor g α).toSection x)
    (B x) = _
  have hα' : MixedSection.toMultilinearSection ∞ (smoothFormToTensor g α).toSection =
      AlternatingSection.toMultilinearSection α :=
    MixedSection.toMultilinearSection_fromMultilinearSection ∞ _
  rw [hα']
  rfl

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
