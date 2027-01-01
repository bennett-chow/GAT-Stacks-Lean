import Continuation.SignatureSmoothTensorRepresentation.Frame
import Continuation.SignatureSmoothTensorRepresentation.Pairing
import Continuation.SignatureSmoothTensorRepresentation.Cutoff

/-! Local smooth native representatives recovered from smooth scalar observations. -/
noncomputable section
open Bundle MeasureTheory Set TopologicalSpace Filter TauCeti DifferentialGeometry Smoothability
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff
namespace IndexTheory.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) := tangentSpaceNormedSpace x

/-- Smooth scalar representatives of chart observations near a point give one genuine smooth
ordered tensor matching the completed tensor on every test supported near that point. -/
theorem exists_local_tensor_representative_of_smooth_observations
    (g : SmoothRiemannianMetric I M) {k : ℕ} (u : TensorL2 0 k g) (a : M)
    {K : Set M} (hK : IsCompact K) (ha : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet)
    (Ω V : Opens E) (hΩ : (Ω : Set E) ⊆ (extChartAt I a) '' K)
    (hVΩ : V ≤ Ω) (haV : extChartAt I a a ∈ V)
    (hreg : ∀ Q : Tensor0SField ∞ k (I := I) (M := M), ∃ s : E → ℝ,
      ContDiffOn ℝ ∞ s V ∧
        tensorL2ChartObservation g Q a hK ha Ω hΩ u
          =ᵐ[(Module.finBasis ℝ E).addHaar.restrict V] s) :
    let T := (SmoothCcTensor.toL2 (g := g) (r := 0) (s := k)).toLinearMap.comp
      (smoothCovariantFieldToTensor g k)
    ∃ U : Opens M, a ∈ U ∧ ∃ A : Tensor0SField ∞ k (I := I) (M := M),
      ∀ (B : Tensor0SField ∞ k (I := I) (M := M)) (ψ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯),
        tsupport (ψ : M → ℝ) ⊆ U →
          inner ℝ u (T (tensor0SFieldSmulByFun ∞ (ψ : M → ℝ) ψ.contMDiff B)) =
          inner ℝ (T A) (T (tensor0SFieldSmulByFun ∞ (ψ : M → ℝ) ψ.contMDiff B)) := by
  classical
  let χ := extChartAt I a
  let μ := (Module.finBasis ℝ E).addHaar
  let T := (SmoothCcTensor.toL2 (g := g) (r := 0) (s := k)).toLinearMap.comp
    (smoothCovariantFieldToTensor g k)
  let O := fun Q : Tensor0SField ∞ k (I := I) (M := M) =>
    tensorL2ChartObservation g Q a hK ha Ω hΩ
  have hsrc : K ⊆ χ.source := by
    simpa only [χ, extChartAt_source, TangentBundle.trivializationAt_baseSet] using ha
  have ht : (Ω : Set E) ⊆ χ.target := hΩ.trans (image_subset_iff.mpr (χ.mapsTo.mono_left hsrc))
  obtain ⟨Z, haZ, C, hC, horth⟩ := exists_local_metric_tensor_frame g k a
  let P : Opens M := ⟨χ.source ∩ χ ⁻¹' (V : Set E), (continuousOn_extChartAt (I := I) a)
    |>.isOpen_inter_preimage (isOpen_extChartAt_source (I := I) a) V.isOpen⟩
  let W := Z ⊓ P
  have haW : a ∈ W := ⟨haZ, mem_extChartAt_source a, haV⟩
  obtain ⟨U, haU, hUW, hext⟩ := exists_smaller_chart_scalar_extensions a V W haW
    (show (W : Set M) ⊆ χ.source ∩ χ ⁻¹' (V : Set E) from fun _ hx => hx.2)
  choose s hs hvalue using fun i => hreg (C i)
  choose d hd using fun i => hext (s i) (hs i)
  let A := ∑ i, tensor0SFieldSmulByFun ∞ (d i : M → ℝ) (d i).contMDiff (C i)
  have hA (i) (x : M) (hx : x ∈ U) : inner0S g x k (A x) (C i x) = d i x := by
    rw [inner0S_symm]
    let L := (tensor0SMetricData g x k).flat (C i x)
    change L (A x) = _
    change L ((∑ j, tensor0SFieldSmulByFun ∞ (d j : M → ℝ) (d j).contMDiff (C j)) x) = _
    rw [ContMDiffSection.finset_sum_apply, map_sum]
    have hterm (j) : L (tensor0SFieldSmulByFun ∞ (d j : M → ℝ) (d j).contMDiff (C j) x) =
        d j x * (if i = j then 1 else 0) := by
      change L (d j x • C j x) = _
      rw [map_smul, smul_eq_mul]
      exact congrArg (d j x * ·) (horth x (hUW hx).1 i j)
    simp only [hterm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hcore : MixedSection.toMultilinearSection ∞ (smoothCovariantFieldToTensor g k A).toSection
      = A := MixedSection.toMultilinearSection_fromMultilinearSection ∞ _
  have hObs (i) : ∀ᵐ y ∂μ.restrict Ω, χ.symm y ∈ U → O (C i) u y = O (C i) (T A) y := by
    have hVbase : ∀ᵐ y ∂μ, y ∈ V → O (C i) u y = s i y :=
      (ae_restrict_iff' V.isOpen.measurableSet).mp (hvalue i)
    filter_upwards [ae_restrict_of_ae (s := (Ω : Set E)) hVbase,
      ae_restrict_mem (μ := μ) Ω.isOpen.measurableSet,
      tensorL2ChartObservation_coe g (C i) a hK ha Ω hΩ (smoothCovariantFieldToTensor g k A)]
      with y hcoef hyΩ htest
    intro hx
    have hy := χ.right_inv (ht hyΩ)
    have hyV : y ∈ V := hy ▸ (hUW hx).2.2
    have hc : O (C i) (T A) y = inner0S g (χ.symm y) k (A (χ.symm y)) (C i (χ.symm y)) := by
      refine htest.trans ?_
      change inner0S g _ k
        (MixedSection.toMultilinearSection ∞ (smoothCovariantFieldToTensor g k A).toSection _) _ = _
      rw [hcore]
      rfl
    rw [hc, hA i _ hx, hd i _ hx, hy]
    exact hcoef hyV
  have hU : (U : Set M) ⊆ χ.source ∩ χ ⁻¹' (Ω : Set E) :=
    fun _ hx => ⟨(hUW hx).2.1, hVΩ (hUW hx).2.2⟩
  exact ⟨U, haU, A, fun B ψ hψ => inner_scalar_test_eq_of_local_frame_observation
    g a hK ha Ω hΩ U hU C (fun x hx => hC x (hUW hx).1) u (T A) hObs B ψ hψ⟩

end IndexTheory.Analysis
