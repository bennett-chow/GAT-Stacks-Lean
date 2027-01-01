import Continuation.SignatureLocalEnergy.TensorChartEnergy
import Continuation.SignatureLocalEnergy.CompactRestriction

/-! Compact restriction of the actual completed tensor observations. -/
noncomputable section
open Bundle MeasureTheory Set TopologicalSpace TauCeti DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- On nested opens inside a compact interior patch, the actual scalar tensor observation
has a compact linear restriction from the native completed H¹ space. -/
theorem exists_compact_smoothTensorObservation_restriction (g : SmoothRiemannianMetric I M)
    {k : ℕ} (B : Tensor0SField ∞ k (I := I) (M := M)) (a : M) {K : Set M}
    (hK : IsCompact K) (ha : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet)
    (hi : ∀ x ∈ K, I.IsInteriorPoint x) (Ω V : Opens E)
    (hΩ : (Ω : Set E) ⊆ (extChartAt I a) '' K) (hVc : IsCompact (closure (V : Set E)))
    (hVO : closure (V : Set E) ⊆ Ω) :
    ∃ T : TensorH1Compl g 0 k →L[ℝ] Lp ℝ 2 ((Module.finBasis ℝ E).addHaar.restrict V),
      IsCompactOperator T ∧ ∀ S : SmoothCcTensorH1 g 0 k,
        T (S : TensorH1Compl g 0 k) =ᵐ[(Module.finBasis ℝ E).addHaar.restrict V]
          smoothTensorObservation g B S ∘ (extChartAt I a).symm := by
  let μ := (Module.finBasis ℝ E).addHaar
  let χ := extChartAt I a
  let D : SmoothCcTensorH1 g 0 k →ₗ[ℝ] (E → ℝ) :=
    { toFun S := smoothTensorObservation g B S ∘ χ.symm
      map_add' S U := funext fun y =>
        congrFun ((smoothTensorObservation g B).map_add S U) (χ.symm y)
      map_smul' r S := funext fun y =>
        congrFun ((smoothTensorObservation g B).map_smul r S) (χ.symm y) }
  have hs : K ⊆ (chartAt H a).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using ha
  have hmem (S : SmoothCcTensorH1 g 0 k) :
      MemLp (D S) 2 (μ.restrict (χ '' K)) ∧ MemLp (fderiv ℝ (D S)) 2 (μ.restrict (χ '' K)) :=
    Smoothability.memLp_two_scalar_comp_inverse_chart a hK hs hi _
      (contMDiff_smoothTensorObservation g B S)
  obtain ⟨C, hC, hbound⟩ := exists_smoothTensorObservation_chart_energy_bound g B a hK ha hi
  have hμ : μ.restrict (Ω : Set E) ≤ μ.restrict (χ '' K) := Measure.restrict_mono_set μ hΩ
  apply TauCeti.exists_compact_restrict_of_fderiv_energy_bound μ Ω V hVc hVO D
    (C := C) (hC := hC)
  · intro S y hy
    obtain ⟨x, hx, rfl⟩ := hΩ hy
    have h := (I.isInteriorPoint_iff_of_mem_atlas (n := 1) one_ne_zero
      (chart_mem_atlas H a) (hs hx)).mp (hi x hx)
    exact (Smoothability.contDiffAt_scalar_comp_inverse_chart a _
      (contMDiff_smoothTensorObservation g B S) _ h).differentiableAt (by simp)
  · exact fun S => (hmem S).1.mono_measure hμ
  · exact fun S => (hmem S).2.mono_measure hμ
  · intro S
    have hv := (hmem S).1.integrable_norm_pow (by decide : 2 ≠ 0)
    have hd := (hmem S).2.integrable_norm_pow (by decide : 2 ≠ 0)
    apply le_trans _ (hbound S)
    apply setIntegral_mono_set (hv.add hd)
    · exact Filter.Eventually.of_forall fun y => add_nonneg (sq_nonneg _) (sq_nonneg _)
    · exact Filter.Eventually.of_forall hΩ

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
