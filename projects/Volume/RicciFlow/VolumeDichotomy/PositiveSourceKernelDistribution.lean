/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.PositiveSourceKernelTest

/-! # Distributional derivative of the genuine compact conjugate pairing -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The smooth conjugate kernel is the very one representing ν. On the
spatial support of the initial and source terms the auxiliary cutoff is
identically one on a neighborhood. -/
theorem IsMinimalConjugateDensity.compact_forced_distributional_pairing
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {l a h : ℝ} {p : M} {ν : ℝ → Measure M}
    {k : ℝ → M → ℝ} (H : IsMinimalConjugateDensity G l h p ν k)
    (hla : l < a) (hah : a < h) (hflow : IsRicciFlowOn G (Icc a h))
    (hIshii : IshiiHeatSupersolutionStatement (E := E) (M := M))
    (hprob : ∀ t ∈ Ioo l h, IsProbabilityMeasure (ν t)) {V A : ℝ → M → ℝ} {C : ℝ}
    (hV : ContinuousOn (uncurry V) (Icc a h ×ˢ univ))
    (hA : ContinuousOn (uncurry A) (Icc a h ×ˢ univ))
    (hvis : ViscosityHeatSupersolutionOn G V (fun t x => A t x - C) (Ioo a h))
    {K K' : Set M} (hK : IsCompact K) (hK' : IsCompact K')
    (hzV : ∀ t ∈ Icc a h, ∀ x ∉ K, V t x = 0) (hzA : ∀ t ∈ Icc a h, ∀ x ∉ K, A t x = 0)
    (χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (hχ : ∀ᶠ x in 𝓝ˢ K, χ x = 1)
    (hχz : ∀ x ∉ K', χ x = 0) (hχ0 : ∀ x, 0 ≤ χ x)
    (η : ℝ → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Ioo a h) (hη0 : ∀ t, 0 ≤ η t) :
    let P := positiveSourcePolePairing h p ν
    (∫ t in Icc a h, P V t*deriv η t) +
      (∫ t in Icc a h, (P A t-C*P (fun _ x => χ x) t)*η t) ≤ 0 := by
  intro P
  let ψ := fun t x => η t*k t x*χ x
  let μ := fun t => riemannianVolumeMeasure 𝓘(ℝ, E) M (G t)
  have hwin : Ioo a h ⊆ Ioo l h := Ioo_subset_Ioo hla.le le_rfl
  have hsc : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry ψ) (Ioo a h ×ˢ univ) :=
    (((hη.contMDiff.comp contMDiff_fst).contMDiffOn).mul
      (H.fundamental.smooth.mono (prod_mono hwin subset_rfl))).mul
        ((χ.contMDiff.comp contMDiff_snd).contMDiffOn)
  have hsup : tsupport (uncurry ψ) ⊆ tsupport η ×ˢ K' := by
    apply closure_minimal _ ((isClosed_tsupport η).prod hK'.isClosed)
    rintro ⟨t,x⟩ hp
    constructor
    · by_contra hn
      exact hp (by simp only [uncurry_apply_pair,ψ,image_eq_zero_of_notMem_tsupport hn,zero_mul])
    · by_contra hn
      exact hp (by simp only [uncurry_apply_pair,ψ,hχz x hn,mul_zero])
  have hweak := hIshii G a h hah hflow V (fun t x => A t x - C)
    (hV.mono (prod_mono Ioo_subset_Icc_self subset_rfl))
    ((hA.sub continuousOn_const).mono (prod_mono Ioo_subset_Icc_self subset_rfl)) hvis ψ hsc
    ((hηc.prod hK').of_isClosed_subset (isClosed_tsupport _) hsup)
    (hsup.trans (prod_mono hηs (subset_univ K')))
    (fun t ht x => mul_nonneg (mul_nonneg (hη0 t) (H.fundamental.positive t (hwin ht) x).le)
      (hχ0 x))
  have hae : ∀ᵐ t ∂volume.restrict (Icc a h), t ∈ Ioo a h := by
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := volume) (a := a) (b := h))]
    exact ae_restrict_mem measurableSet_Ioo
  have hleft : (∫ t in Icc a h, P V t*deriv η t) = (∫ t in Icc a h, ∫ x, V t x *
      (deriv (fun s => ψ s x) t + laplacian (LeviCivita (G t)) (G t) (ψ t) x -
        metricScalarAt (G t) x*ψ t x) ∂μ t) := by
    apply integral_congr_ae
    filter_upwards [hae] with t ht
    have ht' := hwin ht
    rw [show P V t = ∫ x, V t x ∂ν t from ite_eq_right ht.2.ne,H.integral_eq_density ht' _,
      ← integral_mul_const]
    apply integral_congr_ae
    apply ae_of_all _
    intro x
    by_cases hx : x ∈ K
    · dsimp only [ψ]
      rw [H.fundamental.adjoint_localized_time_test ht' hη χ x (nhds_le_nhdsSet hx hχ)]
      ring
    · simp only [hzV t (Ioo_subset_Icc_self ht) x hx,zero_mul]
  have hright : (∫ t in Icc a h, (P A t-C*P (fun _ x => χ x) t)*η t) =
      ∫ t in Icc a h, ∫ x, (A t x - C)*ψ t x ∂μ t := by
    apply integral_congr_ae
    filter_upwards [hae] with t ht
    have ht' := hwin ht
    let := hprob t ht'
    have ha : Continuous (A t) := continuousOn_univ.mp
      (hA.comp (continuous_const.prodMk continuous_id).continuousOn (fun x _ =>
        ⟨Ioo_subset_Icc_self ht,mem_univ x⟩))
    have hai := ha.integrable_of_hasCompactSupport (μ := ν t)
      (HasCompactSupport.intro hK (hzA t (Ioo_subset_Icc_self ht)))
    have hχi := χ.contMDiff.continuous.integrable_of_hasCompactSupport (μ := ν t)
      (HasCompactSupport.intro
      hK' hχz)
    dsimp only [P,positiveSourcePolePairing]
    rw [ite_eq_right ht.2.ne,ite_eq_right ht.2.ne,← positiveSource_localized_source_eq (ν t) hai hχi
      (hzA t (Ioo_subset_Icc_self ht)) (fun x hx => hχ.self_of_nhdsSet x hx) C (η t),
      H.integral_eq_density ht' _]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by dsimp only [ψ]; ring
  rw [hleft,hright]
  exact hweak

end RicciFlow.VolumeDichotomy
