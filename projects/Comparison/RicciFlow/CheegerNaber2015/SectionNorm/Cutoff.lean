import RicciFlow.CheegerNaber2015.SectionNorm.JordanBound
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Integration.CutoffOscillation

/-! The unnormalized cutoff estimate (3.15) and the two-volume normalization in (3.10). -/

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry
open Geometry.Operator Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The mass on an inner set is bounded by its cutoff Laplacian test plus
twice the outer forcing. Compact support and local integrability suffice. -/
theorem jordan_variation_real_le_cutoff_oscillation
    (g : SmoothRiemannianMetric I M) {q b : M → ℝ} (hq : Continuous q) (hb0 : ∀ x, 0 ≤ b x)
    (hweak : IsLaplacianLEDistributionalOn g (fun x => -q x) b univ)
    {P N : Measure M} [P.Regular] [N.Regular] (hPN : P ⟂ₘ N)
    (hpair : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      (∫ x, q x * ΔG g φ x ∂riemannianVolumeMeasure I M g) = (∫ x, φ x ∂P) - ∫ x, φ x ∂N)
    (η : C^∞⟮I, M; ℝ⟯) {K A : Set M} (hK : IsCompact K) (hηK : tsupport (η : M → ℝ) ⊆ K)
    (hA : MeasurableSet A) (hηA : EqOn (η : M → ℝ) (fun _ => 1) A)
    (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1) {D : ℝ}
    (hD : ∀ x ∈ K, |ΔG g η x| ≤ D) (c : ℝ) :
    (P + N).real A ≤ D * (∫ x in K, |q x - c| ∂riemannianVolumeMeasure I M g) +
      2 * ∫ x in K, b x ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  have hc := hK.of_isClosed_subset (isClosed_tsupport _) hηK
  have hP := η.contMDiff.continuous.integrable_of_hasCompactSupport hc (μ := P)
  have hN := η.contMDiff.continuous.integrable_of_hasCompactSupport hc (μ := N)
  have hsum := hP.add_measure hN
  have hAint : (P + N).real A ≤ ∫ x, η x ∂(P + N) := by
    have hAμ : (P + N) A ≤ ENNReal.ofReal (∫ x, η x ∂(P + N)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hsum (Eventually.of_forall hη0),
        ← lintegral_indicator_one hA]
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ A
      · simp only [indicator_of_mem hx, Pi.one_apply, hηA hx, ENNReal.ofReal_one, le_refl]
      · simp [hx]
    simpa only [Measure.real, ENNReal.toReal_ofReal (integral_nonneg hη0)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hAμ
  rw [integral_add_measure hP hN] at hAint
  have hbi :=
    (locallyIntegrableOn_univ.mp hweak.bound_locallyIntegrableOn).integrableOn_isCompact hK
  have hmeasure := (jordan_negative_le_withDensity_of_weak_bound g hb0 hweak hPN hpair) K
  rw [withDensity_apply _ hK.measurableSet,
    ← ofReal_integral_eq_lintegral_ofReal hbi (Eventually.of_forall hb0)] at hmeasure
  have hneg : (∫ x, η x ∂N) ≤ ∫ x in K, b x ∂μ := by
    calc
      _ = ∫ x in K, η x ∂N := (setIntegral_eq_integral_of_forall_compl_eq_zero
        fun _ hx => image_eq_zero_of_notMem_tsupport (fun hy => hx (hηK hy))).symm
      _ ≤ ∫ _ in K, (1 : ℝ) ∂N := setIntegral_mono_on hN.integrableOn
        (integrableOn_const hK.measure_lt_top.ne) hK.measurableSet (fun x _ => hη1 x)
      _ = N.real K := by simp
      _ ≤ _ := by
        simpa only [Measure.real, ENNReal.toReal_ofReal (integral_nonneg hb0)] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeasure
  have hosc := integral_mul_laplacian_le_oscillation_cutoff g hq η hK hηK hD c
  have ht := hpair η hc
  change _ ≤ D * (∫ x in K, |q x - c| ∂μ) + 2 * ∫ x in K, b x ∂μ
  linarith

end DifferentialGeometry
