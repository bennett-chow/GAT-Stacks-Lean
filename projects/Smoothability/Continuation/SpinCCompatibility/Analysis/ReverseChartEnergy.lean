import Continuation.SpinCCompatibility.VolumeCompatibility
import Continuation.SpinCCompatibility.EuclideanHaarCompatibility
import Continuation.SpinCCompatibility.Donor.HermitianSectionChartL2
import Smoothability.Topology.RiemannianChartDensityBound

/-! # Uniform reverse chart energy comparison for the actual donor measure -/
noncomputable section
namespace IndexTheory.Index.HermitianSectionChartReconstruction
open Bundle Filter Function MeasureTheory Set TauCeti Smoothability
open Smoothability.SpinSpinCCompatibility
open HermitianSectionChartL2
open DifferentialGeometry
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology ENNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F]
  [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

theorem exists_lintegral_enorm_sq_le_pushed (g : SmoothRiemannianMetric I M)
    (a : M) {K : Set M} (hK : IsCompact K) (hKa : K ⊆ (chartAt H a).source) :
    ∃ B : ℝ, 0 < B ∧ ∀ u : M → F, tsupport u ⊆ K →
      (∫⁻ x, ‖u x‖ₑ ^ 2 ∂Integral.Measure.riemannianVolumeMeasure I M g) ≤
        ENNReal.ofReal B * ∫⁻ y, ‖pushed I a u y‖ₑ ^ 2 ∂volume := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  obtain ⟨_, B, _, hB, hδ⟩ := exists_compact_chartVolumeDensity_bounds (I := I) a hK
    (by simpa only [TangentBundle.trivializationAt_baseSet] using hKa)
  obtain ⟨c, hc, hvol⟩ := exists_volume_eq_smul_toEuclidean_haar (E := E)
  have hmapvol : Measure.map (toEuclidean (E := E)) (Module.finBasis ℝ E).addHaar =
      ENNReal.ofReal (1 / c) • (volume : Measure EuStd) := by
    rw [hvol, smul_smul, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / c),
      one_div_mul_cancel hc.ne', ENNReal.ofReal_one, one_smul]
  refine ⟨(B + 1) * (1 / c), by positivity, fun u hu => ?_⟩
  let χ := extChartAt I a
  have hsχ : K ⊆ χ.source := by simpa only [χ, extChartAt_source] using hKa
  have himage := hK.measurableSet.image_extChartAt a hsχ
  have hsupport : support (fun x => ‖u x‖ₑ ^ 2) ⊆ K := by
    intro x hx
    apply hu
    apply subset_tsupport
    intro hz
    exact hx (by simp [hz])
  rw [donorVolume_eq_accepted g,
    ← setLIntegral_eq_of_support_subset (μ := riemannianVolume I M) hsupport]
  rw [setLIntegral_riemannianVolume_of_subset hKa hK.measurableSet]
  have hpoint : (∫⁻ y in χ '' K,
      ENNReal.ofReal (chartVolumeDensity (I := I) a (χ.symm y)) * ‖u (χ.symm y)‖ₑ ^ 2
      ∂(Module.finBasis ℝ E).addHaar) ≤
      ENNReal.ofReal (B + 1) * ∫⁻ y, ‖pushed I a u (toEuclidean y)‖ₑ ^ 2
        ∂(Module.finBasis ℝ E).addHaar := by
    calc
      _ ≤ ENNReal.ofReal (B + 1) *
          ∫⁻ y in χ '' K, ‖pushed I a u (toEuclidean y)‖ₑ ^ 2
            ∂(Module.finBasis ℝ E).addHaar := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        apply setLIntegral_mono' himage
        rintro _ ⟨x, hx, rfl⟩
        have ht : toEuclidean (χ x) ∈ chartTargetEuclid (I := I) a :=
          ⟨χ x, χ.map_source (hsχ hx), rfl⟩
        rw [pushed_apply_of_mem I a u ht, ContinuousLinearEquiv.symm_apply_apply,
          χ.left_inv (hsχ hx)]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
          ((hδ x hx).2.trans (by linarith))) _
      _ ≤ _ := mul_le_mul_right (setLIntegral_le_lintegral _ _) _
  apply hpoint.trans
  let e : E ≃ᵐ EuStd := (toEuclidean (E := E)).toHomeomorph.toMeasurableEquiv
  have he : (∫⁻ y, ‖pushed I a u (toEuclidean y)‖ₑ ^ 2
      ∂(Module.finBasis ℝ E).addHaar) =
      ∫⁻ z, ‖pushed I a u z‖ₑ ^ 2
        ∂Measure.map (toEuclidean (E := E)) (Module.finBasis ℝ E).addHaar := by
    change (∫⁻ y, ‖pushed I a u (e y)‖ₑ ^ 2 ∂(Module.finBasis ℝ E).addHaar) =
      ∫⁻ z, ‖pushed I a u z‖ₑ ^ 2 ∂Measure.map e (Module.finBasis ℝ E).addHaar
    exact (lintegral_map_equiv (μ := (Module.finBasis ℝ E).addHaar)
      (fun z => ‖pushed I a u z‖ₑ ^ 2) e).symm
  rw [he, hmapvol, lintegral_smul_measure, smul_eq_mul,
    ENNReal.ofReal_mul (by positivity : 0 ≤ B + 1), mul_assoc]

end IndexTheory.Index.HermitianSectionChartReconstruction
