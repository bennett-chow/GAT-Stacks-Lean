import Smoothability.Topology.TangentSpinorL2LocalizationBound
import Continuation.SpinCCompatibility.OriginalCutoffRegularity
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Analysis.Normed.Group.Bounded

/-! Arbitrary original native cutoff values controlled by the original L2 norm.
The model-space integral uses the unchanged basis Haar measure. No H1 estimate is used. -/
noncomputable section
open Bundle MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal
open IndexTheory.Index
open DifferentialGeometry.Analysis.Sobolev.Chart
namespace Smoothability.SpinSpinCCompatibility
local notation "S" => Fin 4 → ℂ
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ V))
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [I.Boundaryless]
  (s : TangentSpinLift I M)
attribute [local instance] OriginalCutoffRegularity_local_1 OriginalCutoffRegularity_local_2
  OriginalCutoffRegularity_local_3 OriginalCutoffRegularity_local_4
  OriginalCutoffRegularity_local_5 OriginalCutoffRegularity_local_6
  OriginalCutoffRegularity_local_7

/-- The existing zero-extended coordinates, expressed on their original model space. -/
def nativeCutoffCoordinatesModel (a b : M) (κ : M → ℝ)
    (ψ : ∀ x, s.spinorCore.Fiber x) : V → S :=
  fun z => originalCutoffCoordinates s a b κ ψ (toEuclidean z)

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [I.Boundaryless] in
/-- The Euclidean presentation is exactly recovered by the original fixed linear equivalence. -/
theorem originalCutoffCoordinates_eq_nativeModel (a b : M) (κ : M → ℝ)
    (ψ : ∀ x, s.spinorCore.Fiber x) (y : EuStd) :
    originalCutoffCoordinates s a b κ ψ y =
      nativeCutoffCoordinatesModel s a b κ ψ (toEuclidean.symm y) := by
  simp only [nativeCutoffCoordinatesModel, ContinuousLinearEquiv.apply_symm_apply]

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- The actual model coordinates are continuous for every original smooth section. -/
theorem nativeCutoffCoordinatesModel_continuous (a b : M) (κ : C^∞⟮I, M; ℝ⟯)
    (ha : tsupport (κ : M → ℝ) ⊆ (chartAt H a).source)
    (hb : tsupport (κ : M → ℝ) ⊆ s.smoothFrameLiftCover.cover b)
    (ψ : ContMDiffSection I S ∞ s.spinorCore.Fiber) :
    Continuous (nativeCutoffCoordinatesModel s a b κ ψ) :=
  (originalCutoffCoordinates_contDiff s a b κ ha hb ψ).continuous.comp toEuclidean.continuous

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless] in
/-- Original compact support is retained under the fixed model linear equivalence. -/
theorem nativeCutoffCoordinatesModel_hasCompactSupport (a b : M) (κ : M → ℝ)
    (ha : tsupport κ ⊆ (chartAt H a).source) (ψ : ∀ x, s.spinorCore.Fiber x) :
    HasCompactSupport (nativeCutoffCoordinatesModel s a b κ ψ) :=
  (originalCutoffCoordinates_hasCompactSupport s a b κ ha ψ).comp_homeomorph
    toEuclidean.toHomeomorph

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless] in
/-- The original model support is contained in the actual chart image of the scalar cutoff. -/
theorem nativeCutoffCoordinatesModel_support_subset (a b : M) (κ : M → ℝ)
    (ha : tsupport κ ⊆ (chartAt H a).source) (ψ : ∀ x, s.spinorCore.Fiber x) :
    Function.support (nativeCutoffCoordinatesModel s a b κ ψ) ⊆
      (extChartAt I a) '' tsupport κ := by
  intro y hy
  have hyt : toEuclidean y ∈ tsupport (originalCutoffCoordinates s a b κ ψ) :=
    subset_tsupport _ hy
  obtain ⟨x, hx, he⟩ := originalCutoffCoordinates_tsupport s a b κ ha ψ hyt
  exact ⟨x, hx, toEuclidean.injective he⟩

variable [MeasurableSpace V] [BorelSpace V]

/-- Every arbitrary smooth compact cutoff has one original L2 value constant for all sections.
Both the native finite-Pi spinor norm and the model basis Haar measure are unchanged. -/
theorem exists_originalCutoffCoordinates_nativeL2_bound (a b : M) (κ : C^∞⟮I, M; ℝ⟯)
    (ha : tsupport (κ : M → ℝ) ⊆ (chartAt H a).source)
    (hb : tsupport (κ : M → ℝ) ⊆ s.smoothFrameLiftCover.cover b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : s.SmoothSpinorL2,
      MemLp (nativeCutoffCoordinatesModel s a b κ (s.toSpinorSection ψ)) 2
        (Module.finBasis ℝ V).addHaar ∧
      (∫ z, ‖nativeCutoffCoordinatesModel s a b κ (s.toSpinorSection ψ) z‖ ^ 2
        ∂(Module.finBasis ℝ V).addHaar) ≤ C * ‖ψ‖ ^ 2 := by
  borelize V
  let K := tsupport (κ : M → ℝ)
  have hK : IsCompact K := (isClosed_tsupport (κ : M → ℝ)).isCompact
  have ha' : K ⊆ (trivializationAt V (TangentSpace I) a).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using ha
  obtain ⟨C₀, hC₀, hraw⟩ := s.exists_compact_chart_spinorL2_coordinate_bound a b K hK ha' hb
  obtain ⟨B₀, hB₀⟩ := κ.contMDiff.continuous.bounded_above_of_compact_support hK
  let B := max B₀ 0
  have hκ (x : M) : ‖κ x‖ ≤ B := (hB₀ x).trans (le_max_left _ _)
  refine ⟨B ^ 2 * C₀, mul_nonneg (sq_nonneg B) hC₀, fun ψ => ?_⟩
  let χ := extChartAt I a
  let U := χ '' K
  let ν := (Module.finBasis ℝ V).addHaar
  let f := nativeCutoffCoordinatesModel s a b κ (s.toSpinorSection ψ)
  let q := fun y => (s.spinorConnectionChart b).continuousLinearMapAt ℝ (χ.symm y)
    (s.toSpinorSection ψ (χ.symm y))
  have hs : K ⊆ χ.source := by
    simpa only [χ, extChartAt_source] using ha
  have hU : IsCompact U :=
    hK.image_of_continuousOn ((continuousOn_extChartAt (I := I) a).mono hs)
  have hfcont : Continuous f := nativeCutoffCoordinatesModel_continuous s a b κ ha hb _
  have hfc : HasCompactSupport f := nativeCutoffCoordinatesModel_hasCompactSupport s a b κ ha _
  have hf : MemLp f 2 ν := hfcont.memLp_of_hasCompactSupport hfc
  have hq : MemLp q 2 (ν.restrict U) := (hraw ψ).1
  have hqbound : (∫ y, ‖q y‖ ^ 2 ∂ν.restrict U) ≤ C₀ * ‖ψ‖ ^ 2 := (hraw ψ).2
  have hfs : Function.support f ⊆ U :=
    nativeCutoffCoordinatesModel_support_subset s a b κ ha _
  have hpoint (y : V) (hy : y ∈ U) : ‖f y‖ ^ 2 ≤ B ^ 2 * ‖q y‖ ^ 2 := by
    have hyt : y ∈ χ.target := by
      obtain ⟨x, hx, rfl⟩ := hy
      exact χ.mapsTo (hs hx)
    have he := (originalCutoffCoordinates_germ s a b κ (s.toSpinorSection ψ) hyt).self_of_nhds
    change f y = κ (χ.symm y) • originalCoordinates s b (χ.symm y)
      (s.toSpinorSection ψ (χ.symm y)) at he
    rw [he, originalCoordinates_real, norm_smul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hκ (χ.symm y)) 2) (sq_nonneg _)
  have hiq : Integrable (fun y => ‖q y‖ ^ 2) (ν.restrict U) :=
    hq.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hif : Integrable (fun y => ‖f y‖ ^ 2) (ν.restrict U) :=
    (hf.mono_measure (Measure.restrict_le_self)).integrable_norm_pow
      (by decide : (2 : ℕ) ≠ 0)
  have heInt : (∫ y in U, ‖f y‖ ^ 2 ∂ν) = ∫ y, ‖f y‖ ^ 2 ∂ν := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hz : f y = 0 := by
      by_contra hn
      exact hy (hfs hn)
    simp only [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  refine ⟨hf, ?_⟩
  calc
    (∫ y, ‖f y‖ ^ 2 ∂ν) = ∫ y in U, ‖f y‖ ^ 2 ∂ν := heInt.symm
    _ ≤ ∫ y in U, B ^ 2 * ‖q y‖ ^ 2 ∂ν := by
      apply integral_mono_ae hif (hiq.const_mul (B ^ 2))
      filter_upwards [ae_restrict_mem hU.isClosed.measurableSet] with y hy
      exact hpoint y hy
    _ = B ^ 2 * ∫ y in U, ‖q y‖ ^ 2 ∂ν := integral_const_mul _ _
    _ ≤ B ^ 2 * (C₀ * ‖ψ‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hqbound (sq_nonneg B)
    _ = (B ^ 2 * C₀) * ‖ψ‖ ^ 2 := (mul_assoc _ _ _).symm

end Smoothability.SpinSpinCCompatibility
