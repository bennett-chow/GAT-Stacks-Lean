import Continuation.DiracL2Cutoff.SmoothNormCompatibility
import Continuation.DiracL2Cutoff.OriginalCutoffL2
import Continuation.DiracL2Cutoff.UniformValueTransfer

/-! Original smooth L2 bounds for the literal chiral cutoff chart values. -/
noncomputable section
open Bundle Set Filter MeasureTheory IndexTheory.Index
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology IndexTheory.Index.ComplexSmoothSections
namespace Smoothability.SpinSpinCCompatibility
attribute [local instance] energyResolventCompatibility_positive_norm
  energyResolventCompatibility_positive_inner energyResolventCompatibility_positive_real
  energyResolventCompatibility_negative_norm energyResolventCompatibility_negative_inner
  energyResolventCompatibility_negative_real
attribute [local instance] H1Compatibility_local_1 H1Compatibility_local_2
  H1Compatibility_local_3 H1Compatibility_local_4 H1Compatibility_local_5
  H1Compatibility_local_6 H1Compatibility_local_7 H1Compatibility_local_8
  H1Compatibility_local_9 H1Compatibility_local_10 H1Compatibility_local_11
  H1Compatibility_local_12 H1Compatibility_local_13 H1Compatibility_local_14
  H1Compatibility_local_15
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
variable {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] (s : TangentSpinLift I M)
private local instance cutoffValueBorel : MeasurableSpace M := borel M
private local instance cutoffValueBorelSpace : BorelSpace M := ⟨rfl⟩
open HermitianSectionL2 HermitianSectionH1 HermitianSectionChartL2

open PositiveCliffordQuaternionic Spin4.BundleSquareTransport4.Helpers
local notation "E(" r ")" => Module.End.eigenspace (Matrix.toLin' chirality) r

/-- A single constant bounds every literal smooth positive cutoff chart value
by the original L2 norm of the same section. -/
theorem exists_positiveNativeChartValue_L2_bound
    (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (χ : M → ℝ) ⊆ s.smoothFrameLiftCover.cover d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ψ : Spin4.PositiveSmoothL2
      (spinCCocycle s.smoothFrameLiftCover) s.metric,
      ‖smoothChartL2 I s.metric c d χ.contMDiff hc hd ψ‖ ≤ K * ‖ψ‖ := by
  obtain ⟨C, hC, hraw⟩ := exists_originalCutoffCoordinates_nativeL2_bound s c d χ hc hd
  let Ψ : ContMDiffSection I E(1) ∞ (s.chiralSpinorCore 1).Fiber →
      s.SmoothSpinorL2 := fun φ => s.nativePositiveSpinorInclusion φ
  let f := fun φ => nativeCutoffCoordinatesModel s c d χ (s.toSpinorSection (Ψ φ))
  let g := fun φ => chartCoordinatesLinear I c d χ (positiveSmoothSectionEquiv s φ)
  let U := modelEquiv.toContinuousLinearMap.restrictScalars ℝ
  let e : Spin4.positiveSpinors →ₗᵢ[ℝ] Spin4.SpinorFiber :=
    ⟨Spin4.positiveSpinors.subtype.restrictScalars ℝ, fun _ => rfl⟩
  have he (φ : ContMDiffSection I E(1) ∞ (s.chiralSpinorCore 1).Fiber)
      (y : EuStd) : e (g φ y) = U (f φ (toEuclidean.symm y)) :=
    (positiveCutoffCoordinates_coe s c d χ hd φ y).trans
      (congrArg U (originalCutoffCoordinates_eq_nativeModel s c d χ
        (s.toSpinorSection (Ψ φ)) y))
  obtain ⟨K, hK, h⟩ := exists_coordinate_eLpNorm_bound_of_native_haar
    e U f g (fun φ => ‖Ψ φ‖) (fun _ => norm_nonneg _)
    (fun φ => (hraw (Ψ φ)).1)
    (fun φ => chartCoordinates_memLp I c d χ.contMDiff hc hd
      (positiveSmoothSectionEquiv s φ)) he ⟨C, hC, fun φ => (hraw (Ψ φ)).2⟩
  refine ⟨K, hK, fun ψ => ?_⟩
  obtain ⟨φ, rfl⟩ := (positiveSmoothL2Equiv s).surjective ψ
  have hφ := h φ
  have hn : ‖positiveSmoothL2Equiv s φ‖ = ‖Ψ φ‖ := positiveSmoothL2_norm_native s φ
  rw [← hn] at hφ
  have hval :
      ‖smoothChartL2 I s.metric c d χ.contMDiff hc hd (positiveSmoothL2Equiv s φ)‖ =
        (eLpNorm (g φ) 2 volume).toReal := by
    simp only [smoothChartL2, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp]
    rfl
  exact hval.le.trans hφ

/-- A single constant bounds every literal smooth negative cutoff chart value
by the original L2 norm of the same section. -/
theorem exists_negativeNativeChartValue_L2_bound
    (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (χ : M → ℝ) ⊆ s.smoothFrameLiftCover.cover d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ψ : Spin4.NegativeSmoothL2
      (spinCCocycle s.smoothFrameLiftCover) s.metric,
      ‖smoothChartL2 I s.metric c d χ.contMDiff hc hd ψ‖ ≤ K * ‖ψ‖ := by
  obtain ⟨C, hC, hraw⟩ := exists_originalCutoffCoordinates_nativeL2_bound s c d χ hc hd
  let Ψ : ContMDiffSection I E((-1)) ∞ (s.chiralSpinorCore (-1)).Fiber →
      s.SmoothSpinorL2 := fun φ => s.nativeNegativeSpinorInclusion φ
  let f := fun φ => nativeCutoffCoordinatesModel s c d χ (s.toSpinorSection (Ψ φ))
  let g := fun φ => chartCoordinatesLinear I c d χ (negativeSmoothSectionEquiv s φ)
  let U := modelEquiv.toContinuousLinearMap.restrictScalars ℝ
  let e : Spin4.negativeSpinors →ₗᵢ[ℝ] Spin4.SpinorFiber :=
    ⟨Spin4.negativeSpinors.subtype.restrictScalars ℝ, fun _ => rfl⟩
  have he (φ : ContMDiffSection I E((-1)) ∞ (s.chiralSpinorCore (-1)).Fiber)
      (y : EuStd) : e (g φ y) = U (f φ (toEuclidean.symm y)) :=
    (negativeCutoffCoordinates_coe s c d χ hd φ y).trans
      (congrArg U (originalCutoffCoordinates_eq_nativeModel s c d χ
        (s.toSpinorSection (Ψ φ)) y))
  obtain ⟨K, hK, h⟩ := exists_coordinate_eLpNorm_bound_of_native_haar
    e U f g (fun φ => ‖Ψ φ‖) (fun _ => norm_nonneg _)
    (fun φ => (hraw (Ψ φ)).1)
    (fun φ => chartCoordinates_memLp I c d χ.contMDiff hc hd
      (negativeSmoothSectionEquiv s φ)) he ⟨C, hC, fun φ => (hraw (Ψ φ)).2⟩
  refine ⟨K, hK, fun ψ => ?_⟩
  obtain ⟨φ, rfl⟩ := (negativeSmoothL2Equiv s).surjective ψ
  have hφ := h φ
  have hn : ‖negativeSmoothL2Equiv s φ‖ = ‖Ψ φ‖ := negativeSmoothL2_norm_native s φ
  rw [← hn] at hφ
  have hval :
      ‖smoothChartL2 I s.metric c d χ.contMDiff hc hd (negativeSmoothL2Equiv s φ)‖ =
        (eLpNorm (g φ) 2 volume).toReal := by
    simp only [smoothChartL2, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp]
    rfl
  exact hval.le.trans hφ

end Smoothability.SpinSpinCCompatibility
