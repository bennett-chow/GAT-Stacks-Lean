import Continuation.DiracHeatKernel.All

/-! Genuine matrix elements of the original two-fiber spectral kernels. -/
noncomputable section
open Bundle Set MeasureTheory IndexTheory.Index
open DifferentialGeometry.Integral.Measure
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
variable {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] (s : TangentSpinLift I M)
private local instance nativeH3EvaluationBorel : MeasurableSpace M := borel M
private local instance nativeH3EvaluationBorelSpace : BorelSpace M := ⟨rfl⟩
open HermitianSectionH1
variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ s.smoothFrameLiftCover.cover (b j))
attribute [local instance] positiveEnergyH1Inner positiveEnergyL2Inner
  positiveEnergyTargetInner positiveEnergyH1Complete
  negativeEnergyH1Inner negativeEnergyL2Inner negativeEnergyTargetInner negativeEnergyH1Complete

local notation "Cₛ" => spinCCocycle s.smoothFrameLiftCover
local notation "V₊" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore Cₛ)
local notation "V₋" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore Cₛ)
local notation "W₊" => HermitianSectionH3.H3 (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "W₋" => HermitianSectionH3.H3 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb

private local instance positiveFiberComplete (x : M) : CompleteSpace (V₊ x) := by
  let : FiniteDimensional ℂ (V₊ x) :=
    VectorBundle.finiteDimensional ℂ Spin4.positiveSpinors V₊ x
  exact FiniteDimensional.complete ℂ (V₊ x)

private local instance negativeFiberComplete (x : M) : CompleteSpace (V₋ x) := by
  let : FiniteDimensional ℂ (V₋ x) :=
    VectorBundle.finiteDimensional ℂ Spin4.negativeSpinors V₋ x
  exact FiniteDimensional.complete ℂ (V₋ x)

/-- A scalar matrix element between the two original fibers has the actual spectral sum. -/
example {t : ℝ} (ht : 0 < t) (x y : M) (v : V₊ x) (w : V₊ y) :
    HasSum (fun j : positiveDiracEnergyMode s ρ a b ha hb =>
      (Real.exp (-t * positiveDiracEnergyRate s ρ a b ha hb j) : ℂ) *
        inner ℂ (positiveDiracEnergyModeSection s ρ a b ha hb j y) w *
        inner ℂ v (positiveDiracEnergyModeSection s ρ a b ha hb j x))
      (inner ℂ v (positiveDiracHeatKernel s ρ a b ha hb t x y w)) := by
  have h := (positiveDiracHeatKernel_hasSum s ρ a b ha hb ht x y).mapL
    ((innerSL ℂ v).comp (ContinuousLinearMap.apply ℂ (V₊ x) w))
  apply h.congr_fun
  intro j
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    innerSL_apply_apply, smul_apply, InnerProductSpace.rankOne_apply,
    inner_smul_right, RCLike.real_smul_eq_coe_smul (K := ℂ), mul_assoc]
  rfl

/-- A scalar matrix element between the two original fibers has the actual spectral sum. -/
example {t : ℝ} (ht : 0 < t) (x y : M) (v : V₋ x) (w : V₋ y) :
    HasSum (fun j : negativeDiracEnergyMode s ρ a b ha hb =>
      (Real.exp (-t * negativeDiracEnergyRate s ρ a b ha hb j) : ℂ) *
        inner ℂ (negativeDiracEnergyModeSection s ρ a b ha hb j y) w *
        inner ℂ v (negativeDiracEnergyModeSection s ρ a b ha hb j x))
      (inner ℂ v (negativeDiracHeatKernel s ρ a b ha hb t x y w)) := by
  have h := (negativeDiracHeatKernel_hasSum s ρ a b ha hb ht x y).mapL
    ((innerSL ℂ v).comp (ContinuousLinearMap.apply ℂ (V₋ x) w))
  apply h.congr_fun
  intro j
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    innerSL_apply_apply, smul_apply, InnerProductSpace.rankOne_apply,
    inner_smul_right, RCLike.real_smul_eq_coe_smul (K := ℂ), mul_assoc]
  rfl

end Smoothability.SpinSpinCCompatibility
