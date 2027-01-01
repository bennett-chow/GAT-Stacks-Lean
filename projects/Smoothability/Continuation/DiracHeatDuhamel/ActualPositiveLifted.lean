import Continuation.DiracHeatDuhamel.LiftedHeatDuhamel
import Continuation.DiracHeatDuhamel.ActualPositiveDerivative
import Continuation.DiracHeatGenerator.ActualPositiveEndpoint

/-! Actual backward-heat curves and derivatives in the original H3 space. -/
noncomputable section
open Bundle Set Filter MeasureTheory IndexTheory.Index
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology NNReal IndexTheory.Index.ComplexSmoothSections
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

private local instance positiveH3NormedAddCommGroup : NormedAddCommGroup W₊ := inferInstance
private local instance positiveH3SeminormedAddCommGroup : SeminormedAddCommGroup W₊ :=
  (positiveH3NormedAddCommGroup s ρ a b ha hb).toSeminormedAddCommGroup

private local instance positiveH3BoundedSMul : IsBoundedSMul ℂ W₊ :=
  @NormedSpace.toIsBoundedSMul ℂ W₊ _
    (positiveH3SeminormedAddCommGroup s ρ a b ha hb)
    (HermitianSectionH3.originalNormedSpace (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb)

local notation "L₊" => Spin4.PositiveL2Space Cₛ s.metric

local notation "Z₊" => HermitianSectionH2.H2 (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "j₂" => HermitianSectionH2.inclusion (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "j₃" => HermitianSectionH3.inclusion (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb

private local instance positiveH3ComplexNormedSpace : NormedSpace ℂ W₊ :=
  HermitianSectionH3.originalNormedSpace (F := Spin4.positiveSpinors) (V := V₊)
    I s.metric ρ a b ha hb

private local instance positiveH3RealNormedSpace : NormedSpace ℝ W₊ :=
  NormedSpace.restrictScalars ℝ ℂ W₊

private local instance positiveH3RealModule : Module ℝ W₊ :=
  (positiveH3RealNormedSpace s ρ a b ha hb).toModule

private local instance positiveH3ComplexModule : Module ℂ W₊ :=
  (positiveH3ComplexNormedSpace s ρ a b ha hb).toModule

private local instance positiveH3RealSMul : SMul ℝ W₊ :=
  (positiveH3RealModule s ρ a b ha hb).toSMul

private local instance positiveH3ComplexSMul : SMul ℂ W₊ :=
  (positiveH3ComplexModule s ρ a b ha hb).toSMul

private local instance positiveH3CompatibleSMul : LinearMap.CompatibleSMul L₊ W₊ ℝ ℂ := by
  constructor
  intro f c x
  change f ((c : ℂ) • x) = (c : ℂ) • f x
  exact f.map_smul (c : ℂ) x

private local instance positiveH3ComplexContinuousSMul : ContinuousSMul ℂ W₊ :=
  IsBoundedSMul.continuousSMul

private local instance positiveH3RealContinuousSMul : ContinuousSMul ℝ W₊ := by
  constructor
  change Continuous (fun z : ℝ × W₊ => (z.1 : ℂ) • z.2)
  exact (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd

private theorem positiveH3_map_hasDerivAt (L : L₊ →L[ℂ] W₊)
    (f : ℝ → L₊) (f' : L₊) (τ : ℝ) (hf : HasDerivAt f f' τ) :
    HasDerivAt (fun r => L (f r)) (L f') τ := by
  let Lr : L₊ →L[ℝ] W₊ := L.restrictScalars ℝ
  apply HasFDerivAt.of_isLittleOTVS
  have h := Lr.isBigOTVS_comp.trans_isLittleOTVS hf.hasFDerivAt.isLittleOTVS
  refine h.congr_left fun r => ?_
  change Lr (f r - f τ - (r - τ) • f') =
    Lr (f r) - Lr (f τ) - (r - τ) • Lr f'
  exact (Lr.map_sub (f r - f τ) ((r - τ) • f')).trans
    (congrArg₂ (fun x y : W₊ => x - y) (Lr.map_sub (f r) (f τ))
      (Lr.map_smul (r - τ) f'))

/-- An original H3 representative of backward heat has the actual lifted H2-square derivative. -/
theorem positiveDiracHeatH3_backward_hasDerivAt_H2
    (u : ℝ → Z₊) (u' : L₊) (Φ : ℝ → W₊) {τ T : ℝ} (hτ : τ ∈ Ioo 0 T)
    (hu : HasDerivAt (fun r => j₂ (u r)) u' τ)
    (hΦ : ∀ r ∈ Ioo 0 T, j₃ (Φ r) =
      positiveDiracHeat s ρ a b ha hb (T - r).toNNReal (j₂ (u r))) :
    HasDerivAt Φ (positiveDiracHeatH3 s ρ a b ha hb (T - τ) (sub_pos.mpr hτ.2)
      (u' + positiveNativeH2DiracSquare s ρ a b ha hb (u τ))) τ := by
  let δ : ℝ := (T - τ) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith [hτ.2]
  have hτδ : τ < T - δ := by dsimp [δ]; linarith [hτ.2]
  let L : L₊ →L[ℂ] W₊ := positiveDiracHeatH3 s ρ a b ha hb δ hδ
  have hL (v : L₊) : j₃ (L v) = positiveDiracHeat s ρ a b ha hb δ.toNNReal v :=
    DFunLike.congr_fun (positiveDiracHeatH3_inclusion s ρ a b ha hb δ hδ) v
  have htime (r : ℝ) (hr : r < T - δ) :
      δ.toNNReal + (T - δ - r).toNNReal = (T - r).toNNReal := by
    apply NNReal.coe_injective
    rw [NNReal.coe_add, Real.coe_toNNReal δ hδ.le,
      Real.coe_toNNReal (T - δ - r) (by linarith),
      Real.coe_toNNReal (T - r) (by linarith)]
    ring
  have hfactor (r : ℝ) (hr : r < T - δ) (v : L₊) :
      j₃ (L (positiveDiracHeat s ρ a b ha hb (T - δ - r).toNNReal v)) =
        positiveDiracHeat s ρ a b ha hb (T - r).toNNReal v :=
    (hL _).trans ((DFunLike.congr_fun (positiveDiracHeat_add s ρ a b ha hb
      δ.toNNReal (T - δ - r).toNNReal) v).symm.trans
        (congrArg (fun t : ℝ≥0 => positiveDiracHeat s ρ a b ha hb t v) (htime r hr)))
  have hh := positiveDiracHeat_backward_hasDerivAt_H2 s ρ a b ha hb u u' hτδ hu
  have hh' := positiveH3_map_hasDerivAt s ρ a b ha hb L
    (fun r => positiveDiracHeat s ρ a b ha hb (T - δ - r).toNNReal (j₂ (u r)))
    (positiveDiracHeat s ρ a b ha hb (T - δ - τ).toNNReal
      (u' + positiveNativeH2DiracSquare s ρ a b ha hb (u τ))) τ hh
  let v := u' + positiveNativeH2DiracSquare s ρ a b ha hb (u τ)
  have he : L (positiveDiracHeat s ρ a b ha hb (T - δ - τ).toNNReal v) =
      positiveDiracHeatH3 s ρ a b ha hb (T - τ) (sub_pos.mpr hτ.2) v := by
    apply positiveDonorH3Inclusion_injective s ρ a b ha hb
    exact (hfactor τ hτδ v).trans
      (DFunLike.congr_fun (positiveDiracHeatH3_inclusion s ρ a b ha hb
        (T - τ) (sub_pos.mpr hτ.2)) v).symm
  change HasDerivAt
    (fun r => L (positiveDiracHeat s ρ a b ha hb (T - δ - r).toNNReal (j₂ (u r))))
    (L (positiveDiracHeat s ρ a b ha hb (T - δ - τ).toNNReal v)) τ at hh'
  have hd := (congrArg (fun z : W₊ => HasDerivAt
    (fun r => L (positiveDiracHeat s ρ a b ha hb (T - δ - r).toNNReal (j₂ (u r)))) z τ)
    he).mp hh'
  have heq : Φ =ᶠ[𝓝 τ]
      (fun r => L (positiveDiracHeat s ρ a b ha hb (T - δ - r).toNNReal (j₂ (u r)))) := by
    filter_upwards [Ioo_mem_nhds hτ.1 hτδ] with r hr
    apply positiveDonorH3Inclusion_injective s ρ a b ha hb
    exact (hΦ r ⟨hr.1, by linarith [hr.2]⟩).trans (hfactor r hr.2 (j₂ (u r))).symm
  exact heq.hasFDerivAt_iff.mpr hd

/-- The original backward H3 heat curve, extended by zero
where the remaining time is nonpositive. -/
def positiveDiracBackwardHeatH3 (T : ℝ) (u : ℝ → L₊) (r : ℝ) : W₊ :=
  if hr : 0 < T - r then positiveDiracHeatH3 s ρ a b ha hb (T - r) hr (u r) else 0

/-- Inside the positive-time interval the constructed curve is the actual original lifted heat. -/
theorem positiveDiracBackwardHeatH3_eq (T : ℝ) (u : ℝ → L₊)
    (r : ℝ) (hr : r ∈ Ioo 0 T) :
    positiveDiracBackwardHeatH3 s ρ a b ha hb T u r =
      positiveDiracHeatH3 s ρ a b ha hb (T - r) (sub_pos.mpr hr.2) (u r) :=
  dite_eq_left (sub_pos.mpr hr.2)

/-- An actual original H2 forcing equation gives the constructed H3 Duhamel curve derivative. -/
theorem positiveDiracBackwardHeatH3_hasDerivAt
    (u : ℝ → Z₊) (f : L₊) {τ T : ℝ} (hτ : τ ∈ Ioo 0 T)
    (hu : HasDerivAt (fun r => j₂ (u r))
      (f - positiveNativeH2DiracSquare s ρ a b ha hb (u τ)) τ) :
    HasDerivAt (positiveDiracBackwardHeatH3 s ρ a b ha hb T (fun r => j₂ (u r)))
      (positiveDiracHeatH3 s ρ a b ha hb (T - τ) (sub_pos.mpr hτ.2) f) τ := by
  have hΦ (r : ℝ) (hr : r ∈ Ioo 0 T) :
      j₃ (positiveDiracBackwardHeatH3 s ρ a b ha hb T (fun r => j₂ (u r)) r) =
        positiveDiracHeat s ρ a b ha hb (T - r).toNNReal (j₂ (u r)) :=
    (congrArg j₃ (positiveDiracBackwardHeatH3_eq s ρ a b ha hb T
      (fun r => j₂ (u r)) r hr)).trans
        (DFunLike.congr_fun (positiveDiracHeatH3_inclusion s ρ a b ha hb
          (T - r) (sub_pos.mpr hr.2)) (j₂ (u r)))
  have hd := positiveDiracHeatH3_backward_hasDerivAt_H2 s ρ a b ha hb u
    (f - positiveNativeH2DiracSquare s ρ a b ha hb (u τ))
    (positiveDiracBackwardHeatH3 s ρ a b ha hb T (fun r => j₂ (u r))) hτ hu hΦ
  simpa only [sub_add_cancel] using hd

end Smoothability.SpinSpinCCompatibility
