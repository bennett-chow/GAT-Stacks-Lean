import SpinCIndex.evidence.ProCocycleColumnConsumer

/-! Joint evaluation maps for the SAME canonical original spin-c coframes.
These supply the source-frame family input on one retained original chart;
they do not construct a joint exponential branch or parallel transport. -/

noncomputable section
open Bundle DifferentialGeometry Set
open IndexTheory.Index.Spin4
open IndexTheory.SpinCIndex.ProCocycleColumnConsumer
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProCocycleFamilyConsumer

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} (C : SpinCCocycle4 I M ι)

local instance : FiniteDimensional ℝ positiveSpinors :=
  FiniteDimensional.trans ℝ ℂ positiveSpinors
local instance : FiniteDimensional ℝ negativeSpinors :=
  FiniteDimensional.trans ℝ ℂ negativeSpinors

/-- Joint center-and-vector smoothness of the actual positive inverse frame. -/
theorem positiveChartCoframe_inverse_joint (i : ι) :
    ContMDiffOn (I.prod 𝓘(ℝ, positiveSpinors)) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z : M × positiveSpinors =>
        (⟨z.1, (positiveChartCoframe C i z.1).symm z.2⟩ :
          TotalSpace positiveSpinors C.positiveCore.Fiber)) (C.baseSet i ×ˢ univ) := by
  let e := C.positiveRealCore.localTriv i
  let : MemTrivializationAtlas e := ⟨⟨i, rfl⟩⟩
  apply (e.contMDiffOn_iff (IB := I) (fun z hz => hz.1)).mpr
  refine ⟨contMDiffOn_fst, ?_⟩
  change ContMDiffOn (I.prod 𝓘(ℝ, positiveSpinors)) 𝓘(ℝ, positiveSpinors) ∞
    (fun z : M × positiveSpinors =>
      positiveChartCoframe C i z.1 ((positiveChartCoframe C i z.1).symm z.2)) _
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    (contMDiffOn_snd : ContMDiffOn (I.prod 𝓘(ℝ, positiveSpinors))
      𝓘(ℝ, positiveSpinors) ∞ (fun z : M × positiveSpinors => z.2)
      (C.baseSet i ×ˢ univ))

/-- Joint smoothness of the actual positive forward coframe. -/
theorem positiveChartCoframe_forward_joint (i : ι) :
    ContMDiffOn (I.prod 𝓘(ℝ, positiveSpinors)) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun v : TotalSpace positiveSpinors C.positiveCore.Fiber =>
        (v.proj, positiveChartCoframe C i v.proj v.2))
      (TotalSpace.proj ⁻¹' C.baseSet i) := by
  let e := C.positiveRealCore.localTriv i
  let : MemTrivializationAtlas e := ⟨⟨i, rfl⟩⟩
  exact e.contMDiffOn

/-- Joint center-and-vector smoothness of the actual negative inverse frame. -/
theorem negativeChartCoframe_inverse_joint (i : ι) :
    ContMDiffOn (I.prod 𝓘(ℝ, negativeSpinors)) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z : M × negativeSpinors =>
        (⟨z.1, (negativeChartCoframe C i z.1).symm z.2⟩ :
          TotalSpace negativeSpinors C.negativeCore.Fiber)) (C.baseSet i ×ˢ univ) := by
  let e := C.negativeRealCore.localTriv i
  let : MemTrivializationAtlas e := ⟨⟨i, rfl⟩⟩
  apply (e.contMDiffOn_iff (IB := I) (fun z hz => hz.1)).mpr
  refine ⟨contMDiffOn_fst, ?_⟩
  change ContMDiffOn (I.prod 𝓘(ℝ, negativeSpinors)) 𝓘(ℝ, negativeSpinors) ∞
    (fun z : M × negativeSpinors =>
      negativeChartCoframe C i z.1 ((negativeChartCoframe C i z.1).symm z.2)) _
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    (contMDiffOn_snd : ContMDiffOn (I.prod 𝓘(ℝ, negativeSpinors))
      𝓘(ℝ, negativeSpinors) ∞ (fun z : M × negativeSpinors => z.2)
      (C.baseSet i ×ˢ univ))

/-- Joint smoothness of the actual negative forward coframe. -/
theorem negativeChartCoframe_forward_joint (i : ι) :
    ContMDiffOn (I.prod 𝓘(ℝ, negativeSpinors)) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun v : TotalSpace negativeSpinors C.negativeCore.Fiber =>
        (v.proj, negativeChartCoframe C i v.proj v.2))
      (TotalSpace.proj ⁻¹' C.baseSet i) := by
  let e := C.negativeRealCore.localTriv i
  let : MemTrivializationAtlas e := ⟨⟨i, rfl⟩⟩
  exact e.contMDiffOn

#check @positiveChartCoframe_inverse_joint
#check @positiveChartCoframe_forward_joint
#check @negativeChartCoframe_inverse_joint
#check @negativeChartCoframe_forward_joint
#print axioms positiveChartCoframe_inverse_joint
#print axioms positiveChartCoframe_forward_joint
#print axioms negativeChartCoframe_inverse_joint
#print axioms negativeChartCoframe_forward_joint

end IndexTheory.SpinCIndex.ProCocycleFamilyConsumer
