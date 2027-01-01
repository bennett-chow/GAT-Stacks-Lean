import Continuation.SpinCCompatibility.NativeChiralCompatibility

/-! Actual native chiral inclusions and projections in the original full-spinor bundle. -/
noncomputable section
open Bundle Set IndexTheory.Index
open scoped Manifold ContDiff Topology Matrix
namespace Smoothability.SpinSpinCCompatibility
open PositiveCliffordQuaternionic
attribute [local instance] NativeChiralCompatibility_local_1 NativeChiralCompatibility_local_2
  NativeChiralCompatibility_local_3 NativeChiralCompatibility_local_4
  NativeChiralCompatibility_local_5 NativeChiralCompatibility_local_6
  NativeChiralCompatibility_local_7 NativeChiralCompatibility_local_8
  NativeChiralCompatibility_local_9 NativeChiralCompatibility_local_10
  NativeChiralCompatibility_local_11 NativeChiralCompatibility_local_12
  NativeChiralCompatibility_local_13 NativeChiralCompatibility_local_14
  NativeChiralCompatibility_local_15
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ
local notation "E₊" => Module.End.eigenspace (Matrix.toLin' chirality) (1 : ℂ)
local notation "E₋" => Module.End.eigenspace (Matrix.toLin' chirality) (-1 : ℂ)
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)
local notation "Cₛ" => spinCCocycle s.smoothFrameLiftCover
local notation "V₊" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore Cₛ)
local notation "V₋" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore Cₛ)

/-- The native positive fiber enters the original full fiber through its original inclusion. -/
def positiveNativeSpinorInclusion (x : M) : V₊ x →L[ℂ] s.spinorCore.Fiber x :=
  (E₊).subtypeL.comp (positiveFiberEquiv s x).symm.toContinuousLinearMap

/-- The actual original positive projection followed by the fixed native fiber equivalence. -/
def positiveNativeSpinorProjection (x : M) : s.spinorCore.Fiber x →L[ℂ] V₊ x :=
  (positiveFiberEquiv s x).toContinuousLinearMap.comp
    ⟨positiveChiralProjection, continuous_positiveChiralProjection⟩

/-- This is literally the original total-space inclusion after the inverse native equivalence. -/
theorem positiveNativeSpinorInclusion_apply (x : M) (z : V₊ x) :
    positiveNativeSpinorInclusion s x z =
      (s.chiralSpinorInclusion 1 ⟨x, (positiveFiberEquiv s x).symm z⟩).2 := rfl

/-- The projection retains the actual original total-space map. -/
theorem positiveNativeSpinorProjection_apply (x : M) (z : s.spinorCore.Fiber x) :
    positiveNativeSpinorProjection s x z =
      positiveFiberEquiv s x (s.positiveSpinorProjection ⟨x, z⟩).2 := rfl

/-- The same-chirality projection retracts the original inclusion. -/
@[simp] theorem positiveNativeSpinorProjection_inclusion (x : M) (z : V₊ x) :
    positiveNativeSpinorProjection s x (positiveNativeSpinorInclusion s x z) = z := by
  change positiveFiberEquiv s x
    (positiveChiralProjection ((id (α := E₊) ((positiveFiberEquiv s x).symm z)) : S)) = z
  rw [positiveChiralProjection_self]
  exact (positiveFiberEquiv s x).apply_symm_apply z

/-- The original native inclusion is faithful. -/
theorem positiveNativeSpinorInclusion_injective (x : M) :
    Function.Injective (positiveNativeSpinorInclusion s x) :=
  Function.LeftInverse.injective (positiveNativeSpinorProjection_inclusion s x)

/-- The actual native inclusion is smooth for the original total-space topologies. -/
theorem contMDiff_positiveNativeSpinorInclusion :
    ContMDiff (I.prod 𝓘(ℝ, Spin4.positiveSpinors)) (I.prod 𝓘(ℝ, S)) ∞
      (fun p : TotalSpace Spin4.positiveSpinors V₊ =>
        TotalSpace.mk' S p.proj (positiveNativeSpinorInclusion s p.proj p.2)) :=
  s.contMDiff_positiveSpinorInclusion.comp (contMDiff_positiveBundleMapInv s)

/-- The actual native projection is smooth on the original full-spinor total space. -/
theorem contMDiff_positiveNativeSpinorProjection :
    ContMDiff (I.prod 𝓘(ℝ, S)) (I.prod 𝓘(ℝ, Spin4.positiveSpinors)) ∞
      (fun p : TotalSpace S s.spinorCore.Fiber =>
        TotalSpace.mk' Spin4.positiveSpinors p.proj
          (positiveNativeSpinorProjection s p.proj p.2)) :=
  (contMDiff_positiveBundleMap s).comp s.contMDiff_positiveSpinorProjection

/-- The native negative fiber enters the original full fiber through its original inclusion. -/
def negativeNativeSpinorInclusion (x : M) : V₋ x →L[ℂ] s.spinorCore.Fiber x :=
  (E₋).subtypeL.comp (negativeFiberEquiv s x).symm.toContinuousLinearMap

/-- The actual original negative projection followed by the fixed native fiber equivalence. -/
def negativeNativeSpinorProjection (x : M) : s.spinorCore.Fiber x →L[ℂ] V₋ x :=
  (negativeFiberEquiv s x).toContinuousLinearMap.comp
    ⟨negativeChiralProjection, continuous_negativeChiralProjection⟩

/-- This is literally the original total-space inclusion after the inverse native equivalence. -/
theorem negativeNativeSpinorInclusion_apply (x : M) (z : V₋ x) :
    negativeNativeSpinorInclusion s x z =
      (s.chiralSpinorInclusion (-1) ⟨x, (negativeFiberEquiv s x).symm z⟩).2 := rfl

/-- The projection retains the actual original total-space map. -/
theorem negativeNativeSpinorProjection_apply (x : M) (z : s.spinorCore.Fiber x) :
    negativeNativeSpinorProjection s x z =
      negativeFiberEquiv s x (s.negativeSpinorProjection ⟨x, z⟩).2 := rfl

/-- The same-chirality projection retracts the original inclusion. -/
@[simp] theorem negativeNativeSpinorProjection_inclusion (x : M) (z : V₋ x) :
    negativeNativeSpinorProjection s x (negativeNativeSpinorInclusion s x z) = z := by
  change negativeFiberEquiv s x
    (negativeChiralProjection ((id (α := E₋) ((negativeFiberEquiv s x).symm z)) : S)) = z
  rw [negativeChiralProjection_self]
  exact (negativeFiberEquiv s x).apply_symm_apply z

/-- The original native inclusion is faithful. -/
theorem negativeNativeSpinorInclusion_injective (x : M) :
    Function.Injective (negativeNativeSpinorInclusion s x) :=
  Function.LeftInverse.injective (negativeNativeSpinorProjection_inclusion s x)

/-- The actual native inclusion is smooth for the original total-space topologies. -/
theorem contMDiff_negativeNativeSpinorInclusion :
    ContMDiff (I.prod 𝓘(ℝ, Spin4.negativeSpinors)) (I.prod 𝓘(ℝ, S)) ∞
      (fun p : TotalSpace Spin4.negativeSpinors V₋ =>
        TotalSpace.mk' S p.proj (negativeNativeSpinorInclusion s p.proj p.2)) :=
  s.contMDiff_negativeSpinorInclusion.comp (contMDiff_negativeBundleMapInv s)

/-- The actual native projection is smooth on the original full-spinor total space. -/
theorem contMDiff_negativeNativeSpinorProjection :
    ContMDiff (I.prod 𝓘(ℝ, S)) (I.prod 𝓘(ℝ, Spin4.negativeSpinors)) ∞
      (fun p : TotalSpace S s.spinorCore.Fiber =>
        TotalSpace.mk' Spin4.negativeSpinors p.proj
          (negativeNativeSpinorProjection s p.proj p.2)) :=
  (contMDiff_negativeBundleMap s).comp s.contMDiff_negativeSpinorProjection

/-- Opposite-chirality projection annihilates the actual native inclusion. -/
@[simp] theorem positiveNativeSpinorProjection_negativeInclusion (x : M) (z : V₋ x) :
    positiveNativeSpinorProjection s x (negativeNativeSpinorInclusion s x z) = 0 := by
  change positiveFiberEquiv s x
    (positiveChiralProjection ((id (α := E₋) ((negativeFiberEquiv s x).symm z)) : S)) = 0
  rw [positiveChiralProjection_negative]
  exact (positiveFiberEquiv s x).map_zero

/-- Opposite-chirality projection annihilates the actual native inclusion. -/
@[simp] theorem negativeNativeSpinorProjection_positiveInclusion (x : M) (z : V₊ x) :
    negativeNativeSpinorProjection s x (positiveNativeSpinorInclusion s x z) = 0 := by
  change negativeFiberEquiv s x
    (negativeChiralProjection ((id (α := E₊) ((positiveFiberEquiv s x).symm z)) : S)) = 0
  rw [negativeChiralProjection_positive]
  exact (negativeFiberEquiv s x).map_zero

/-- Both actual projections and inclusions reconstruct every original full spinor. -/
theorem nativeSpinorInclusions_projections_add (x : M) (z : s.spinorCore.Fiber x) :
    positiveNativeSpinorInclusion s x (positiveNativeSpinorProjection s x z) +
      negativeNativeSpinorInclusion s x (negativeNativeSpinorProjection s x z) = z := by
  change ((id (α := E₊) ((positiveFiberEquiv s x).symm
    (positiveFiberEquiv s x (positiveChiralProjection z)))) : S) +
    ((id (α := E₋) ((negativeFiberEquiv s x).symm
      (negativeFiberEquiv s x (negativeChiralProjection z)))) : S) = z
  exact (congrArg₂ (fun (p : E₊) (m : E₋) => (p : S) + (m : S))
    ((positiveFiberEquiv s x).symm_apply_apply _)
    ((negativeFiberEquiv s x).symm_apply_apply _)).trans (chiralProjections_add z)

end Smoothability.SpinSpinCCompatibility
