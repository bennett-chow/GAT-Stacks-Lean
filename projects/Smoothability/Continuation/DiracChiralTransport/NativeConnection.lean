import Continuation.DiracChiralTransport.NativeInclusion

/-! The actual chiral inclusions intertwine the original covariant derivatives. -/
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

local notation "Aₛ" => spinCConnectionForms s.smoothFrameLiftCover

private theorem originalCoordinates_self_injective (x : M) :
    Function.Injective (originalCoordinates s x x) := by
  intro a b h
  have hx := s.smoothFrameLiftCover.mem_cover x
  apply ((s.spinorConnectionChart x).continuousLinearEquivAt ℂ x hx).injective
  exact ((Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℂ)
    (s.spinorConnectionChart x) hx a).symm.trans h).trans
      (Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℂ)
        (s.spinorConnectionChart x) hx b)

/-- Coordinates of the actual inclusion agree with the fixed original fiber identification. -/
theorem positiveNativeSpinorInclusion_coordinates (x : M) (z : V₊ x) :
    modelEquiv (originalCoordinates s x x (positiveNativeSpinorInclusion s x z)) =
      ((id (α := Spin4.positiveSpinors) z) : Spin4.SpinorFiber) := by
  have h := chiralFiberEquiv_coe s 1 x ((positiveFiberEquiv s x).symm z)
  exact h.symm.trans (congrArg
    (fun w : V₊ x => ((id (α := Spin4.positiveSpinors) w) : Spin4.SpinorFiber))
    ((positiveFiberEquiv s x).apply_symm_apply z))

/-- The actual positive inclusion intertwines the connections on differentiable sections. -/
theorem positiveNativeConnection_inclusion (ψ : ∀ y, V₊ y) (x : M)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, Spin4.positiveSpinors))
      (fun y => TotalSpace.mk' Spin4.positiveSpinors y (ψ y)) x) (v : TangentSpace I x) :
    s.spinConnection (fun y => positiveNativeSpinorInclusion s y (ψ y)) x v =
      positiveNativeSpinorInclusion s x ((Aₛ).positiveCovariantDerivative ψ x v) := by
  let ψo : ∀ y, (s.chiralSpinorCore 1).Fiber y :=
    fun y => (positiveFiberEquiv s y).symm (ψ y)
  have hψo : MDifferentiableAt I (I.prod 𝓘(ℝ, E₊))
      (fun y => TotalSpace.mk' E₊ y (ψo y)) x :=
    ((contMDiff_positiveBundleMapInv s).mdifferentiableAt (by simp)).comp x hψ
  have hn := positiveConnection_native s ψo x hψo v
  have ht : (fun y => positiveFiberEquiv s y (ψo y)) = ψ :=
    funext fun y => (positiveFiberEquiv s y).apply_symm_apply (ψ y)
  rw [ht] at hn
  apply originalCoordinates_self_injective s x
  apply modelEquiv.injective
  exact hn.symm.trans (positiveNativeSpinorInclusion_coordinates s x
    ((Aₛ).positiveCovariantDerivative ψ x v)).symm

/-- Coordinates of the actual inclusion agree with the fixed original fiber identification. -/
theorem negativeNativeSpinorInclusion_coordinates (x : M) (z : V₋ x) :
    modelEquiv (originalCoordinates s x x (negativeNativeSpinorInclusion s x z)) =
      ((id (α := Spin4.negativeSpinors) z) : Spin4.SpinorFiber) := by
  have h := chiralFiberEquiv_coe s (-1) x ((negativeFiberEquiv s x).symm z)
  exact h.symm.trans (congrArg
    (fun w : V₋ x => ((id (α := Spin4.negativeSpinors) w) : Spin4.SpinorFiber))
    ((negativeFiberEquiv s x).apply_symm_apply z))

/-- The actual negative inclusion intertwines the connections on differentiable sections. -/
theorem negativeNativeConnection_inclusion (ψ : ∀ y, V₋ y) (x : M)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, Spin4.negativeSpinors))
      (fun y => TotalSpace.mk' Spin4.negativeSpinors y (ψ y)) x) (v : TangentSpace I x) :
    s.spinConnection (fun y => negativeNativeSpinorInclusion s y (ψ y)) x v =
      negativeNativeSpinorInclusion s x ((Aₛ).negativeCovariantDerivative ψ x v) := by
  let ψo : ∀ y, (s.chiralSpinorCore (-1)).Fiber y :=
    fun y => (negativeFiberEquiv s y).symm (ψ y)
  have hψo : MDifferentiableAt I (I.prod 𝓘(ℝ, E₋))
      (fun y => TotalSpace.mk' E₋ y (ψo y)) x :=
    ((contMDiff_negativeBundleMapInv s).mdifferentiableAt (by simp)).comp x hψ
  have hn := negativeConnection_native s ψo x hψo v
  have ht : (fun y => negativeFiberEquiv s y (ψo y)) = ψ :=
    funext fun y => (negativeFiberEquiv s y).apply_symm_apply (ψ y)
  rw [ht] at hn
  apply originalCoordinates_self_injective s x
  apply modelEquiv.injective
  exact hn.symm.trans (negativeNativeSpinorInclusion_coordinates s x
    ((Aₛ).negativeCovariantDerivative ψ x v)).symm

end Smoothability.SpinSpinCCompatibility
