import Continuation.DiracChiralTransport.NativeInclusion
import Continuation.SpinCCompatibility.NativeSmoothDirac

/-! The actual native chiral Dirac operators intertwine with the original full operator. -/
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

local notation "D₊" => Spin4.bundleDiracPlus (Aₛ) s.metric
  (metricCoframe s.smoothFrameLiftCover)
local notation "D₋" => Spin4.bundleDiracMinus (Aₛ) s.metric
  (metricCoframe s.smoothFrameLiftCover)

/-- The actual positive native Dirac is a genuine restriction of the original full operator. -/
theorem nativeDiracPlus_inclusion (ψ : ∀ y, V₊ y) (x : M)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, Spin4.positiveSpinors))
      (fun y => TotalSpace.mk' Spin4.positiveSpinors y (ψ y)) x) :
    s.spinorDirac (fun y => positiveNativeSpinorInclusion s y (ψ y)) x =
      negativeNativeSpinorInclusion s x ((D₊) ψ x) := by
  let ψo : ∀ y, (s.chiralSpinorCore 1).Fiber y :=
    fun y => (positiveFiberEquiv s y).symm (ψ y)
  have hψo : MDifferentiableAt I (I.prod 𝓘(ℝ, E₊))
      (fun y => TotalSpace.mk' E₊ y (ψo y)) x :=
    ((contMDiff_positiveBundleMapInv s).mdifferentiableAt (by simp)).comp x hψ
  have hn := nativeDiracPlus_intertwines s ψo x hψo
  have ht : (fun y => positiveFiberEquiv s y (ψo y)) = ψ :=
    funext fun y => (positiveFiberEquiv s y).apply_symm_apply (ψ y)
  rw [ht] at hn
  have hi := congrArg (fun z : s.spinorCore.TotalSpace => id (α := S) z.2)
    (s.positiveSpinorDirac_inclusion x ψo hψo)
  have hj : negativeNativeSpinorInclusion s x
      (negativeFiberEquiv s x (s.positiveSpinorDirac ψo x)) =
        (s.chiralSpinorInclusion (-1) ⟨x, s.positiveSpinorDirac ψo x⟩).2 :=
    congrArg (fun z : (s.chiralSpinorCore (-1)).Fiber x => ((id (α := E₋) z) : S))
      ((negativeFiberEquiv s x).symm_apply_apply (s.positiveSpinorDirac ψo x))
  exact hi.symm.trans (hj.symm.trans
    (congrArg (negativeNativeSpinorInclusion s x) hn).symm)

/-- The actual negative native Dirac is a genuine restriction of the original full operator. -/
theorem nativeDiracMinus_inclusion (ψ : ∀ y, V₋ y) (x : M)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, Spin4.negativeSpinors))
      (fun y => TotalSpace.mk' Spin4.negativeSpinors y (ψ y)) x) :
    s.spinorDirac (fun y => negativeNativeSpinorInclusion s y (ψ y)) x =
      positiveNativeSpinorInclusion s x ((D₋) ψ x) := by
  let ψo : ∀ y, (s.chiralSpinorCore (-1)).Fiber y :=
    fun y => (negativeFiberEquiv s y).symm (ψ y)
  have hψo : MDifferentiableAt I (I.prod 𝓘(ℝ, E₋))
      (fun y => TotalSpace.mk' E₋ y (ψo y)) x :=
    ((contMDiff_negativeBundleMapInv s).mdifferentiableAt (by simp)).comp x hψ
  have hn := nativeDiracMinus_intertwines s ψo x hψo
  have ht : (fun y => negativeFiberEquiv s y (ψo y)) = ψ :=
    funext fun y => (negativeFiberEquiv s y).apply_symm_apply (ψ y)
  rw [ht] at hn
  have hi := congrArg (fun z : s.spinorCore.TotalSpace => id (α := S) z.2)
    (s.negativeSpinorDirac_inclusion x ψo hψo)
  have hj : positiveNativeSpinorInclusion s x
      (positiveFiberEquiv s x (s.negativeSpinorDirac ψo x)) =
        (s.chiralSpinorInclusion 1 ⟨x, s.negativeSpinorDirac ψo x⟩).2 :=
    congrArg (fun z : (s.chiralSpinorCore 1).Fiber x => ((id (α := E₊) z) : S))
      ((positiveFiberEquiv s x).symm_apply_apply (s.negativeSpinorDirac ψo x))
  exact hi.symm.trans (hj.symm.trans
    (congrArg (positiveNativeSpinorInclusion s x) hn).symm)

/-- The actual positive native square agrees with the same original full Dirac square. -/
theorem nativeDiracSquarePlus_inclusion (ψ : ∀ y, V₊ y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, Spin4.positiveSpinors)) ∞
      (fun y => TotalSpace.mk' Spin4.positiveSpinors y (ψ y))) (x : M) :
    s.spinorDirac (s.spinorDirac (fun y => positiveNativeSpinorInclusion s y (ψ y))) x =
      positiveNativeSpinorInclusion s x ((D₋) ((D₊) ψ) x) := by
  have hD := contMDiff_nativeDiracPlus s (⟨ψ, hψ⟩ : ContMDiffSection I
    Spin4.positiveSpinors ∞ V₊)
  have h := nativeDiracMinus_inclusion s ((D₊) ψ) x ((hD x).mdifferentiableAt (by simp))
  have hi : (fun y => negativeNativeSpinorInclusion s y ((D₊) ψ y)) =
      s.spinorDirac (fun y => positiveNativeSpinorInclusion s y (ψ y)) :=
    funext fun y => (nativeDiracPlus_inclusion s ψ y
      ((hψ y).mdifferentiableAt (by simp))).symm
  rw [hi] at h
  exact h

/-- The actual negative native square agrees with the same original full Dirac square. -/
theorem nativeDiracSquareMinus_inclusion (ψ : ∀ y, V₋ y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, Spin4.negativeSpinors)) ∞
      (fun y => TotalSpace.mk' Spin4.negativeSpinors y (ψ y))) (x : M) :
    s.spinorDirac (s.spinorDirac (fun y => negativeNativeSpinorInclusion s y (ψ y))) x =
      negativeNativeSpinorInclusion s x ((D₊) ((D₋) ψ) x) := by
  have hD := contMDiff_nativeDiracMinus s (⟨ψ, hψ⟩ : ContMDiffSection I
    Spin4.negativeSpinors ∞ V₋)
  have h := nativeDiracPlus_inclusion s ((D₋) ψ) x ((hD x).mdifferentiableAt (by simp))
  have hi : (fun y => positiveNativeSpinorInclusion s y ((D₋) ψ y)) =
      s.spinorDirac (fun y => negativeNativeSpinorInclusion s y (ψ y)) :=
    funext fun y => (nativeDiracMinus_inclusion s ψ y
      ((hψ y).mdifferentiableAt (by simp))).symm
  rw [hi] at h
  exact h

end Smoothability.SpinSpinCCompatibility
