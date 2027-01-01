/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/


import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.CylinderTransfer
import DifferentialGeometry.Bundle.TangentOpenRestriction
import DifferentialGeometry.Geometry.Metric.Family.Continuity
import DifferentialGeometry.Tensor.RSTensor.Coordinates.BundleBasis

/-! # Intrinsic realization of the bilinear limit on the punctured chart -/

noncomputable section
open Set Bundle Manifold TopologicalSpace
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness BryantBlueprint
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
namespace BryantLaw
private local instance : Fact (Module.finrank ℝ LinkAmbient = 3 + 1) := ⟨by simp [LinkAmbient]⟩
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "UTwo" => Tensor0SField (I := I₄) (M := puncturedBlowdown) (n := ∞) 2

private def uncurriedBilinear (B : CartesianBilinear) : Tensor0SModel 2 ℝ (Euc 4) :=
  ((continuousMultilinearCurryFin1 ℝ (Euc 4) ℝ).symm.toContinuousLinearMap.comp B).uncurryLeft

private theorem uncurriedBilinear_apply (B : CartesianBilinear) (v : Fin 2 → Euc 4) :
    uncurriedBilinear B v = B (v 0) (v 1) := rfl

private def uncurriedBilinearL : CartesianBilinear →L[ℝ] Tensor0SModel 2 ℝ (Euc 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := uncurriedBilinear
      map_add' := fun B C => by ext v; rfl
      map_smul' := fun c B => by ext v; rfl }

set_option backward.isDefEq.respectTransparency false in
private theorem punctured_symmL (y x : puncturedBlowdown) :
    (trivializationAt (Euc 4) (TangentSpace I₄) y).symmL ℝ x = (1 : Euc 4 →L[ℝ] Euc 4) := by
  have h : (x : Euc 4) ∈ (chartAt (Euc 4) (y : Euc 4)).source := Set.mem_univ _
  have hx : x ∈ (chartAt (Euc 4) y).source := by
    rw [Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source]
    exact h
  rw [TangentBundle.symmL_trivializationAt_eq_core hx,tangentCoordChange_opens y x x h,
    TangentBundle.coordChange_model_space]

set_option backward.isDefEq.respectTransparency false in
private theorem bilinear_localCoords (A : Euc 4 → CartesianBilinear) (x₀ x : puncturedBlowdown) :
    letI := tensor0SBundleTopology (I := I₄) (M := puncturedBlowdown) 2
    ((trivializationAt (Tensor0SModel 2 ℝ (Euc 4)) (fun y => Tensor0SSpace 2 I₄ y) x₀)
      ⟨x, Tensor0SSpace.ofModel (uncurriedBilinear (A x))⟩).2 = uncurriedBilinearL (A x) := by
  ext v
  rw [Tensor0SSpace.trivializationAt_apply]
  simp only [punctured_symmL]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Every spatially smooth Cartesian bilinear limit defines an honest smooth
two-tensor on the full punctured chart. Its slots are the original Euclidean
directions, without any frame changes. -/
def puncturedTensor (A : Euc 4 → CartesianBilinear)
    (hA : ContDiffOn ℝ ∞ A (puncturedBlowdown : Set (Euc 4))) : UTwo := by
  unfold Tensor0SField
  letI := tensor0SBundleTopology (I := I₄) (M := puncturedBlowdown) 2
  refine ⟨fun x => Tensor0SSpace.ofModel (uncurriedBilinear (A x)), ?_⟩
  intro x₀
  rw [contMDiffAt_section]
  simp_rw [bilinear_localCoords]
  exact uncurriedBilinearL.contMDiffAt.comp x₀
    (contMDiffAt_subtype_iff.mpr ((hA.contDiffAt
      (puncturedBlowdown.isOpen.mem_nhds x₀.property)).contMDiffAt))

theorem puncturedTensor_apply (A : Euc 4 → CartesianBilinear)
    (hA : ContDiffOn ℝ ∞ A (puncturedBlowdown : Set (Euc 4))) (y : puncturedBlowdown)
    (v : Fin 2 → Euc 4) : puncturedTensor A hA y v = A y (v 0) (v 1) := rfl

/-- Extension in the time parameter for a family known to be smooth on the
time interval of the limit equation. -/
def puncturedTensorAt (A : ℝ → Euc 4 → CartesianBilinear) (t : ℝ) : UTwo := by
  classical
  exact if h : ContDiffOn ℝ ∞ (A t) (puncturedBlowdown : Set (Euc 4)) then
    puncturedTensor (A t) h else 0

theorem puncturedTensorAt_eq (A : ℝ → Euc 4 → CartesianBilinear) {t : ℝ}
    (ht : ContDiffOn ℝ ∞ (A t) (puncturedBlowdown : Set (Euc 4))) :
    puncturedTensorAt A t = puncturedTensor (A t) ht := by
  simp [puncturedTensorAt,ht]

set_option backward.isDefEq.respectTransparency false in
/-- Joint continuity of the extracted Cartesian limit gives genuine
tensor-bundle continuity on a closed time interval. -/
theorem puncturedTensorAt_continuous {K : Set ℝ} (A : ℝ → Euc 4 → CartesianBilinear)
    (hs : ∀ t ∈ K, ContDiffOn ℝ ∞ (A t) (puncturedBlowdown : Set (Euc 4)))
    (hc : Continuous (fun q : K × puncturedBlowdown => A q.1 q.2)) :
    tensor0SFamilyContinuousOnSet (I := I₄) 2 K (fun t x => puncturedTensorAt A t x) := by
  let := tensor0SBundleTopology (I := I₄) (M := puncturedBlowdown) 2
  unfold tensor0SFamilyContinuousOnSet
  rw [continuous_iff_continuousAt]
  intro q₀
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨continuous_snd.continuousAt, ?_⟩
  change ContinuousAt (fun q : K × puncturedBlowdown =>
    ((trivializationAt (Tensor0SModel 2 ℝ (Euc 4)) (fun y => Tensor0SSpace 2 I₄ y) q₀.2)
      ⟨q.2, puncturedTensorAt A q.1 q.2⟩).2) q₀
  apply (uncurriedBilinearL.continuous.comp hc).continuousAt.congr_of_eventuallyEq
  filter_upwards with q
  rw [puncturedTensorAt_eq A (hs q.1 q.1.property)]
  exact bilinear_localCoords (A q.1) q₀.2 q.2

/-- Transport of joint tensor-bundle continuity into the actual round product. -/
theorem fromPuncturedTensor_continuous {K : Set ℝ} {A : ℝ → UTwo}
    (hA : tensor0SFamilyContinuousOnSet (I := I₄) 2 K (fun t x => A t x)) :
    tensor0SFamilyContinuousOnSet (I := (𝓡 3).prod 𝓘(ℝ)) 2 K
      (fun t x => fromPuncturedTensor (A t) x) := by
  have h := hA.pullback (fun t x => A t x) logPolarCylinderDiffeomorph
  have he (t : ℝ) (x : RoundLink × ℝ) : fromPuncturedTensor (A t) x =
      (A t (logPolarCylinderDiffeomorph x)).compContinuousLinearMap
        (fun _ : Fin 2 => mfderiv ((𝓡 3).prod 𝓘(ℝ)) I₄ logPolarCylinderDiffeomorph x) := by
    ext v
    exact pullbackTensor02FieldCross_apply
      logPolarCylinderDiffeomorph (A t) x v
  simpa only [he] using h

end BryantLaw
