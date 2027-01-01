import Continuation.DiracAlongCurve.SpinorConnectionForm
import Mathlib.Analysis.Calculus.MeanValue

/-! # Hermitian conservation along original spinor curves

The original fiber form obeys the product rule for arbitrary differentiable fields along
a curve. No ambient extension of these fields or replacement inner-product norm is used.
-/

noncomputable section
open Bundle Filter Set TauCeti TauCeti.Manifold
open scoped Manifold ContDiff Topology

namespace Smoothability.TangentSpinLift
open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ

private def spinorPairingRealBilinear : S →L[ℝ] S →L[ℝ] ℂ :=
  ∑ i : Fin 4, (ContinuousLinearMap.mul ℝ ℂ).bilinearComp
    (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.proj i : S →L[ℝ] ℂ))
    (ContinuousLinearMap.proj i : S →L[ℝ] ℂ)

private theorem spinorPairingRealBilinear_apply (v w : S) :
    spinorPairingRealBilinear v w = spinorHermitian v w := by
  simp [spinorPairingRealBilinear, spinorHermitian_apply]

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

private local instance spinorAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
private local instance spinorRealSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
private local instance spinorBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
private local instance spinorRealVector :
    VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
private local instance spinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
private local instance spinorChartMem (a :
    M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance

private theorem pairing_coord (a x : M) (hx : x ∈ s.smoothFrameLiftCover.cover a)
    (v w : s.spinorCore.Fiber x) :
    spinorHermitian ((s.spinorConnectionChart a).continuousLinearMapAt ℝ x v)
      ((s.spinorConnectionChart a).continuousLinearMapAt ℝ x w) =
      s.spinorHermitianFiber x v w := by
  rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hx,
    Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hx]
  exact s.spinorHermitianFiber_connectionChart a x hx v w

private theorem differentiableWithinAt_spinor_coord (a : M) {γ : ℝ → M}
    {Z : ∀ t : ℝ, s.spinorCore.Fiber (γ t)} {J : Set ℝ} {t : ℝ}
    (ht : γ t ∈ s.smoothFrameLiftCover.cover a)
    (hZ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
      (fun r => (⟨γ r, Z r⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) J t) :
    DifferentiableWithinAt ℝ (fun r =>
      (s.spinorConnectionChart a).continuousLinearMapAt ℝ (γ r) (Z r)) J t := by
  let e := s.spinorConnectionChart a
  have h := (e.mdifferentiableWithinAt_totalSpace_iff I
    (fun r => (⟨γ r, Z r⟩ : Bundle.TotalSpace S s.spinorCore.Fiber))
    (e.mem_source.mpr ht)).mp hZ
  apply mdifferentiableWithinAt_iff_differentiableWithinAt.mp
  apply h.2.congr_of_eventuallyEq
  · filter_upwards [h.1.continuousWithinAt.preimage_mem_nhdsWithin
      (e.open_baseSet.mem_nhds ht)] with r hr
    exact e.continuousLinearMapAt_apply_of_mem ℝ hr (Z r)
  · exact e.continuousLinearMapAt_apply_of_mem ℝ ht (Z t)

/-- The original Hermitian form has the covariant product derivative for arbitrary
fields along a curve, including one-sided time domains. -/
theorem hasDerivWithinAt_spinorHermitianFiber_along {γ : ℝ → M}
    {Z W : ∀ t : ℝ, s.spinorCore.Fiber (γ t)} {J : Set ℝ} {t : ℝ}
    (hZ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
      (fun r => (⟨γ r, Z r⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) J t)
    (hW : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
      (fun r => (⟨γ r, W r⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) J t) :
    HasDerivWithinAt (fun r => s.spinorHermitianFiber (γ r) (Z r) (W r))
      (s.spinorHermitianFiber (γ t) (s.spinConnection.derivAlongWithin γ Z J t) (W t) +
        s.spinorHermitianFiber (γ t) (Z t) (s.spinConnection.derivAlongWithin γ W J t))
      J t := by
  let a := γ t
  let e := s.spinorConnectionChart a
  have ht := s.smoothFrameLiftCover.mem_cover a
  let z := fun r => e.continuousLinearMapAt ℝ (γ r) (Z r)
  let w := fun r => e.continuousLinearMapAt ℝ (γ r) (W r)
  have hz := s.differentiableWithinAt_spinor_coord a ht hZ
  have hw := s.differentiableWithinAt_spinor_coord a ht hW
  have hγ := ((e.mdifferentiableWithinAt_totalSpace_iff I
    (fun r => (⟨γ r, Z r⟩ : Bundle.TotalSpace S s.spinorCore.Fiber))
    (e.mem_source.mpr ht)).mp hZ).1
  have heq : (fun r => s.spinorHermitianFiber (γ r) (Z r) (W r)) =ᶠ[𝓝[J] t]
      (fun r => spinorHermitian (z r) (w r)) := by
    filter_upwards [hγ.continuousWithinAt.preimage_mem_nhdsWithin
      (e.open_baseSet.mem_nhds ht)] with r hr
    exact (s.pairing_coord a (γ r) hr (Z r) (W r)).symm
  have hd : HasDerivWithinAt (fun r => spinorHermitian (z r) (w r))
      (spinorHermitian (derivWithin z J t) (w t) +
        spinorHermitian (z t) (derivWithin w J t)) J t := by
    simpa only [spinorPairingRealBilinear_apply, add_comm] using
      spinorPairingRealBilinear.hasDerivWithinAt_of_bilinear
        hz.hasDerivWithinAt hw.hasDerivWithinAt
  have hz' := s.spinConnection_derivAlongWithin_coord a ht hZ
  have hw' := s.spinConnection_derivAlongWithin_coord a ht hW
  let X := mfderivWithin 𝓘(ℝ, ℝ) I γ J t ((NormedSpace.fromTangentSpace t).symm 1)
  let Γ := s.smoothFrameLiftCover.spinConnectionLocal a (γ t) ht X
  have hΓ := s.smoothFrameLiftCover.spinConnectionLocal_hermitian
    a (γ t) ht X (z t) (w t)
  have hvalue :
      s.spinorHermitianFiber (γ t) (s.spinConnection.derivAlongWithin γ Z J t) (W t) +
        s.spinorHermitianFiber (γ t) (Z t) (s.spinConnection.derivAlongWithin γ W J t) =
      spinorHermitian (derivWithin z J t) (w t) +
        spinorHermitian (z t) (derivWithin w J t) := by
    rw [← s.pairing_coord a (γ t) ht, ← s.pairing_coord a (γ t) ht, hz', hw']
    change spinorHermitian (derivWithin z J t + Γ (z t)) (w t) +
      spinorHermitian (z t) (derivWithin w J t + Γ (w t)) = _
    rw [spinorHermitian.map_add, LinearMap.add_apply, (spinorHermitian (z t)).map_add]
    change spinorHermitian (Γ (z t)) (w t) + spinorHermitian (z t) (Γ (w t)) = 0 at hΓ
    linear_combination hΓ
  rw [hvalue]
  exact hd.congr_of_eventuallyEq heq (s.pairing_coord a (γ t) ht (Z t) (W t)).symm

/-- The chosen within derivative also obeys the product rule on arbitrary time sets;
non-unique derivative domains use the original totalized zero derivatives. -/
theorem derivWithin_spinorHermitianFiber_along {γ : ℝ → M}
    {Z W : ∀ t : ℝ, s.spinorCore.Fiber (γ t)} {J : Set ℝ} {t : ℝ}
    (hZ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
      (fun r => (⟨γ r, Z r⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) J t)
    (hW : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
      (fun r => (⟨γ r, W r⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) J t) :
    derivWithin (fun r => s.spinorHermitianFiber (γ r) (Z r) (W r)) J t =
      s.spinorHermitianFiber (γ t) (s.spinConnection.derivAlongWithin γ Z J t) (W t) +
        s.spinorHermitianFiber (γ t) (Z t) (s.spinConnection.derivAlongWithin γ W J t) := by
  by_cases hJ : UniqueDiffWithinAt ℝ J t
  · exact (s.hasDerivWithinAt_spinorHermitianFiber_along hZ hW).derivWithin hJ
  · rw [derivWithin_zero_of_not_uniqueDiffWithinAt hJ,
      s.spinConnection.derivAlongWithin_eq_zero_of_not_uniqueDiffWithinAt γ Z hJ,
      s.spinConnection.derivAlongWithin_eq_zero_of_not_uniqueDiffWithinAt γ W hJ]
    simp only [map_zero, LinearMap.zero_apply, add_zero]

/-- Two parallel original spinor fields preserve their original Hermitian pairing on
any convex time domain. This includes closed and singleton intervals. -/
theorem spinorHermitianFiber_eq_of_parallel {γ : ℝ → M}
    {Z W : ∀ t : ℝ, s.spinorCore.Fiber (γ t)} {J : Set ℝ}
    (hJ : Convex ℝ J)
    (hZ : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
      (fun r => (⟨γ r, Z r⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) J)
    (hW : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
      (fun r => (⟨γ r, W r⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) J)
    (hZp : ∀ t ∈ J, s.spinConnection.derivAlongWithin γ Z J t = 0)
    (hWp : ∀ t ∈ J, s.spinConnection.derivAlongWithin γ W J t = 0)
    {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) :
    s.spinorHermitianFiber (γ a) (Z a) (W a) =
      s.spinorHermitianFiber (γ b) (Z b) (W b) := by
  apply hJ.is_const_of_fderivWithin_eq_zero
    (fun t ht => (s.hasDerivWithinAt_spinorHermitianFiber_along
      (hZ t ht) (hW t ht)).differentiableWithinAt) _ ha hb
  intro t ht
  rw [← toSpanSingleton_derivWithin,
    s.derivWithin_spinorHermitianFiber_along (hZ t ht) (hW t ht), hZp t ht, hWp t ht]
  simp only [map_zero, LinearMap.zero_apply, add_zero, ContinuousLinearMap.toSpanSingleton_zero]

end Smoothability.TangentSpinLift
