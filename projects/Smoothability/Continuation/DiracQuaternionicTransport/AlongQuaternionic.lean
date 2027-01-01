import Continuation.DiracQuaternionicTransport.ChartQuaternionic

/-! Parallel quaternionic symmetry along arbitrary original spinor curves. -/

noncomputable section
open Bundle Filter Set TauCeti TauCeti.Manifold
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

private local instance (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
private local instance (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
private local instance : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
private local instance : VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
private local instance : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
private local instance (a : M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance

/-- The original smooth quaternionic symmetry preserves differentiability of
arbitrary original spinor fields along curves on their actual time domain. -/
theorem mdifferentiableWithinAt_spinor_quaternionic_along {γ : ℝ → M}
    {Z : ∀ t : ℝ, s.spinorCore.Fiber (γ t)} {J : Set ℝ} {t : ℝ}
    (hZ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
      (fun r => (⟨γ r, Z r⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) J t) :
    MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
      (fun r => (⟨γ r, s.spinorQuaternionicFiber (γ r) (Z r)⟩ :
        Bundle.TotalSpace S s.spinorCore.Fiber)) J t :=
  (s.contMDiff_spinorQuaternionic.mdifferentiableAt (by simp)).comp_mdifferentiableWithinAt
    t hZ

/-- Quaternionic symmetry commutes with the original covariant derivative along
any differentiable curve field, including closed-interval endpoints. -/
theorem spinConnection_derivAlongWithin_quaternionic {γ : ℝ → M}
    {Z : ∀ t : ℝ, s.spinorCore.Fiber (γ t)} {J : Set ℝ} {t : ℝ}
    (hZ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
      (fun r => (⟨γ r, Z r⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) J t) :
    s.spinConnection.derivAlongWithin γ (fun r => s.spinorQuaternionicFiber (γ r) (Z r))
        J t = s.spinorQuaternionicFiber (γ t)
          (s.spinConnection.derivAlongWithin γ Z J t) := by
  let e := s.spinorConnectionChart (γ t)
  let L := quaternionicRealContinuousLinearMap
  have ht := s.smoothFrameLiftCover.mem_cover (γ t)
  have h := (e.mdifferentiableWithinAt_totalSpace_iff I
    (fun r => (⟨γ r, Z r⟩ : Bundle.TotalSpace S s.spinorCore.Fiber))
    (e.mem_source.mpr ht)).mp hZ
  let q := fun r => e.continuousLinearMapAt ℝ (γ r) (Z r)
  let qJ := fun r => e.continuousLinearMapAt ℝ (γ r)
    (s.spinorQuaternionicFiber (γ r) (Z r))
  have hq : DifferentiableWithinAt ℝ q J t := by
    apply mdifferentiableWithinAt_iff_differentiableWithinAt.mp
    apply h.2.congr_of_eventuallyEq
    · filter_upwards [h.1.continuousWithinAt.preimage_mem_nhdsWithin
        (e.open_baseSet.mem_nhds ht)] with r hr
      exact e.continuousLinearMapAt_apply_of_mem ℝ hr (Z r)
    · exact e.continuousLinearMapAt_apply_of_mem ℝ ht (Z t)
  have heq : qJ =ᶠ[𝓝[J] t] fun r => L (q r) := by
    filter_upwards [h.1.continuousWithinAt.preimage_mem_nhdsWithin
      (e.open_baseSet.mem_nhds ht)] with r hr
    exact s.spinorConnectionChart_quaternionic (γ t) (γ r) hr (Z r)
  have hqt : qJ t = L (q t) := s.spinorConnectionChart_quaternionic (γ t) (γ t) ht (Z t)
  have hd : derivWithin qJ J t = L (derivWithin q J t) := by
    rw [heq.derivWithin_eq hqt]
    by_cases hJ : UniqueDiffWithinAt ℝ J t
    · exact (L.hasFDerivAt.comp_hasDerivWithinAt t hq.hasDerivWithinAt).derivWithin hJ
    · rw [derivWithin_zero_of_not_uniqueDiffWithinAt hJ,
        derivWithin_zero_of_not_uniqueDiffWithinAt hJ, map_zero]
  have hJZ := s.mdifferentiableWithinAt_spinor_quaternionic_along hZ
  rw [s.spinConnection.derivAlongWithin_eq e ht hJZ,
    s.spinConnection.derivAlongWithin_eq e ht hZ]
  change e.symmL ℝ (γ t) (derivWithin qJ J t +
      s.spinConnection.connectionForm e (γ t)
        (mfderivWithin 𝓘(ℝ, ℝ) I γ J t ((NormedSpace.fromTangentSpace t).symm 1)) (qJ t)) =
    s.spinorQuaternionicFiber (γ t) (e.symmL ℝ (γ t) (derivWithin q J t +
      s.spinConnection.connectionForm e (γ t)
        (mfderivWithin 𝓘(ℝ, ℝ) I γ J t ((NormedSpace.fromTangentSpace t).symm 1)) (q t)))
  have hΓ (v : S) : s.spinConnection.connectionForm e (γ t)
      (mfderivWithin 𝓘(ℝ, ℝ) I γ J t ((NormedSpace.fromTangentSpace t).symm 1)) (L v) =
        L (s.spinConnection.connectionForm e (γ t)
          (mfderivWithin 𝓘(ℝ, ℝ) I γ J t ((NormedSpace.fromTangentSpace t).symm 1)) v) :=
    s.spinConnection_connectionForm_quaternionic (γ t) (γ t) ht _ v
  rw [hd, hqt, hΓ, ← map_add L]
  exact s.spinorConnectionChart_symm_quaternionic (γ t) (γ t) ht _

end Smoothability.TangentSpinLift
