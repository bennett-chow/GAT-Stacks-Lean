import Continuation.DiracAlongCurve.SpinorConnectionForm
import Smoothability.Topology.TangentSpinConnectionComplex

/-! # Complex and chiral compatibility along original spinor curves -/

noncomputable section
open Bundle Filter Set TauCeti TauCeti.Manifold
open scoped Manifold ContDiff Topology

namespace Smoothability.TangentSpinLift
open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ
local notation "E(" r ")" => Module.End.eigenspace (Matrix.toLin' chirality) r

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

private theorem spinor_map_along_of_coordinates
    (P : ∀ y, s.spinorCore.Fiber y → s.spinorCore.Fiber y) (L : S →L[ℝ] S)
    (hcoord : ∀ a y, y ∈ s.smoothFrameLiftCover.cover a → ∀ w : s.spinorCore.Fiber y,
      (s.spinorConnectionChart a).continuousLinearMapAt ℝ y (P y w) =
        L ((s.spinorConnectionChart a).continuousLinearMapAt ℝ y w))
    {γ : ℝ → M} {Z : ∀ t : ℝ, s.spinorCore.Fiber (γ t)} {J : Set ℝ} {t : ℝ}
    (hZ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
      (fun r => (⟨γ r, Z r⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) J t) :
    MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
      (fun r => (⟨γ r, P (γ r) (Z r)⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) J t := by
  let e := s.spinorConnectionChart (γ t)
  have ht := s.smoothFrameLiftCover.mem_cover (γ t)
  have h := (e.mdifferentiableWithinAt_totalSpace_iff I
    (fun r => (⟨γ r, Z r⟩ : Bundle.TotalSpace S s.spinorCore.Fiber))
    (e.mem_source.mpr ht)).mp hZ
  apply (e.mdifferentiableWithinAt_totalSpace_iff I
    (fun r => (⟨γ r, P (γ r) (Z r)⟩ : Bundle.TotalSpace S s.spinorCore.Fiber))
    (e.mem_source.mpr ht)).mpr
  refine ⟨h.1, ?_⟩
  have hL := L.hasMFDerivAt.mdifferentiableAt.comp_mdifferentiableWithinAt t h.2
  apply hL.congr_of_eventuallyEq
  · filter_upwards [h.1.continuousWithinAt.preimage_mem_nhdsWithin
      (e.open_baseSet.mem_nhds ht)] with r hr
    dsimp only [Function.comp_apply]
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hr,
      ← e.continuousLinearMapAt_apply_of_mem ℝ hr]
    exact hcoord (γ t) (γ r) hr (Z r)
  · dsimp only [Function.comp_apply]
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ ht,
      ← e.continuousLinearMapAt_apply_of_mem ℝ ht]
    exact hcoord (γ t) (γ t) ht (Z t)

private theorem spinConnection_along_commutes_of_coordinates
    (P : ∀ y, s.spinorCore.Fiber y → s.spinorCore.Fiber y) (L : S →L[ℝ] S)
    (hcoord : ∀ a y, y ∈ s.smoothFrameLiftCover.cover a → ∀ w : s.spinorCore.Fiber y,
      (s.spinorConnectionChart a).continuousLinearMapAt ℝ y (P y w) =
        L ((s.spinorConnectionChart a).continuousLinearMapAt ℝ y w))
    (hΓ : ∀ a y (hy : y ∈ s.smoothFrameLiftCover.cover a) (u : TangentSpace I y) (w : S),
      s.smoothFrameLiftCover.spinConnectionLocal a y hy u (L w) =
        L (s.smoothFrameLiftCover.spinConnectionLocal a y hy u w))
    {γ : ℝ → M} {Z : ∀ t : ℝ, s.spinorCore.Fiber (γ t)} {J : Set ℝ} {t : ℝ}
    (hZ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
      (fun r => (⟨γ r, Z r⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) J t) :
    s.spinConnection.derivAlongWithin γ (fun r => P (γ r) (Z r)) J t =
      P (γ t) (s.spinConnection.derivAlongWithin γ Z J t) := by
  let e := s.spinorConnectionChart (γ t)
  have ht := s.smoothFrameLiftCover.mem_cover (γ t)
  have h := (e.mdifferentiableWithinAt_totalSpace_iff I
    (fun r => (⟨γ r, Z r⟩ : Bundle.TotalSpace S s.spinorCore.Fiber))
    (e.mem_source.mpr ht)).mp hZ
  let q := fun r => e.continuousLinearMapAt ℝ (γ r) (Z r)
  let qP := fun r => e.continuousLinearMapAt ℝ (γ r) (P (γ r) (Z r))
  have hq : DifferentiableWithinAt ℝ q J t := by
    apply mdifferentiableWithinAt_iff_differentiableWithinAt.mp
    apply h.2.congr_of_eventuallyEq
    · filter_upwards [h.1.continuousWithinAt.preimage_mem_nhdsWithin
        (e.open_baseSet.mem_nhds ht)] with r hr
      exact e.continuousLinearMapAt_apply_of_mem ℝ hr (Z r)
    · exact e.continuousLinearMapAt_apply_of_mem ℝ ht (Z t)
  have heq : qP =ᶠ[𝓝[J] t] fun r => L (q r) := by
    filter_upwards [h.1.continuousWithinAt.preimage_mem_nhdsWithin
      (e.open_baseSet.mem_nhds ht)] with r hr
    exact hcoord (γ t) (γ r) hr (Z r)
  have hqt : qP t = L (q t) := hcoord (γ t) (γ t) ht (Z t)
  have hd : derivWithin qP J t = L (derivWithin q J t) := by
    rw [heq.derivWithin_eq hqt]
    by_cases hJ : UniqueDiffWithinAt ℝ J t
    · exact (L.hasFDerivAt.comp_hasDerivWithinAt t hq.hasDerivWithinAt).derivWithin hJ
    · rw [derivWithin_zero_of_not_uniqueDiffWithinAt hJ,
        derivWithin_zero_of_not_uniqueDiffWithinAt hJ, map_zero]
  have hR (w : S) : e.symmL ℝ (γ t) (L w) = P (γ t) (e.symmL ℝ (γ t) w) := by
    have h' := hcoord (γ t) (γ t) ht (e.symmL ℝ (γ t) w)
    rw [e.continuousLinearMapAt_symmL ht] at h'
    exact (congrArg (e.symmL ℝ (γ t)) h'.symm).trans
      (e.symmL_continuousLinearMapAt ht _)
  have hPZ := s.spinor_map_along_of_coordinates P L hcoord hZ
  rw [s.spinConnection.derivAlongWithin_eq e ht hPZ,
    s.spinConnection.derivAlongWithin_eq e ht hZ]
  change e.symmL ℝ (γ t) (derivWithin qP J t +
      s.spinConnection.connectionForm e (γ t)
        (mfderivWithin 𝓘(ℝ, ℝ) I γ J t ((NormedSpace.fromTangentSpace t).symm 1)) (qP t)) =
    P (γ t) (e.symmL ℝ (γ t) (derivWithin q J t +
      s.spinConnection.connectionForm e (γ t)
        (mfderivWithin 𝓘(ℝ, ℝ) I γ J t ((NormedSpace.fromTangentSpace t).symm 1)) (q t)))
  rw [s.spinConnection_connectionForm (γ t) (γ t) ht,
    s.spinConnection_connectionForm (γ t) (γ t) ht, hd, hqt, hΓ, ← map_add L, hR]

private local instance spinorComplexSMul (x : M) : ContinuousSMul ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℂ S)
private local instance spinorComplexVector :
    VectorBundle ℂ S s.spinorCore.Fiber := s.spinorSmoothAtlas_vectorBundle

private theorem spinorConnectionChart_complex_smul (a x : M)
    (hx : x ∈ s.smoothFrameLiftCover.cover a) (z : ℂ) (w : s.spinorCore.Fiber x) :
    (s.spinorConnectionChart a).continuousLinearMapAt ℝ x (z • w) =
      z • (s.spinorConnectionChart a).continuousLinearMapAt ℝ x w := by
  let e := s.spinorConnectionChart a
  have h (u : s.spinorCore.Fiber x) :
      e.continuousLinearMapAt ℝ x u = e.continuousLinearMapAt ℂ x u := by
    rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hx,
      Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℂ) e hx]
  exact (h (z • w)).trans (((e.continuousLinearMapAt ℂ x).map_smul z w).trans
    (congrArg (fun t : S => z • t) (h w).symm))

private theorem spinorConnectionChart_positiveProjection (a x : M)
    (hx : x ∈ s.smoothFrameLiftCover.cover a) (w : s.spinorCore.Fiber x) :
    (s.spinorConnectionChart a).continuousLinearMapAt ℝ x
        (s.chiralSpinorInclusion 1 (s.positiveSpinorProjection ⟨x, w⟩)).2 =
      (positiveChiralProjection ((s.spinorConnectionChart a).continuousLinearMapAt ℝ x w) : S) := by
  have h := congrArg Prod.snd (cechRepresentationTrivializationOfSection_map
    s.cover s.spinTransitions s.spinCocycle s.isCover spinLinearRepresentation
    spinLinearRepresentation (s.smoothFrameLiftCover.cover a)
    (s.smoothFrameLiftCover.localSection a) (s.smoothFrameLiftCover.localSection_proj a)
    (fun p => s.chiralSpinorInclusion 1 (s.positiveSpinorProjection p))
    (fun z => (positiveChiralProjection z : S))
    (fun z w =>
      (congrArg (s.chiralSpinorInclusion 1)
        (s.positiveSpinorProjection_evaluation (s.smoothFrameLiftCover.localSection a z) w)).trans
        (s.chiralSpinorInclusion_evaluation 1 (s.smoothFrameLiftCover.localSection a z)
          (positiveChiralProjection w)))
    (⟨x, w⟩ : s.spinorCore.TotalSpace) hx)
  change (s.spinorConnectionChart a).continuousLinearMapAt ℝ x
      (id (α := s.spinorCore.Fiber x)
        (s.chiralSpinorInclusion 1 (s.positiveSpinorProjection ⟨x, w⟩)).2) =
    (positiveChiralProjection ((s.spinorConnectionChart a).continuousLinearMapAt ℝ x w) : S)
  rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ)
    (s.spinorConnectionChart a) hx (id (α := s.spinorCore.Fiber x)
      (s.chiralSpinorInclusion 1 (s.positiveSpinorProjection ⟨x, w⟩)).2),
    Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ)
      (s.spinorConnectionChart a) hx w]
  exact h

private theorem spinorConnectionChart_negativeProjection (a x : M)
    (hx : x ∈ s.smoothFrameLiftCover.cover a) (w : s.spinorCore.Fiber x) :
    (s.spinorConnectionChart a).continuousLinearMapAt ℝ x
        (s.chiralSpinorInclusion (-1) (s.negativeSpinorProjection ⟨x, w⟩)).2 =
      (negativeChiralProjection ((s.spinorConnectionChart a).continuousLinearMapAt ℝ x w) : S) := by
  have h := congrArg Prod.snd (cechRepresentationTrivializationOfSection_map
    s.cover s.spinTransitions s.spinCocycle s.isCover spinLinearRepresentation
    spinLinearRepresentation (s.smoothFrameLiftCover.cover a)
    (s.smoothFrameLiftCover.localSection a) (s.smoothFrameLiftCover.localSection_proj a)
    (fun p => s.chiralSpinorInclusion (-1) (s.negativeSpinorProjection p))
    (fun z => (negativeChiralProjection z : S))
    (fun z w =>
      (congrArg (s.chiralSpinorInclusion (-1))
        (s.negativeSpinorProjection_evaluation (s.smoothFrameLiftCover.localSection a z) w)).trans
        (s.chiralSpinorInclusion_evaluation (-1) (s.smoothFrameLiftCover.localSection a z)
          (negativeChiralProjection w)))
    (⟨x, w⟩ : s.spinorCore.TotalSpace) hx)
  change (s.spinorConnectionChart a).continuousLinearMapAt ℝ x
      (id (α := s.spinorCore.Fiber x)
        (s.chiralSpinorInclusion (-1) (s.negativeSpinorProjection ⟨x, w⟩)).2) =
    (negativeChiralProjection ((s.spinorConnectionChart a).continuousLinearMapAt ℝ x w) : S)
  rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ)
    (s.spinorConnectionChart a) hx (id (α := s.spinorCore.Fiber x)
      (s.chiralSpinorInclusion (-1) (s.negativeSpinorProjection ⟨x, w⟩)).2),
    Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ)
      (s.spinorConnectionChart a) hx w]
  exact h


/-- Complex scalar multiplication preserves differentiability of arbitrary original
spinor fields along a curve, in the original total-space topology. -/
theorem mdifferentiableWithinAt_spinor_complex_smul_along (z : ℂ) {γ : ℝ → M}
    {Z : ∀ t : ℝ, s.spinorCore.Fiber (γ t)} {J : Set ℝ} {t : ℝ}
    (hZ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
      (fun r => (⟨γ r, Z r⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) J t) :
    MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
      (fun r => (⟨γ r, z • Z r⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) J t := by
  let L : S →L[ℝ] S := (z • ContinuousLinearMap.id ℂ S).restrictScalars ℝ
  exact s.spinor_map_along_of_coordinates (fun _ w => z • w) L
    (fun a y hy w => s.spinorConnectionChart_complex_smul a y hy z w) hZ

/-- Constant complex scalars commute with the original covariant derivative along
curves. Both the base-time derivative and the base tangent variable remain real. -/
theorem spinConnection_derivAlongWithin_complex_smul (z : ℂ) {γ : ℝ → M}
    {Z : ∀ t : ℝ, s.spinorCore.Fiber (γ t)} {J : Set ℝ} {t : ℝ}
    (hZ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
      (fun r => (⟨γ r, Z r⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) J t) :
    s.spinConnection.derivAlongWithin γ (fun r => z • Z r) J t =
      z • s.spinConnection.derivAlongWithin γ Z J t := by
  let L : S →L[ℝ] S := (z • ContinuousLinearMap.id ℂ S).restrictScalars ℝ
  apply s.spinConnection_along_commutes_of_coordinates (fun _ w => z • w) L
    (fun a y hy w => s.spinorConnectionChart_complex_smul a y hy z w) _ hZ
  intro a y hy u w
  exact map_smul (s.smoothFrameLiftCover.spinConnectionLocal a y hy u) z w

/-- The actual positive chiral projection followed by its actual inclusion commutes
with differentiation of arbitrary original fields along curves. -/
theorem spinConnection_derivAlongWithin_positiveProjection {γ : ℝ → M}
    {Z : ∀ t : ℝ, s.spinorCore.Fiber (γ t)} {J : Set ℝ} {t : ℝ}
    (hZ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
      (fun r => (⟨γ r, Z r⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) J t) :
    s.spinConnection.derivAlongWithin γ (fun r =>
        (s.chiralSpinorInclusion 1 (s.positiveSpinorProjection ⟨γ r, Z r⟩)).2) J t =
      (s.chiralSpinorInclusion 1
        (s.positiveSpinorProjection ⟨γ t, s.spinConnection.derivAlongWithin γ Z J t⟩)).2 := by
  let P : ∀ y, s.spinorCore.Fiber y → s.spinorCore.Fiber y := fun y w =>
    (s.chiralSpinorInclusion 1 (s.positiveSpinorProjection ⟨y, w⟩)).2
  let L : S →L[ℝ] S :=
    (((E(1)).subtypeL).comp positiveChiralProjection.toContinuousLinearMap).restrictScalars ℝ
  apply s.spinConnection_along_commutes_of_coordinates P L
    (fun a y hy w => s.spinorConnectionChart_positiveProjection a y hy w) _ hZ
  intro a y hy u w
  exact spinLinearRepresentationDifferential_positiveChiralProjection _ w

/-- The actual negative chiral projection and inclusion obey the same along-curve
commutation law, for the same original connection and time domain. -/
theorem spinConnection_derivAlongWithin_negativeProjection {γ : ℝ → M}
    {Z : ∀ t : ℝ, s.spinorCore.Fiber (γ t)} {J : Set ℝ} {t : ℝ}
    (hZ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
      (fun r => (⟨γ r, Z r⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) J t) :
    s.spinConnection.derivAlongWithin γ (fun r =>
        (s.chiralSpinorInclusion (-1) (s.negativeSpinorProjection ⟨γ r, Z r⟩)).2) J t =
      (s.chiralSpinorInclusion (-1)
        (s.negativeSpinorProjection ⟨γ t, s.spinConnection.derivAlongWithin γ Z J t⟩)).2 := by
  let P : ∀ y, s.spinorCore.Fiber y → s.spinorCore.Fiber y := fun y w =>
    (s.chiralSpinorInclusion (-1) (s.negativeSpinorProjection ⟨y, w⟩)).2
  let L : S →L[ℝ] S :=
    (((E(-1)).subtypeL).comp negativeChiralProjection.toContinuousLinearMap).restrictScalars ℝ
  apply s.spinConnection_along_commutes_of_coordinates P L
    (fun a y hy w => s.spinorConnectionChart_negativeProjection a y hy w) _ hZ
  intro a y hy u w
  exact spinLinearRepresentationDifferential_negativeChiralProjection _ w

end Smoothability.TangentSpinLift
