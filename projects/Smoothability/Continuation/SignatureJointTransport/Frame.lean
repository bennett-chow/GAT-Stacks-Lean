import Continuation.DiracCurvatureSmooth.BundleComposition
import TauCeti.Geometry.Manifold.VectorBundle.Hom

/-! Smooth frames obtained from a genuine bundle chart and invertible coordinate operators. -/
noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace Bundle.Trivialization
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {n : WithTop ℕ∞} [ContMDiffVectorBundle n F V I]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace 𝕜 EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners 𝕜 EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]

/-- Invertible coordinate operators in a genuine smooth bundle chart define a smooth frame
and a smooth inverse frame over an arbitrary parameter manifold. The frame is tied to the
supplied chart and operators on the stated domain; no regularity of their totalized extension
outside that domain is asserted. -/
theorem exists_contMDiffOn_linearFrame
    (f : Trivialization F (π F V)) [MemTrivializationAtlas f]
    {b : P → M} {D : Set P} (hb : ContMDiffOn IP I n b D) (he : MapsTo b D f.baseSet)
    {A : P → F →L[𝕜] F} (hA : ContMDiffOn IP 𝓘(𝕜, F →L[𝕜] F) n A D)
    (hinv : ∀ p ∈ D, (A p).IsInvertible) :
    ∃ T : ∀ p, F ≃L[𝕜] V (b p),
      (∀ p ∈ D, ∀ a, T p a = f.symmL 𝕜 (b p) (A p a)) ∧
      ContMDiffOn IP (I.prod 𝓘(𝕜, F →L[𝕜] F)) n
        (fun p => (⟨b p, (T p).toContinuousLinearMap⟩ :
          TotalSpace (F →L[𝕜] F) (fun x => F →L[𝕜] V x))) D ∧
      ContMDiffOn IP (I.prod 𝓘(𝕜, F →L[𝕜] F)) n
        (fun p => (⟨b p, (T p).symm.toContinuousLinearMap⟩ :
          TotalSpace (F →L[𝕜] F) (fun x => V x →L[𝕜] F))) D := by
  classical
  let T : ∀ p, F ≃L[𝕜] V (b p) := fun p =>
    if hp : p ∈ D then
      (hinv p hp).choose.trans (f.continuousLinearEquivAt 𝕜 (b p) (he hp)).symm
    else (VectorBundle.continuousLinearEquivAt 𝕜 F V (b p)).symm
  have hT (p : P) (hp : p ∈ D) (a : F) :
      T p a = f.symmL 𝕜 (b p) (A p a) := by
    dsimp only [T]
    rw [dite_eq_left hp, ContinuousLinearEquiv.trans_apply,
      Trivialization.symm_continuousLinearEquivAt_eq]
    change f.symmL 𝕜 (b p) (((hinv p hp).choose : F →L[𝕜] F) a) = _
    rw [(hinv p hp).choose_spec]
  have hAb : ContMDiffOn IP (I.prod 𝓘(𝕜, F →L[𝕜] F)) n
      (fun p => (⟨b p, A p⟩ : TotalSpace (F →L[𝕜] F)
        (fun x : M => Trivial M F x →L[𝕜] Trivial M F x))) D := by
    intro p hp
    apply (contMDiffWithinAt_hom_bundle _).mpr
    refine ⟨hb p hp, ?_⟩
    simpa only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
      Trivial.continuousLinearMapAt_trivialization, Trivial.symmL_trivialization,
      ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id] using hA p hp
  have hC := ContMDiffOn.clm_bundle_comp
    (F₁ := F) (F₂ := F) (F₃ := F)
    (V₁ := Trivial M F) (V₂ := Trivial M F) (V₃ := V)
    (f.contMDiffOn_symmL.comp hb he) hAb
  have hTs : ContMDiffOn IP (I.prod 𝓘(𝕜, F →L[𝕜] F)) n
      (fun p => (⟨b p, (T p).toContinuousLinearMap⟩ :
        TotalSpace (F →L[𝕜] F) (fun x => F →L[𝕜] V x))) D := by
    apply hC.congr
    intro p hp
    congr 1
    ext a
    exact hT p hp a
  refine ⟨T, hT, hTs, ?_⟩
  simpa only [ContinuousLinearMap.inverse_equiv] using
    ContMDiffOn.clm_bundle_inverse (F₁ := F) (F₂ := F)
      (E₁ := Trivial M F) (E₂ := V) hTs
      (fun _ _ => ContinuousLinearMap.isInvertible_equiv)

end Bundle.Trivialization
