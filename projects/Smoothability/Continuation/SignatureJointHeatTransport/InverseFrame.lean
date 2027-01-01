import Continuation.SpinCCompatibility.Donor.PointwiseSmoothness
import TauCeti.Geometry.Manifold.VectorBundle.Hom

/-! Smooth inverse coordinates from smooth frame action in the actual bundle. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace 𝕜 EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners 𝕜 EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ q, NormedAddCommGroup (V q)] [∀ q, NormedSpace 𝕜 (V q)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]

private theorem frame_hom_smooth {b : P → M} {A : ∀ p, F →L[𝕜] V (b p)}
    {D : Set P} {n : ℕ∞ω}
    (h : ∀ a : F, ContMDiffOn IP (I.prod 𝓘(𝕜, F)) n
      (fun p => (⟨b p, A p a⟩ : TotalSpace F V)) D) :
    ContMDiffOn IP (I.prod 𝓘(𝕜, F →L[𝕜] F)) n
      (fun p => (⟨b p, A p⟩ : TotalSpace (F →L[𝕜] F) (fun q => F →L[𝕜] V q))) D := by
  intro p hp
  rw [contMDiffWithinAt_hom_bundle]
  refine ⟨(contMDiffWithinAt_totalSpace.mp (h 0 p hp)).1, ?_⟩
  apply contMDiffWithinAt_clm_of_pointwise
  intro a
  have ha := (contMDiffWithinAt_totalSpace.mp (h a p hp)).2
  have hb := (contMDiffWithinAt_totalSpace.mp (h 0 p hp)).1.continuousWithinAt
  let e := trivializationAt F V (b p)
  have hep : b p ∈ e.baseSet := mem_baseSet_trivializationAt F V (b p)
  have heq (q : P) (hq : b q ∈ e.baseSet) :
      ContinuousLinearMap.inCoordinates F (Trivial M F) F V
        (b p) (b q) (b p) (b q) (A q) a =
          (e (⟨b q, A q a⟩ : TotalSpace F V)).2 := by
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
      Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.symmL_trivialization,
      ContinuousLinearMap.id_apply]
    exact e.continuousLinearMapAt_apply_of_mem 𝕜 hq _
  apply ha.congr_of_eventuallyEq _ (heq p hep)
  filter_upwards [hb (e.open_baseSet.mem_nhds hep)] with q hq
  exact heq q hq

/-- Smooth action on each model vector makes inverse-frame coordinates of every smooth
section smooth. This uses the actual bundle topology and actual continuous linear inverses. -/
theorem ContMDiffOn.equiv_bundle_symm_apply_of_pointwise
    {b : P → M} {T : ∀ p, F ≃L[𝕜] V (b p)} {σ : ∀ p, V (b p)}
    {D : Set P} {n : ℕ∞ω}
    (hσ : ContMDiffOn IP (I.prod 𝓘(𝕜, F)) n
      (fun p => (⟨b p, σ p⟩ : TotalSpace F V)) D)
    (hT : ∀ a : F, ContMDiffOn IP (I.prod 𝓘(𝕜, F)) n
      (fun p => (⟨b p, T p a⟩ : TotalSpace F V)) D) :
    ContMDiffOn IP 𝓘(𝕜, F) n (fun p => (T p).symm (σ p)) D := by
  let : CompleteSpace F := FiniteDimensional.complete 𝕜 F
  have hTs := frame_hom_smooth (A := fun p => (T p).toContinuousLinearMap) hT
  have hTi : ContMDiffOn IP (I.prod 𝓘(𝕜, F →L[𝕜] F)) n
      (fun p => (⟨b p, (T p).symm.toContinuousLinearMap⟩ :
        TotalSpace (F →L[𝕜] F) (fun q => V q →L[𝕜] F))) D := by
    simpa only [ContinuousLinearMap.inverse_equiv] using
      ContMDiffOn.clm_bundle_inverse (F₁ := F) (F₂ := F)
        (E₁ := Trivial M F) (E₂ := V) hTs
        (fun _ _ => ContinuousLinearMap.isInvertible_equiv)
  have h := hTi.clm_bundle_apply (F₂ := F) (E₂ := Trivial M F) hσ
  intro p hp
  simpa using (contMDiffWithinAt_totalSpace.mp (h p hp)).2
