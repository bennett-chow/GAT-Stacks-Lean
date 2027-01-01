import Continuation.SignatureCoefficientAgreement.Coordinates
import Continuation.SpinCCompatibility.Donor.PointwiseSmoothness
import TauCeti.Geometry.Manifold.VectorBundle.Hom

/-! Coefficient regularity from smooth action of actual invertible frames. -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Connection MeasureTheory
open scoped Manifold ContDiff Topology
section Pointwise
variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ q, NormedAddCommGroup (V q)] [∀ q, NormedSpace ℝ (V q)]
  [FiberBundle F V] [VectorBundle ℝ F V]

private theorem frame_hom_smooth {b : P → M} {A : ∀ p, F →L[ℝ] V (b p)}
    {D : Set P} {n : ℕ∞ω}
    (h : ∀ a : F, ContMDiffOn IP (I.prod 𝓘(ℝ, F)) n
      (fun p => (⟨b p, A p a⟩ : TotalSpace F V)) D) :
    ContMDiffOn IP (I.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun p => (⟨b p, A p⟩ : TotalSpace (F →L[ℝ] F) (fun q => F →L[ℝ] V q))) D := by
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
    exact e.continuousLinearMapAt_apply_of_mem ℝ hq _
  apply ha.congr_of_eventuallyEq _ (heq p hep)
  filter_upwards [hb (e.open_baseSet.mem_nhds hep)] with q hq
  exact heq q hq

end Pointwise

namespace DifferentialGeometry.Analysis.HeatEquation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

variable [T2Space M]
  [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [IP.Boundaryless]
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x
private local instance : IsManifold IP 1 P := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)

/-- Smooth action on every fixed model vector suffices for joint regularity of the entire
supplied coefficient recursion. Both hom-bundle directions, including the inverse frame,
are derived from the actual continuous linear equivalences. -/
theorem contMDiffOn_bundleHeatCoefficientInCoordinates_partial_of_apply
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    {K : ∀ q, V q →L[ℝ] V q}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun q => (⟨q, K q⟩ : TotalSpace (F →L[ℝ] F) (fun q => V q →L[ℝ] V q))))
    {Φ : P → E → M} {Ψ : P → M → E} {J : P → E → ℝ}
    {T : P → ∀ q, F ≃L[ℝ] V q} {a : P → F}
    {S : Set P} {U : Set E} {D : Set (P × M)}
    (hS : IsOpen S) (hU : IsOpen U) (hstar : StarConvex ℝ 0 U) (hD : IsOpen D)
    (hΦ : ContMDiffOn (IP.prod 𝓘(ℝ, E)) I ∞ (Function.uncurry Φ) (S ×ˢ U))
    (hΨ : ContMDiffOn (IP.prod I) 𝓘(ℝ, E) ∞ (Function.uncurry Ψ) D)
    (hJ : ContMDiffOn (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry J) (S ×ˢ U))
    (hJpos : ∀ z ∈ S ×ˢ U, 0 < J z.1 z.2)
    (hΦD : MapsTo (fun z : P × E => (z.1, Φ z.1 z.2)) (S ×ˢ U) D)
    (hΨU : MapsTo (fun z : P × M => (z.1, Ψ z.1 z.2)) D (S ×ˢ U))
    (hT : ∀ v : F, ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun z => (⟨z.2, T z.1 z.2 v⟩ : TotalSpace F V)) D)
    (ha : ContMDiffOn IP 𝓘(ℝ, F) ∞ a S) (k : ℕ) :
    ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun z => (⟨z.2, bundleHeatCoefficientInCoordinates g cov K
        (Φ z.1) (Ψ z.1) (J z.1) (T z.1) (a z.1) k z.2⟩ : TotalSpace F V)) D := by
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hTs := frame_hom_smooth (b := fun z : P × M => z.2)
    (A := fun z => (T z.1 z.2).toContinuousLinearMap) hT
  have hTi : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun z => (⟨z.2, (T z.1 z.2).symm.toContinuousLinearMap⟩ :
        TotalSpace (F →L[ℝ] F) (fun q => V q →L[ℝ] F))) D := by
    simpa only [ContinuousLinearMap.inverse_equiv] using
      ContMDiffOn.clm_bundle_inverse (F₁ := F) (F₂ := F)
        (E₁ := Trivial M F) (E₂ := V) hTs
        (fun _ _ => ContinuousLinearMap.isInvertible_equiv)
  exact contMDiffOn_bundleHeatCoefficientInCoordinates_partial g cov hcov hK
    hS hU hstar hD hΦ hΨ hJ hJpos hΦD hΨU hTs hTi ha k

/-- The same actual frame action gives smoothness jointly in all parameters, the arbitrary
initial model vector and the endpoint, on one fixed coefficient domain at every finite order. -/
theorem contMDiffOn_bundleHeatCoefficientInCoordinates_joint_of_apply
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    {K : ∀ q, V q →L[ℝ] V q}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun q => (⟨q, K q⟩ : TotalSpace (F →L[ℝ] F) (fun q => V q →L[ℝ] V q))))
    {Φ : P → E → M} {Ψ : P → M → E} {J : P → E → ℝ}
    {T : P → ∀ q, F ≃L[ℝ] V q}
    {S : Set P} {U : Set E} {D : Set (P × M)}
    (hS : IsOpen S) (hU : IsOpen U) (hstar : StarConvex ℝ 0 U) (hD : IsOpen D)
    (hΦ : ContMDiffOn (IP.prod 𝓘(ℝ, E)) I ∞ (Function.uncurry Φ) (S ×ˢ U))
    (hΨ : ContMDiffOn (IP.prod I) 𝓘(ℝ, E) ∞ (Function.uncurry Ψ) D)
    (hJ : ContMDiffOn (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry J) (S ×ˢ U))
    (hJpos : ∀ z ∈ S ×ˢ U, 0 < J z.1 z.2)
    (hΦD : MapsTo (fun z : P × E => (z.1, Φ z.1 z.2)) (S ×ˢ U) D)
    (hΨU : MapsTo (fun z : P × M => (z.1, Ψ z.1 z.2)) D (S ×ˢ U))
    (hT : ∀ v : F, ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun z => (⟨z.2, T z.1 z.2 v⟩ : TotalSpace F V)) D)
    (k : ℕ) :
    ContMDiffOn ((IP.prod 𝓘(ℝ, F)).prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun z : (P × F) × M => (⟨z.2, bundleHeatCoefficientInCoordinates g cov K
        (Φ z.1.1) (Ψ z.1.1) (J z.1.1) (T z.1.1) z.1.2 k z.2⟩ : TotalSpace F V))
      {z | (z.1.1, z.2) ∈ D} := by
  let S' := S ×ˢ (univ : Set F)
  let D' : Set ((P × F) × M) := {z | (z.1.1, z.2) ∈ D}
  have hD' : IsOpen D' := hD.preimage
    ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hπE : ContMDiff ((IP.prod 𝓘(ℝ, F)).prod 𝓘(ℝ, E)) (IP.prod 𝓘(ℝ, E)) ∞
      (fun z : (P × F) × E => (z.1.1, z.2)) :=
    (contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd
  have hπM : ContMDiff ((IP.prod 𝓘(ℝ, F)).prod I) (IP.prod I) ∞
      (fun z : (P × F) × M => (z.1.1, z.2)) :=
    (contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd
  exact contMDiffOn_bundleHeatCoefficientInCoordinates_partial_of_apply
    (P := P × F) (IP := IP.prod 𝓘(ℝ, F))
    g cov hcov hK (Φ := fun z : P × F => Φ z.1) (Ψ := fun z : P × F => Ψ z.1)
    (J := fun z : P × F => J z.1) (T := fun z : P × F => T z.1)
    (a := fun z : P × F => z.2) (S := S') (U := U) (D := D')
    (hS.prod isOpen_univ) hU hstar hD'
    (hΦ.comp hπE.contMDiffOn (fun z hz => ⟨hz.1.1, hz.2⟩))
    (hΨ.comp hπM.contMDiffOn (fun _ hz => hz))
    (hJ.comp hπE.contMDiffOn (fun z hz => ⟨hz.1.1, hz.2⟩))
    (fun z hz => hJpos (z.1.1, z.2) ⟨hz.1.1, hz.2⟩)
    (fun z hz => hΦD (x := (z.1.1, z.2)) ⟨hz.1.1, hz.2⟩)
    (fun z hz => ⟨⟨(hΨU hz).1, mem_univ _⟩, (hΨU hz).2⟩)
    (fun v => (hT v).comp hπM.contMDiffOn (fun _ hz => hz)) contMDiffOn_snd k

end DifferentialGeometry.Analysis.HeatEquation
