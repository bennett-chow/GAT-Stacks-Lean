import SpinCIndex.evidence.ProCutoffCoefficientConsumer

/-! Include the actual model source vector in parameter-dependent recursion. -/

noncomputable section
open Bundle DifferentialGeometry Set
open DifferentialGeometry.Analysis.HeatEquation
open IndexTheory.Index.Spin4
open scoped Manifold ContDiff
open IndexTheory.SpinCIndex.ProParameterCoefficientConsumer
open IndexTheory.SpinCIndex.FamilyCutoffProbe
open IndexTheory.SpinCIndex.ProCutoffCoefficientConsumer
namespace IndexTheory.SpinCIndex.ProCoefficientSourceParameterConsumer
private abbrev Model4 := EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ Model4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [IP.Boundaryless]
  [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]
  {ι : Type*} {C : SpinCCocycle4 I M ι} (A : SpinCConnectionForms4 C)
local instance : FiniteDimensional ℝ positiveSpinors := FiniteDimensional.trans ℝ ℂ positiveSpinors
local instance : FiniteDimensional ℝ negativeSpinors := FiniteDimensional.trans ℝ ℂ negativeSpinors

/-- Add the source vector to a smooth parameter family while retaining
its SAME geometry, original connection, potential, frame and cutoff. -/
theorem originalPositiveCutoffCoefficient_source_smooth
    (g : SmoothRiemannianMetric I M)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    {Φ : P → Model4 → M} {Ψ : P → M → Model4} {J : P → Model4 → ℝ}
    (q : P → ∀ y, C.positiveCore.Fiber y ≃L[ℂ] positiveSpinors)
    {U : Set Model4} {D : Set (P × M)}
    (hU : IsOpen U) (hstar : StarConvex ℝ 0 U) (hD : IsOpen D)
    (hΦ : ContMDiffOn (IP.prod 𝓘(ℝ, Model4)) I ∞ (Function.uncurry Φ) (univ ×ˢ U))
    (hΨ : ContMDiffOn (IP.prod I) 𝓘(ℝ, Model4) ∞ (Function.uncurry Ψ) D)
    (hJ : ContMDiffOn (IP.prod 𝓘(ℝ, Model4)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry J) (univ ×ˢ U))
    (hJpos : ∀ z ∈ univ ×ˢ U, 0 < J z.1 z.2)
    (hΦD : MapsTo (fun z : P × Model4 => (z.1, Φ z.1 z.2)) (univ ×ˢ U) D)
    (hΨU : MapsTo (fun z : P × M => (z.1, Ψ z.1 z.2)) D (univ ×ˢ U))
    (hq : ContMDiffOn (IP.prod (I.prod 𝓘(ℝ, positiveSpinors))) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z : P × TotalSpace positiveSpinors C.positiveCore.Fiber =>
        (z.2.proj, q z.1 z.2.proj z.2.snd)) {z | (z.1, z.2.proj) ∈ D})
    (hqi : ContMDiffOn (IP.prod (I.prod 𝓘(ℝ, positiveSpinors))) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z : P × (M × positiveSpinors) =>
        (⟨z.2.1, (q z.1 z.2.1).symm z.2.2⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber))
      {z | (z.1, z.2.1) ∈ D})
    (η : P × M → ℝ) (hη : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ η D)
    (hsupport : tsupport η ⊆ D) (k : ℕ) :
    ContMDiff ((IP.prod 𝓘(ℝ, positiveSpinors)).prod I) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z : (P × positiveSpinors) × M =>
        (⟨z.2, η (z.1.1, z.2) • bundleHeatCoefficientInCoordinates g A.positiveCovariantDerivative K
          (Φ z.1.1) (Ψ z.1.1) (J z.1.1) (fun y => (q z.1.1 y).symm.restrictScalars ℝ)
          z.1.2 k z.2⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) := by
  refine originalPositiveCutoffCoefficient_smooth (IP := IP.prod 𝓘(ℝ, positiveSpinors))
    (Φ := fun p : P × positiveSpinors => Φ p.1) (Ψ := fun p => Ψ p.1) (J := fun p => J p.1)
    (D := {z | (z.1.1, z.2) ∈ D})
    A g hcov hK (fun p y => q p.1 y) hU hstar
    (hD.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ contMDiff_snd
    (fun z => η (z.1.1, z.2)) ?_ ?_ k
  · exact hΦ.comp ((contMDiff_fst.prodMap contMDiff_id).contMDiffOn)
      (fun _ hz => ⟨mem_univ _, hz.2⟩)
  · exact hΨ.comp ((contMDiff_fst.prodMap contMDiff_id).contMDiffOn) (fun _ hz => hz)
  · exact hJ.comp ((contMDiff_fst.prodMap contMDiff_id).contMDiffOn)
      (fun _ hz => ⟨mem_univ _, hz.2⟩)
  · exact fun z hz => hJpos (z.1.1, z.2) ⟨mem_univ _, hz.2⟩
  · exact fun z hz => hΦD (x := (z.1.1, z.2)) ⟨mem_univ z.1.1, hz.2⟩
  · exact fun z hz => ⟨mem_univ z.1, (hΨU hz).2⟩
  · exact hq.comp ((contMDiff_fst.prodMap contMDiff_id).contMDiffOn) (fun _ hz => hz)
  · exact hqi.comp ((contMDiff_fst.prodMap contMDiff_id).contMDiffOn) (fun _ hz => hz)
  · exact hη.comp ((contMDiff_fst.prodMap contMDiff_id).contMDiffOn) (fun _ hz => hz)
  · intro z hz
    exact hsupport (tsupport_comp_subset_preimage η
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd) hz)

#check @originalPositiveCutoffCoefficient_source_smooth
#print axioms originalPositiveCutoffCoefficient_source_smooth

/-- Add the source vector to a smooth parameter family while retaining
its SAME geometry, original connection, potential, frame and cutoff. -/
theorem originalNegativeCutoffCoefficient_source_smooth
    (g : SmoothRiemannianMetric I M)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    {Φ : P → Model4 → M} {Ψ : P → M → Model4} {J : P → Model4 → ℝ}
    (q : P → ∀ y, C.negativeCore.Fiber y ≃L[ℂ] negativeSpinors)
    {U : Set Model4} {D : Set (P × M)}
    (hU : IsOpen U) (hstar : StarConvex ℝ 0 U) (hD : IsOpen D)
    (hΦ : ContMDiffOn (IP.prod 𝓘(ℝ, Model4)) I ∞ (Function.uncurry Φ) (univ ×ˢ U))
    (hΨ : ContMDiffOn (IP.prod I) 𝓘(ℝ, Model4) ∞ (Function.uncurry Ψ) D)
    (hJ : ContMDiffOn (IP.prod 𝓘(ℝ, Model4)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry J) (univ ×ˢ U))
    (hJpos : ∀ z ∈ univ ×ˢ U, 0 < J z.1 z.2)
    (hΦD : MapsTo (fun z : P × Model4 => (z.1, Φ z.1 z.2)) (univ ×ˢ U) D)
    (hΨU : MapsTo (fun z : P × M => (z.1, Ψ z.1 z.2)) D (univ ×ˢ U))
    (hq : ContMDiffOn (IP.prod (I.prod 𝓘(ℝ, negativeSpinors))) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z : P × TotalSpace negativeSpinors C.negativeCore.Fiber =>
        (z.2.proj, q z.1 z.2.proj z.2.snd)) {z | (z.1, z.2.proj) ∈ D})
    (hqi : ContMDiffOn (IP.prod (I.prod 𝓘(ℝ, negativeSpinors))) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z : P × (M × negativeSpinors) =>
        (⟨z.2.1, (q z.1 z.2.1).symm z.2.2⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber))
      {z | (z.1, z.2.1) ∈ D})
    (η : P × M → ℝ) (hη : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ η D)
    (hsupport : tsupport η ⊆ D) (k : ℕ) :
    ContMDiff ((IP.prod 𝓘(ℝ, negativeSpinors)).prod I) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z : (P × negativeSpinors) × M =>
        (⟨z.2, η (z.1.1, z.2) • bundleHeatCoefficientInCoordinates g A.negativeCovariantDerivative K
          (Φ z.1.1) (Ψ z.1.1) (J z.1.1) (fun y => (q z.1.1 y).symm.restrictScalars ℝ)
          z.1.2 k z.2⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) := by
  refine originalNegativeCutoffCoefficient_smooth (IP := IP.prod 𝓘(ℝ, negativeSpinors))
    (Φ := fun p : P × negativeSpinors => Φ p.1) (Ψ := fun p => Ψ p.1) (J := fun p => J p.1)
    (D := {z | (z.1.1, z.2) ∈ D})
    A g hcov hK (fun p y => q p.1 y) hU hstar
    (hD.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ contMDiff_snd
    (fun z => η (z.1.1, z.2)) ?_ ?_ k
  · exact hΦ.comp ((contMDiff_fst.prodMap contMDiff_id).contMDiffOn)
      (fun _ hz => ⟨mem_univ _, hz.2⟩)
  · exact hΨ.comp ((contMDiff_fst.prodMap contMDiff_id).contMDiffOn) (fun _ hz => hz)
  · exact hJ.comp ((contMDiff_fst.prodMap contMDiff_id).contMDiffOn)
      (fun _ hz => ⟨mem_univ _, hz.2⟩)
  · exact fun z hz => hJpos (z.1.1, z.2) ⟨mem_univ _, hz.2⟩
  · exact fun z hz => hΦD (x := (z.1.1, z.2)) ⟨mem_univ z.1.1, hz.2⟩
  · exact fun z hz => ⟨mem_univ z.1, (hΨU hz).2⟩
  · exact hq.comp ((contMDiff_fst.prodMap contMDiff_id).contMDiffOn) (fun _ hz => hz)
  · exact hqi.comp ((contMDiff_fst.prodMap contMDiff_id).contMDiffOn) (fun _ hz => hz)
  · exact hη.comp ((contMDiff_fst.prodMap contMDiff_id).contMDiffOn) (fun _ hz => hz)
  · intro z hz
    exact hsupport (tsupport_comp_subset_preimage η
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd) hz)

#check @originalNegativeCutoffCoefficient_source_smooth
#print axioms originalNegativeCutoffCoefficient_source_smooth

end IndexTheory.SpinCIndex.ProCoefficientSourceParameterConsumer
