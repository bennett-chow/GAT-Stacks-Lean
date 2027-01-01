import SpinCIndex.evidence.ProCutoffCoefficientConsumer
import SpinCIndex.evidence.ProOpenRecursionConsumer

/-! The retained OPEN center inverse and original joint frame evaluation
maps give global smooth cutoff coefficient sections on that SAME center
manifold. No globally smooth center coframe on M is selected. -/

noncomputable section
open Bundle DifferentialGeometry Set
open DifferentialGeometry.Analysis.HeatEquation
open IndexTheory.Index.Spin4
open IndexTheory.SpinCIndex.ProCutoffCoefficientConsumer
open IndexTheory.SpinCIndex.ProOpenRecursionConsumer
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.ProOpenCoefficientConsumer
private abbrev Model4 := EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ Model4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {ι : Type*} {C : SpinCCocycle4 I M ι} (A : SpinCConnectionForms4 C)
local instance : FiniteDimensional ℝ positiveSpinors := FiniteDimensional.trans ℝ ℂ positiveSpinors
local instance : FiniteDimensional ℝ negativeSpinors := FiniteDimensional.trans ℝ ℂ negativeSpinors

/-- Compose the SAME open geometry, inverse, frame and cutoff with the original recursion. -/
theorem originalPositiveOpenCutoffCoefficient_smooth
    (g : SmoothRiemannianMetric I M)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    (S : TopologicalSpace.Opens M) (U : TopologicalSpace.Opens Model4)
    (hstar : StarConvex ℝ 0 (U : Set Model4)) (O : TopologicalSpace.Opens (M × M))
    (Φ : M → Model4 → M) (ψ : M → M → Model4) (J : M → Model4 → ℝ)
    (hΦ : ContMDiffOn (I.prod 𝓘(ℝ, Model4)) I ∞ (Function.uncurry Φ)
      ((S : Set M) ×ˢ (U : Set Model4)))
    (hJ : ContMDiffOn (I.prod 𝓘(ℝ, Model4)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry J)
      ((S : Set M) ×ˢ (U : Set Model4)))
    (hJpos : ∀ z ∈ (S : Set M) ×ˢ (U : Set Model4), 0 < J z.1 z.2)
    (Ψ : O → S × U) (hΨ : ContMDiff (I.prod I) (I.prod 𝓘(ℝ, Model4)) ∞ Ψ)
    (hΨeq : ∀ z : O, ψ (z : M × M).1 (z : M × M).2 = ((Ψ z).2 : Model4))
    (hforward : ∀ (p : S) (v : U), ((p : M), Φ p v) ∈ O)
    (q : M → ∀ y, C.positiveCore.Fiber y ≃L[ℂ] positiveSpinors)
    (hq : ContMDiffOn (I.prod (I.prod 𝓘(ℝ, positiveSpinors))) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z : M × TotalSpace positiveSpinors C.positiveCore.Fiber =>
        (z.2.proj, q z.1 z.2.proj z.2.snd)) {z | (z.1, z.2.proj) ∈ O})
    (hqi : ContMDiffOn (I.prod (I.prod 𝓘(ℝ, positiveSpinors))) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z : M × (M × positiveSpinors) =>
        (⟨z.2.1, (q z.1 z.2.1).symm z.2.2⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber))
      {z | (z.1, z.2.1) ∈ O})
    (a : S → positiveSpinors) (ha : ContMDiff I 𝓘(ℝ, positiveSpinors) ∞ a)
    (η : S × M → ℝ) (hη : ContMDiff (I.prod I) 𝓘(ℝ, ℝ) ∞ η)
    (hsupport : tsupport η ⊆ {z | ((z.1 : M), z.2) ∈ O}) (k : ℕ) :
    ContMDiff (I.prod I) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z : S × M => (⟨z.2, η z • bundleHeatCoefficientInCoordinates g A.positiveCovariantDerivative K
        (Φ z.1) (ψ z.1) (J z.1) (fun y => (q z.1 y).symm.restrictScalars ℝ)
        (a z.1) k z.2⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) := by
  obtain ⟨hW, hΦS, hψS, hJS, hJposS, hΦW, hψU⟩ :=
    openCenter_recursion_geometry S U O Φ ψ J hΦ hJ hJpos Ψ hΨ hΨeq hforward
  refine originalPositiveCutoffCoefficient_smooth (IP := I)
    (Φ := fun p : S => Φ p) (Ψ := fun p : S => ψ p) (J := fun p : S => J p)
    A g hcov hK (fun p : S => q p)
    U.isOpen hstar hW hΦS hψS hJS hJposS hΦW hψU ?_ ?_ ha η hη.contMDiffOn hsupport k
  · exact hq.comp
      (((contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn)
      (fun _ hz => hz)
  · exact hqi.comp
      (((contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn)
      (fun _ hz => hz)

#check @originalPositiveOpenCutoffCoefficient_smooth
#print axioms originalPositiveOpenCutoffCoefficient_smooth

/-- Compose the SAME open geometry, inverse, frame and cutoff with the original recursion. -/
theorem originalNegativeOpenCutoffCoefficient_smooth
    (g : SmoothRiemannianMetric I M)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    (S : TopologicalSpace.Opens M) (U : TopologicalSpace.Opens Model4)
    (hstar : StarConvex ℝ 0 (U : Set Model4)) (O : TopologicalSpace.Opens (M × M))
    (Φ : M → Model4 → M) (ψ : M → M → Model4) (J : M → Model4 → ℝ)
    (hΦ : ContMDiffOn (I.prod 𝓘(ℝ, Model4)) I ∞ (Function.uncurry Φ)
      ((S : Set M) ×ˢ (U : Set Model4)))
    (hJ : ContMDiffOn (I.prod 𝓘(ℝ, Model4)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry J)
      ((S : Set M) ×ˢ (U : Set Model4)))
    (hJpos : ∀ z ∈ (S : Set M) ×ˢ (U : Set Model4), 0 < J z.1 z.2)
    (Ψ : O → S × U) (hΨ : ContMDiff (I.prod I) (I.prod 𝓘(ℝ, Model4)) ∞ Ψ)
    (hΨeq : ∀ z : O, ψ (z : M × M).1 (z : M × M).2 = ((Ψ z).2 : Model4))
    (hforward : ∀ (p : S) (v : U), ((p : M), Φ p v) ∈ O)
    (q : M → ∀ y, C.negativeCore.Fiber y ≃L[ℂ] negativeSpinors)
    (hq : ContMDiffOn (I.prod (I.prod 𝓘(ℝ, negativeSpinors))) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z : M × TotalSpace negativeSpinors C.negativeCore.Fiber =>
        (z.2.proj, q z.1 z.2.proj z.2.snd)) {z | (z.1, z.2.proj) ∈ O})
    (hqi : ContMDiffOn (I.prod (I.prod 𝓘(ℝ, negativeSpinors))) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z : M × (M × negativeSpinors) =>
        (⟨z.2.1, (q z.1 z.2.1).symm z.2.2⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber))
      {z | (z.1, z.2.1) ∈ O})
    (a : S → negativeSpinors) (ha : ContMDiff I 𝓘(ℝ, negativeSpinors) ∞ a)
    (η : S × M → ℝ) (hη : ContMDiff (I.prod I) 𝓘(ℝ, ℝ) ∞ η)
    (hsupport : tsupport η ⊆ {z | ((z.1 : M), z.2) ∈ O}) (k : ℕ) :
    ContMDiff (I.prod I) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z : S × M => (⟨z.2, η z • bundleHeatCoefficientInCoordinates g A.negativeCovariantDerivative K
        (Φ z.1) (ψ z.1) (J z.1) (fun y => (q z.1 y).symm.restrictScalars ℝ)
        (a z.1) k z.2⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) := by
  obtain ⟨hW, hΦS, hψS, hJS, hJposS, hΦW, hψU⟩ :=
    openCenter_recursion_geometry S U O Φ ψ J hΦ hJ hJpos Ψ hΨ hΨeq hforward
  refine originalNegativeCutoffCoefficient_smooth (IP := I)
    (Φ := fun p : S => Φ p) (Ψ := fun p : S => ψ p) (J := fun p : S => J p)
    A g hcov hK (fun p : S => q p)
    U.isOpen hstar hW hΦS hψS hJS hJposS hΦW hψU ?_ ?_ ha η hη.contMDiffOn hsupport k
  · exact hq.comp
      (((contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn)
      (fun _ hz => hz)
  · exact hqi.comp
      (((contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn)
      (fun _ hz => hz)

#check @originalNegativeOpenCutoffCoefficient_smooth
#print axioms originalNegativeOpenCutoffCoefficient_smooth

end IndexTheory.SpinCIndex.ProOpenCoefficientConsumer
