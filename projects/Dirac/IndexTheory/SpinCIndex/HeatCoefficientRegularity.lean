import IndexTheory.SpinCIndex.CoframeHomSection
import IndexTheory.Analysis.BundleHeatCoefficientCoordinates

/-! # Smooth fixed-center heat coefficients in the supplied chart

The existing joint recursion is specialized to a constant parameter, with the
actual partial diffeomorphism and its inverse. Smooth evaluation maps of the
SAME coframe provide its two hom-bundle sections. Every coefficient is then
smooth on the chart target. Connection and potential regularity are explicit
inputs; neither moving-center smoothness nor the heat equation is asserted.
-/

noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- Every finite coefficient of the supplied-chart recursion is smooth on
that chart's target, using its actual inverse and the same coframe. -/
theorem contMDiffOn_bundleHeatCoefficientInChart
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    {K : ∀ y, V y →L[ℝ] V y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (F →L[ℝ] F) (fun y => V y →L[ℝ] V y))))
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hstar : StarConvex ℝ 0 Φ.source)
    {J : E → ℝ} (hJ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ J Φ.source)
    (hJpos : ∀ v ∈ Φ.source, 0 < J v)
    (q : ∀ y, V y ≃L[ℝ] F)
    (hq : ContMDiffOn (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun z : TotalSpace F V => (z.proj, q z.proj z.snd)) (TotalSpace.proj ⁻¹' Φ.target))
    (hqi : ContMDiffOn (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun z : M × F => (⟨z.1, (q z.1).symm z.2⟩ : TotalSpace F V)) (Φ.target ×ˢ univ))
    (a : F) (k : ℕ) :
    ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, bundleHeatCoefficientInCoordinates g cov K Φ Φ.symm J
        (fun y => (q y).symm) a k y⟩ : TotalSpace F V)) Φ.target := by
  have hT := contMDiffOn_inverseCoframe_hom_of_map q hqi
  have hTi := contMDiffOn_coframe_hom_of_map q hq
  have h := contMDiffOn_bundleHeatCoefficientInCoordinates_partial
    (IP := 𝓘(ℝ, E)) (P := E) g cov hcov hK
    (Φ := fun _ => Φ) (Ψ := fun _ => Φ.symm) (J := fun _ => J)
    (T := fun _ y => (q y).symm) (a := fun _ => a)
    (S := univ) (U := Φ.source) (D := univ ×ˢ Φ.target)
    isOpen_univ Φ.open_source hstar (isOpen_univ.prod Φ.open_target)
    (Φ.contMDiffOn.comp contMDiffOn_snd (fun _ hz => hz.2))
    (Φ.symm.contMDiffOn.comp contMDiffOn_snd (fun _ hz => hz.2))
    (hJ.comp contMDiffOn_snd (fun _ hz => hz.2))
    (fun z hz => hJpos z.2 hz.2)
    (fun z hz => ⟨mem_univ _, Φ.map_source hz.2⟩)
    (fun z hz => ⟨mem_univ _, Φ.symm.map_source hz.2⟩)
    (hT.comp contMDiffOn_snd (fun _ hz => hz.2))
    (by
      simpa only [ContinuousLinearEquiv.symm_symm, Function.comp_def] using
        hTi.comp (contMDiffOn_snd (I := 𝓘(ℝ, E))) (fun _ hz => hz.2))
    contMDiffOn_const k
  exact h.comp (contMDiffOn_const.prodMk contMDiffOn_id)
    (fun y hy => ⟨mem_univ (0 : E), hy⟩)

end IndexTheory.SpinCIndex
