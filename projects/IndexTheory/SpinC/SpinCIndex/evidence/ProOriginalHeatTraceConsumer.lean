import SpinCIndex.evidence.ProRegularitySummabilityConsumer
import IndexTheory.SpinCIndex.RegularityKernelAction
import IndexTheory.SpinCIndex.SmoothKernelTrace

/-! Original diagonal kernel integral equals the SAME analytic energy-heat
trace in ANY complex Hilbert basis. All heat summability and pointwise bounds
are derived from the faithful H4 contract, with the original L2 norm law. -/

noncomputable section
open Bundle Module.End ContinuousLinearMap MeasureTheory
open IndexTheory.Index.HermitianSectionL2
open DifferentialGeometry.Integral.Measure
open IndexTheory.Index.Spin4
open scoped Manifold ContDiff

open IndexTheory.SpinCIndex.ProRegularitySummabilityConsumer
namespace IndexTheory.SpinCIndex.ProOriginalHeatTraceConsumer

variable {Hmodel : Type*} [TopologicalSpace Hmodel]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) Hmodel} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace Hmodel M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩
local instance positiveFiberFinite : ∀ x, FiniteDimensional ℂ (C.positiveCore.Fiber x) :=
  fun x => VectorBundle.finiteDimensional ℂ positiveSpinors C.positiveCore.Fiber x
local instance positiveFiberComplete : ∀ x, CompleteSpace (C.positiveCore.Fiber x) :=
  fun x => FiniteDimensional.complete ℂ (C.positiveCore.Fiber x)
local instance negativeFiberFinite : ∀ x, FiniteDimensional ℂ (C.negativeCore.Fiber x) :=
  fun x => VectorBundle.finiteDimensional ℂ negativeSpinors C.negativeCore.Fiber x
local instance negativeFiberComplete : ∀ x, CompleteSpace (C.negativeCore.Fiber x) :=
  fun x => FiniteDimensional.complete ℂ (C.negativeCore.Fiber x)

/-- The real trace integral of the ORIGINAL chiral kernel equals the SAME
analytic heat diagonal sum in every complex Hilbert basis. The original
normalization, heat sum and eigensection bound are all derived. -/
theorem originalPositive_regularity_energyKernel_trace
    (A : SpinCConnectionForms4 C) (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (qGlobal : ι → ∀ x : M, IndexTheory.Index.MetricTangentCoframe g x)
    (hmatch : MatchesMetricCoframes (C := C) g qGlobal) (R : SpinCFrameRegularity4 A g qGlobal)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (inc : V →L[ℂ] PositiveL2Space C g) (D : V →L[ℂ] NegativeL2Space C g)
    (core : SmoothEnergyCore (E := PositiveSmoothL2 C g) (E' := NegativeSmoothL2 C g)
      inc D
      (show PositiveSmoothL2 C g →ₗ[ℂ] NegativeSmoothL2 C g from
        smoothBundleDiracPlus A g qGlobal hmatch R)
      (show NegativeSmoothL2 C g →ₗ[ℂ] PositiveSmoothL2 C g from
        smoothBundleDiracMinus A g qGlobal hmatch R))
    (hsource : core.sourceEmbedding = positiveSmoothEmbedding C g)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖inc v‖ ^ 2 + ‖D v‖ ^ 2)
    (hc : IsCompactOperator inc) (hd : DenseRange inc)
    (hreg : ∀ r : ℝ, 0 ≤ r → ∀ u : weakEnergyEigenspace inc D r,
      ∃ x, core.lift x = (u : V))
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (J : G →L[ℂ] PositiveL2Space C g) (hJ : Function.Injective J)
    (Q : PositiveL2Space C g →L[ℂ] G) (hQ : J.comp Q = energyResolvent inc D h ^ 2)
    (lift : PositiveSmoothL2 C g →ₗ[ℂ] G)
    (hlift : ∀ s, J (lift s) = positiveSmoothEmbedding C g s)
    (eval : ∀ x, G →L[ℂ] C.positiveCore.Fiber x)
    (heval : ∀ s x, eval x (lift s) = toSection I (riemannianVolumeMeasure I M g) s x)
    (Be : ℝ) (hEval : ∀ x, ‖eval x‖ ≤ Be)
    {κ : Type*} (e : HilbertBasis κ ℂ (PositiveL2Space C g))
    {t : ℝ} (ht : 0 < t) :
    (∫ x, (finiteComplexTrace (core.energySectionKernel
      (fun s : PositiveSmoothL2 C g => toSection I (riemannianVolumeMeasure I M g) s)
      h hc hd hreg t x x)).re ∂riemannianVolumeMeasure I M g) =
      (∑' j, inner ℂ (e j) (energyHeat inc D h hc hd t.toNNReal (e j))).re := by
  have hψ (j : EnergyEigenmode inc D h) :
      positiveSmoothEmbedding C g ((core.smoothEigenvector h hc hd hreg j : PositiveSmoothL2 C g)) =
        energyEigenbasis inc D h hc hd j := by
    rw [← hsource]
    exact core.smoothEigenvector_embedding h hc hd hreg j
  have hR (j : EnergyEigenmode inc D h) :
      energyResolvent inc D h (energyEigenbasis inc D h hc hd j) =
        (((energyEigenrate inc D h j + 1 : ℝ) : ℂ)⁻¹) • energyEigenbasis inc D h hc hd j := by
    exact (energyEigenbasis_apply inc D h hc hd j).trans
      (congrArg (fun a : ℂ => a • energyEigenbasis inc D h hc hd j)
        (energyEigenrate_inv_add_one (𝕜 := ℂ) inc D h j).symm)
  have hb (j : EnergyEigenmode inc D h) (y : M) :
      ‖toSection I (riemannianVolumeMeasure I M g) ((core.smoothEigenvector h hc hd hreg j : PositiveSmoothL2 C g)) y‖ ≤
        (|Be| * ‖Q‖) * (energyEigenrate inc D h j + 1)^2 := by
    have hv : J (lift ((core.smoothEigenvector h hc hd hreg j : PositiveSmoothL2 C g))) = energyEigenbasis inc D h hc hd j :=
      (hlift _).trans (hψ j)
    have hn := norm_evaluate_resolventPowerLift_eigenvector
      (energyEigenbasis inc D h hc hd) (energyEigenrate inc D h)
      (energyEigenrate_nonneg inc D h hd) (energyResolvent inc D h) hR J hJ Q 2 hQ
      (eval y) j (lift ((core.smoothEigenvector h hc hd hreg j : PositiveSmoothL2 C g))) hv
    rw [heval] at hn
    exact hn.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((hEval y).trans (le_abs_self Be)) (norm_nonneg Q)) (sq_nonneg _))
  have hs := (originalPositive_regularity_summability A g qGlobal hmatch R inc D core hsource h hc hd hreg
    J hJ Q hQ lift hlift eval heval Be hEval).2.2 (t / 2) (by positivity)
  have hi (s : PositiveSmoothL2 C g) :
      Integrable (fun x => ‖toSection I (riemannianVolumeMeasure I M g) s x‖ ^ 2)
        (riemannianVolumeMeasure I M g) :=
    ((IndexTheory.Index.HermitianSectionLocalL2.continuous_norm_section
      (toSection I (riemannianVolumeMeasure I M g) s).contMDiff.continuous).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hnorm (s : PositiveSmoothL2 C g) :
      (∫ x, ‖toSection I (riemannianVolumeMeasure I M g) s x‖ ^ 2
        ∂riemannianVolumeMeasure I M g) = ‖s‖ ^ 2 := by
    have heq := norm_smoothEmbedding_sq I (riemannianVolumeMeasure I M g) s
    rw [(smoothEmbedding I (riemannianVolumeMeasure I M g)).norm_map] at heq
    exact heq.symm
  exact core.energySectionKernel_integral_eq_heat_diagonal
    (fun s : PositiveSmoothL2 C g => toSection I (riemannianVolumeMeasure I M g) s)
    (riemannianVolumeMeasure I M g) hi hnorm h hc hd hreg
    (|Be| * ‖Q‖) (mul_nonneg (abs_nonneg _) (norm_nonneg _)) 2 hb e ht hs

#check @originalPositive_regularity_energyKernel_trace
#print axioms originalPositive_regularity_energyKernel_trace

/-- The real trace integral of the ORIGINAL chiral kernel equals the SAME
analytic heat diagonal sum in every complex Hilbert basis. The original
normalization, heat sum and eigensection bound are all derived. -/
theorem originalNegative_regularity_energyKernel_trace
    (A : SpinCConnectionForms4 C) (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (qGlobal : ι → ∀ x : M, IndexTheory.Index.MetricTangentCoframe g x)
    (hmatch : MatchesMetricCoframes (C := C) g qGlobal) (R : SpinCFrameRegularity4 A g qGlobal)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (inc : V →L[ℂ] NegativeL2Space C g) (D : V →L[ℂ] PositiveL2Space C g)
    (core : SmoothEnergyCore (E := NegativeSmoothL2 C g) (E' := PositiveSmoothL2 C g)
      inc D
      (show NegativeSmoothL2 C g →ₗ[ℂ] PositiveSmoothL2 C g from
        smoothBundleDiracMinus A g qGlobal hmatch R)
      (show PositiveSmoothL2 C g →ₗ[ℂ] NegativeSmoothL2 C g from
        smoothBundleDiracPlus A g qGlobal hmatch R))
    (hsource : core.sourceEmbedding = negativeSmoothEmbedding C g)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖inc v‖ ^ 2 + ‖D v‖ ^ 2)
    (hc : IsCompactOperator inc) (hd : DenseRange inc)
    (hreg : ∀ r : ℝ, 0 ≤ r → ∀ u : weakEnergyEigenspace inc D r,
      ∃ x, core.lift x = (u : V))
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (J : G →L[ℂ] NegativeL2Space C g) (hJ : Function.Injective J)
    (Q : NegativeL2Space C g →L[ℂ] G) (hQ : J.comp Q = energyResolvent inc D h ^ 2)
    (lift : NegativeSmoothL2 C g →ₗ[ℂ] G)
    (hlift : ∀ s, J (lift s) = negativeSmoothEmbedding C g s)
    (eval : ∀ x, G →L[ℂ] C.negativeCore.Fiber x)
    (heval : ∀ s x, eval x (lift s) = toSection I (riemannianVolumeMeasure I M g) s x)
    (Be : ℝ) (hEval : ∀ x, ‖eval x‖ ≤ Be)
    {κ : Type*} (e : HilbertBasis κ ℂ (NegativeL2Space C g))
    {t : ℝ} (ht : 0 < t) :
    (∫ x, (finiteComplexTrace (core.energySectionKernel
      (fun s : NegativeSmoothL2 C g => toSection I (riemannianVolumeMeasure I M g) s)
      h hc hd hreg t x x)).re ∂riemannianVolumeMeasure I M g) =
      (∑' j, inner ℂ (e j) (energyHeat inc D h hc hd t.toNNReal (e j))).re := by
  have hψ (j : EnergyEigenmode inc D h) :
      negativeSmoothEmbedding C g ((core.smoothEigenvector h hc hd hreg j : NegativeSmoothL2 C g)) =
        energyEigenbasis inc D h hc hd j := by
    rw [← hsource]
    exact core.smoothEigenvector_embedding h hc hd hreg j
  have hR (j : EnergyEigenmode inc D h) :
      energyResolvent inc D h (energyEigenbasis inc D h hc hd j) =
        (((energyEigenrate inc D h j + 1 : ℝ) : ℂ)⁻¹) • energyEigenbasis inc D h hc hd j := by
    exact (energyEigenbasis_apply inc D h hc hd j).trans
      (congrArg (fun a : ℂ => a • energyEigenbasis inc D h hc hd j)
        (energyEigenrate_inv_add_one (𝕜 := ℂ) inc D h j).symm)
  have hb (j : EnergyEigenmode inc D h) (y : M) :
      ‖toSection I (riemannianVolumeMeasure I M g) ((core.smoothEigenvector h hc hd hreg j : NegativeSmoothL2 C g)) y‖ ≤
        (|Be| * ‖Q‖) * (energyEigenrate inc D h j + 1)^2 := by
    have hv : J (lift ((core.smoothEigenvector h hc hd hreg j : NegativeSmoothL2 C g))) = energyEigenbasis inc D h hc hd j :=
      (hlift _).trans (hψ j)
    have hn := norm_evaluate_resolventPowerLift_eigenvector
      (energyEigenbasis inc D h hc hd) (energyEigenrate inc D h)
      (energyEigenrate_nonneg inc D h hd) (energyResolvent inc D h) hR J hJ Q 2 hQ
      (eval y) j (lift ((core.smoothEigenvector h hc hd hreg j : NegativeSmoothL2 C g))) hv
    rw [heval] at hn
    exact hn.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((hEval y).trans (le_abs_self Be)) (norm_nonneg Q)) (sq_nonneg _))
  have hs := (originalNegative_regularity_summability A g qGlobal hmatch R inc D core hsource h hc hd hreg
    J hJ Q hQ lift hlift eval heval Be hEval).2.2 (t / 2) (by positivity)
  have hi (s : NegativeSmoothL2 C g) :
      Integrable (fun x => ‖toSection I (riemannianVolumeMeasure I M g) s x‖ ^ 2)
        (riemannianVolumeMeasure I M g) :=
    ((IndexTheory.Index.HermitianSectionLocalL2.continuous_norm_section
      (toSection I (riemannianVolumeMeasure I M g) s).contMDiff.continuous).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hnorm (s : NegativeSmoothL2 C g) :
      (∫ x, ‖toSection I (riemannianVolumeMeasure I M g) s x‖ ^ 2
        ∂riemannianVolumeMeasure I M g) = ‖s‖ ^ 2 := by
    have heq := norm_smoothEmbedding_sq I (riemannianVolumeMeasure I M g) s
    rw [(smoothEmbedding I (riemannianVolumeMeasure I M g)).norm_map] at heq
    exact heq.symm
  exact core.energySectionKernel_integral_eq_heat_diagonal
    (fun s : NegativeSmoothL2 C g => toSection I (riemannianVolumeMeasure I M g) s)
    (riemannianVolumeMeasure I M g) hi hnorm h hc hd hreg
    (|Be| * ‖Q‖) (mul_nonneg (abs_nonneg _) (norm_nonneg _)) 2 hb e ht hs

#check @originalNegative_regularity_energyKernel_trace
#print axioms originalNegative_regularity_energyKernel_trace

end IndexTheory.SpinCIndex.ProOriginalHeatTraceConsumer
