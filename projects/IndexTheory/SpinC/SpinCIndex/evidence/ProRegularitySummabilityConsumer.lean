import IndexTheory.Index.SpinCBundleDiracSmooth4
import IndexTheory.Index.SpinorL2Space4
import IndexTheory.Index.HermitianSectionLocalL2
import IndexTheory.SpinCIndex.RegularityHeatSummability
import IndexTheory.SpinCIndex.SmoothKernelTrace

/-!
Heat summability from the proposed original H4 lift, instantiated on both actual
Pro spinor bundles and on each original smooth Dirac energy core. There is no
assumed heat summability or eigenvalue counting estimate. The H4 geometric
producer remains explicit and open.
-/

noncomputable section
open Bundle Module.End ContinuousLinearMap MeasureTheory
open IndexTheory.Index.HermitianSectionL2
open DifferentialGeometry.Integral.Measure
open IndexTheory.Index.Spin4
open scoped Manifold ContDiff

namespace IndexTheory.SpinCIndex.ProRegularitySummabilityConsumer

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

omit [I.Boundaryless] in
/-- Original positive spinors: finite-fiber evaluation yields heat summability. -/
theorem originalPositive_spectral_regularity_summability
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) {κ : Type*}
    (b : HilbertBasis κ ℂ (PositiveL2Space C g)) (ψ : κ → PositiveSmoothL2 C g)
    (hψb : ∀ j, positiveSmoothEmbedding C g (ψ j) = b j)
    (rate : κ → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    (R : PositiveL2Space C g →L[ℂ] PositiveL2Space C g)
    (hR : ∀ j, R (b j) = ((rate j + 1 : ℝ) : ℂ)⁻¹ • b j)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (J : G →L[ℂ] PositiveL2Space C g) (hJ : Function.Injective J)
    (Q : PositiveL2Space C g →L[ℂ] G) (hQ : J.comp Q = R ^ 2)
    (lift : PositiveSmoothL2 C g →ₗ[ℂ] G)
    (hlift : ∀ s, J (lift s) = positiveSmoothEmbedding C g s)
    (eval : ∀ x, G →L[ℂ] C.positiveCore.Fiber x)
    (heval : ∀ s x, eval x (lift s) = toSection I (riemannianVolumeMeasure I M g) s x)
    (B : ℝ) (hEval : ∀ x, ‖eval x‖ ≤ B) :
    Summable (fun j => (((rate j + 1) ^ 2)⁻¹) ^ 2) ∧
      (∑' j, (((rate j + 1) ^ 2)⁻¹) ^ 2) ≤
        2 * (B * ‖Q‖) ^ 2 * (riemannianVolumeMeasure I M g).real Set.univ ∧
      ∀ t : ℝ, 0 < t → Summable (fun j => Real.exp (-t * rate j)) := by
  let ev : PositiveSmoothL2 C g → ∀ x, C.positiveCore.Fiber x :=
    fun s x => toSection I (riemannianVolumeMeasure I M g) s x
  have hi (s : PositiveSmoothL2 C g) :
      Integrable (fun x => ‖ev s x‖ ^ 2) (riemannianVolumeMeasure I M g) :=
    ((IndexTheory.Index.HermitianSectionLocalL2.continuous_norm_section
      (toSection I (riemannianVolumeMeasure I M g) s).contMDiff.continuous).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hn (s : PositiveSmoothL2 C g) :
      (∫ x, ‖ev s x‖ ^ 2 ∂riemannianVolumeMeasure I M g) = ‖s‖ ^ 2 := by
    exact (norm_smoothEmbedding_sq I (riemannianVolumeMeasure I M g) s).symm.trans
      (congrArg (fun r : ℝ => r ^ 2) ((smoothEmbedding I (riemannianVolumeMeasure I M g)).norm_map s))
  exact summable_heat_of_resolventPowerLift (riemannianVolumeMeasure I M g)
    ev hi hn (positiveSmoothEmbedding C g) b ψ hψb rate hrate R hR J hJ Q 2 hQ
    lift hlift eval heval 2 (fun x => (C.positiveFiber_finrank x).le) B hEval

/-- The original positive energy rates are heat summable once the actual H4
producer is supplied. No separate counting hypothesis occurs. -/
theorem originalPositive_regularity_summability
    (A : SpinCConnectionForms4 C) (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (q : ι → ∀ x : M, IndexTheory.Index.MetricTangentCoframe g x)
    (hmatch : MatchesMetricCoframes (C := C) g q) (reg : SpinCFrameRegularity4 A g q)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (inc : V →L[ℂ] PositiveL2Space C g) (D : V →L[ℂ] NegativeL2Space C g)
    (core : SmoothEnergyCore (E := PositiveSmoothL2 C g) (E' := NegativeSmoothL2 C g)
      inc D
      (show PositiveSmoothL2 C g →ₗ[ℂ] NegativeSmoothL2 C g from
        smoothBundleDiracPlus A g q hmatch reg)
      (show NegativeSmoothL2 C g →ₗ[ℂ] PositiveSmoothL2 C g from
        smoothBundleDiracMinus A g q hmatch reg))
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
    (B : ℝ) (hEval : ∀ x, ‖eval x‖ ≤ B) :
    Summable (fun j : EnergyEigenmode inc D h =>
      (((energyEigenrate inc D h j + 1) ^ 2)⁻¹) ^ 2) ∧
      (∑' j : EnergyEigenmode inc D h, (((energyEigenrate inc D h j + 1) ^ 2)⁻¹) ^ 2) ≤
        2 * (B * ‖Q‖) ^ 2 * (riemannianVolumeMeasure I M g).real Set.univ ∧
      ∀ t : ℝ, 0 < t → Summable (fun j : EnergyEigenmode inc D h =>
        Real.exp (-t * energyEigenrate inc D h j)) := by
  have hψ (j : EnergyEigenmode inc D h) :
      positiveSmoothEmbedding C g (core.smoothEigenvector h hc hd hreg j) =
        energyEigenbasis inc D h hc hd j := by
    rw [← hsource]
    exact core.smoothEigenvector_embedding h hc hd hreg j
  have hR (j : EnergyEigenmode inc D h) :
      energyResolvent inc D h (energyEigenbasis inc D h hc hd j) =
        ((energyEigenrate inc D h j + 1 : ℝ) : ℂ)⁻¹ • energyEigenbasis inc D h hc hd j := by
    exact (energyEigenbasis_apply inc D h hc hd j).trans
      (congrArg (fun z : ℂ => z • energyEigenbasis inc D h hc hd j)
        (energyEigenrate_inv_add_one inc D h j).symm)
  exact originalPositive_spectral_regularity_summability g
    (energyEigenbasis inc D h hc hd) (fun j => core.smoothEigenvector h hc hd hreg j) hψ
    (energyEigenrate inc D h) (energyEigenrate_nonneg inc D h hd) (energyResolvent inc D h) hR
    J hJ Q hQ lift hlift eval heval B hEval


omit [I.Boundaryless] in
/-- Original negative spinors: finite-fiber evaluation yields heat summability. -/
theorem originalNegative_spectral_regularity_summability
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) {κ : Type*}
    (b : HilbertBasis κ ℂ (NegativeL2Space C g)) (ψ : κ → NegativeSmoothL2 C g)
    (hψb : ∀ j, negativeSmoothEmbedding C g (ψ j) = b j)
    (rate : κ → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    (R : NegativeL2Space C g →L[ℂ] NegativeL2Space C g)
    (hR : ∀ j, R (b j) = ((rate j + 1 : ℝ) : ℂ)⁻¹ • b j)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (J : G →L[ℂ] NegativeL2Space C g) (hJ : Function.Injective J)
    (Q : NegativeL2Space C g →L[ℂ] G) (hQ : J.comp Q = R ^ 2)
    (lift : NegativeSmoothL2 C g →ₗ[ℂ] G)
    (hlift : ∀ s, J (lift s) = negativeSmoothEmbedding C g s)
    (eval : ∀ x, G →L[ℂ] C.negativeCore.Fiber x)
    (heval : ∀ s x, eval x (lift s) = toSection I (riemannianVolumeMeasure I M g) s x)
    (B : ℝ) (hEval : ∀ x, ‖eval x‖ ≤ B) :
    Summable (fun j => (((rate j + 1) ^ 2)⁻¹) ^ 2) ∧
      (∑' j, (((rate j + 1) ^ 2)⁻¹) ^ 2) ≤
        2 * (B * ‖Q‖) ^ 2 * (riemannianVolumeMeasure I M g).real Set.univ ∧
      ∀ t : ℝ, 0 < t → Summable (fun j => Real.exp (-t * rate j)) := by
  let ev : NegativeSmoothL2 C g → ∀ x, C.negativeCore.Fiber x :=
    fun s x => toSection I (riemannianVolumeMeasure I M g) s x
  have hi (s : NegativeSmoothL2 C g) :
      Integrable (fun x => ‖ev s x‖ ^ 2) (riemannianVolumeMeasure I M g) :=
    ((IndexTheory.Index.HermitianSectionLocalL2.continuous_norm_section
      (toSection I (riemannianVolumeMeasure I M g) s).contMDiff.continuous).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hn (s : NegativeSmoothL2 C g) :
      (∫ x, ‖ev s x‖ ^ 2 ∂riemannianVolumeMeasure I M g) = ‖s‖ ^ 2 := by
    exact (norm_smoothEmbedding_sq I (riemannianVolumeMeasure I M g) s).symm.trans
      (congrArg (fun r : ℝ => r ^ 2) ((smoothEmbedding I (riemannianVolumeMeasure I M g)).norm_map s))
  exact summable_heat_of_resolventPowerLift (riemannianVolumeMeasure I M g)
    ev hi hn (negativeSmoothEmbedding C g) b ψ hψb rate hrate R hR J hJ Q 2 hQ
    lift hlift eval heval 2 (fun x => (C.negativeFiber_finrank x).le) B hEval

/-- The original negative energy rates are heat summable once the actual H4
producer is supplied. No separate counting hypothesis occurs. -/
theorem originalNegative_regularity_summability
    (A : SpinCConnectionForms4 C) (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (q : ι → ∀ x : M, IndexTheory.Index.MetricTangentCoframe g x)
    (hmatch : MatchesMetricCoframes (C := C) g q) (reg : SpinCFrameRegularity4 A g q)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (inc : V →L[ℂ] NegativeL2Space C g) (D : V →L[ℂ] PositiveL2Space C g)
    (core : SmoothEnergyCore (E := NegativeSmoothL2 C g) (E' := PositiveSmoothL2 C g)
      inc D
      (show NegativeSmoothL2 C g →ₗ[ℂ] PositiveSmoothL2 C g from
        smoothBundleDiracMinus A g q hmatch reg)
      (show PositiveSmoothL2 C g →ₗ[ℂ] NegativeSmoothL2 C g from
        smoothBundleDiracPlus A g q hmatch reg))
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
    (B : ℝ) (hEval : ∀ x, ‖eval x‖ ≤ B) :
    Summable (fun j : EnergyEigenmode inc D h =>
      (((energyEigenrate inc D h j + 1) ^ 2)⁻¹) ^ 2) ∧
      (∑' j : EnergyEigenmode inc D h, (((energyEigenrate inc D h j + 1) ^ 2)⁻¹) ^ 2) ≤
        2 * (B * ‖Q‖) ^ 2 * (riemannianVolumeMeasure I M g).real Set.univ ∧
      ∀ t : ℝ, 0 < t → Summable (fun j : EnergyEigenmode inc D h =>
        Real.exp (-t * energyEigenrate inc D h j)) := by
  have hψ (j : EnergyEigenmode inc D h) :
      negativeSmoothEmbedding C g (core.smoothEigenvector h hc hd hreg j) =
        energyEigenbasis inc D h hc hd j := by
    rw [← hsource]
    exact core.smoothEigenvector_embedding h hc hd hreg j
  have hR (j : EnergyEigenmode inc D h) :
      energyResolvent inc D h (energyEigenbasis inc D h hc hd j) =
        ((energyEigenrate inc D h j + 1 : ℝ) : ℂ)⁻¹ • energyEigenbasis inc D h hc hd j := by
    exact (energyEigenbasis_apply inc D h hc hd j).trans
      (congrArg (fun z : ℂ => z • energyEigenbasis inc D h hc hd j)
        (energyEigenrate_inv_add_one inc D h j).symm)
  exact originalNegative_spectral_regularity_summability g
    (energyEigenbasis inc D h hc hd) (fun j => core.smoothEigenvector h hc hd hreg j) hψ
    (energyEigenrate inc D h) (energyEigenrate_nonneg inc D h hd) (energyResolvent inc D h) hR
    J hJ Q hQ lift hlift eval heval B hEval


#check @originalPositive_spectral_regularity_summability
#print axioms originalPositive_spectral_regularity_summability
#check @originalPositive_regularity_summability
#print axioms originalPositive_regularity_summability
#check @originalNegative_spectral_regularity_summability
#print axioms originalNegative_spectral_regularity_summability
#check @originalNegative_regularity_summability
#print axioms originalNegative_regularity_summability

end IndexTheory.SpinCIndex.ProRegularitySummabilityConsumer
