import Continuation.DiracResidualContinuity.All
import Continuation.DiracResidualHeat.All

/-! The same native order-six Gaussian residual has continuous original H3 heat lifts
with a uniform bound over every nonnegative heat time and all original unit source spinors. -/

noncomputable section

open Bundle Filter Set IndexTheory.Index TauCeti.Manifold
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff Topology NNReal

namespace Smoothability.SpinSpinCCompatibility

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [Nonempty M]
  {s : TangentSpinLift I M}

private abbrev consumerSpinorNorm (x : M) :
    NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
attribute [local instance] consumerSpinorNorm
private abbrev consumerSpinorRealSpace (x : M) :
    NormedSpace ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℝ S)
attribute [local instance] consumerSpinorRealSpace
private local instance consumerSpinorComplexSpace (x : M) : NormedSpace ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℂ S)
private local instance consumerSpinorTower (x : M) :
    IsScalarTower ℝ ℂ (s.spinorCore.Fiber x) := inferInstanceAs (IsScalarTower ℝ ℂ S)
private local instance consumerSpinorFinite (x : M) : FiniteDimensional ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (FiniteDimensional ℂ S)
private local instance consumerSpinorBundle : FiberBundle S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas
private local instance consumerSpinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance consumerSpinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

private local instance residualH3Borel : MeasurableSpace M := borel M
private local instance residualH3BorelSpace : BorelSpace M := ⟨rfl⟩
attribute [local instance] energyResolventCompatibility_positive_norm
  energyResolventCompatibility_positive_inner energyResolventCompatibility_positive_real
  energyResolventCompatibility_negative_norm energyResolventCompatibility_negative_inner
  energyResolventCompatibility_negative_real
attribute [local instance] H1Compatibility_local_1 H1Compatibility_local_2
  H1Compatibility_local_3 H1Compatibility_local_4 H1Compatibility_local_5
  H1Compatibility_local_6 H1Compatibility_local_7 H1Compatibility_local_8
  H1Compatibility_local_9 H1Compatibility_local_10 H1Compatibility_local_11
  H1Compatibility_local_12 H1Compatibility_local_13 H1Compatibility_local_14
  H1Compatibility_local_15
attribute [local instance] positiveEnergyH1Inner positiveEnergyL2Inner
  positiveEnergyTargetInner positiveEnergyH1Complete
  negativeEnergyH1Inner negativeEnergyL2Inner negativeEnergyTargetInner negativeEnergyH1Complete
variable {J : Type*} [Fintype J]
  (ζ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ζ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ζ j) ⊆ s.smoothFrameLiftCover.cover (b j))
local notation "Cₛ" => spinCCocycle s.smoothFrameLiftCover
local notation "V₊" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore Cₛ)
local notation "V₋" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore Cₛ)
local notation "W₊" => HermitianSectionH3.H3 (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ζ a b ha hb
local notation "W₋" => HermitianSectionH3.H3 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ζ a b ha hb
local notation "e₊" => Spin4.positiveSmoothEmbedding Cₛ s.metric
local notation "e₋" => Spin4.negativeSmoothEmbedding Cₛ s.metric
local notation "j₊" => HermitianSectionH3.inclusion (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ζ a b ha hb
local notation "j₋" => HermitianSectionH3.inclusion (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ζ a b ha hb
private local instance consumerSpinorComplexVector : VectorBundle ℂ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_vectorBundle


private local instance nativePositiveH3NormedAddCommGroup : NormedAddCommGroup W₊ :=
  inferInstance
private local instance nativePositiveH3SeminormedAddCommGroup : SeminormedAddCommGroup W₊ :=
  (nativePositiveH3NormedAddCommGroup ζ a b ha hb).toSeminormedAddCommGroup
private local instance nativePositiveH3BoundedSMul : IsBoundedSMul ℂ W₊ :=
  @NormedSpace.toIsBoundedSMul ℂ W₊ _
    (nativePositiveH3SeminormedAddCommGroup ζ a b ha hb)
    (HermitianSectionH3.originalNormedSpace (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ζ a b ha hb)

private local instance nativeNegativeH3NormedAddCommGroup : NormedAddCommGroup W₋ :=
  inferInstance
private local instance nativeNegativeH3SeminormedAddCommGroup : SeminormedAddCommGroup W₋ :=
  (nativeNegativeH3NormedAddCommGroup ζ a b ha hb).toSeminormedAddCommGroup
private local instance nativeNegativeH3BoundedSMul : IsBoundedSMul ℂ W₋ :=
  @NormedSpace.toIsBoundedSMul ℂ W₋ _
    (nativeNegativeH3SeminormedAddCommGroup ζ a b ha hb)
    (HermitianSectionH3.originalNormedSpace (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ζ a b ha hb)

local notation "Param" => Ioi (0 : ℝ) × TotalSpace S s.spinorCore.Fiber

example (c : s.SmoothFrameLiftCover) :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∃ ρ > 0, ∃ η : C^∞⟮I.prod I, M × M; 𝓘(ℝ), ℝ⟯,
      (∀ᶠ q in 𝓝ˢ (diagonal M), η q = 1) ∧
      ∃ B : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2,
        (∀ x, B 0 (x, x) = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber x)) ∧
        ∃ r Φ : Param → s.SmoothSpinorL2,
          Continuous r ∧ Continuous Φ ∧
          (∀ p y,
            let L := fun σ z => rawBundleConnLap s.metric s.spinConnection σ z -
              s.spinCurvatureEndomorphism z (σ z)
            let Q : ℝ → ∀ z : M, s.spinorCore.Fiber z := fun u z =>
              η (p.2.proj, z) • bundleGaussianPolynomial 4
                (normalPhase (I := I) p.2.proj (Metric.ball 0 (8 * ρ)))
                (fun k w => B k (p.2.proj, w) p.2.2) 6 u z
            s.toSpinorSection (r p) y = deriv (fun u => Q u y) p.1 - L (Q p.1) y) ∧
          (∀ p y,
            let L := fun σ z => rawBundleConnLap s.metric s.spinConnection σ z -
              s.spinCurvatureEndomorphism z (σ z)
            s.toSpinorSection (Φ p) y = s.toSpinorSection (r p) y -
              (2 : ℝ) • L (s.toSpinorSection (r p)) y + L (L (s.toSpinorSection (r p))) y) ∧
          ∃ uPos : ℝ≥0 × Param → W₊, ∃ uNeg : ℝ≥0 × Param → W₋,
            Continuous uPos ∧ Continuous uNeg ∧
            (∀ q, j₊ (uPos q) = positiveDiracHeat s ζ a b ha hb q.1
                (positiveNativeSmoothL2ToChiralL2 s (r q.2)) ∧
              j₋ (uNeg q) = negativeDiracHeat s ζ a b ha hb q.1
                (negativeNativeSmoothL2ToChiralL2 s (r q.2))) ∧
            (∀ (t : ℝ) (ht : 0 < t) (p : Param),
              uPos (t.toNNReal, p) = positiveDiracHeatH3 s ζ a b ha hb t ht
                (positiveNativeSmoothL2ToChiralL2 s (r p)) ∧
              uNeg (t.toNNReal, p) = negativeDiracHeatH3 s ζ a b ha hb t ht
                (negativeNativeSmoothL2ToChiralL2 s (r p))) ∧
            ∃ C ≥ 0, ∀ q : ℝ≥0 × Param,
              (s.spinorHermitianFiber q.2.2.proj q.2.2.2 q.2.2.2).re ≤ 1 →
              (q.2.1 : ℝ) ≤ 1 → ‖uPos q‖ + ‖uNeg q‖ ≤ C := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  refine (exists_spinor_gaussian_parametrix_with_continuous_H3_residual_family
    ζ a b ha hb c).elim ?_
  intro ρ hρ
  refine hρ.2.elim ?_
  intro W hW
  refine hW.2.2.2.2.2.elim ?_
  intro η hη
  refine hη.2.2.2.elim ?_
  intro B hB
  refine hB.elim ?_
  intro F hF
  have hfamily := hF.2.2.2.2.2.2.2.2.2.2.2.1
  have hbound := hF.2.2.2.2.2.2.2.2.2.2.2.2
  refine (hbound 6 2 (by norm_num)).elim ?_
  intro A hA
  refine (hfamily 6).elim ?_
  intro r hr
  refine hr.elim ?_
  intro Φ hΦ
  let L := fun σ y => rawBundleConnLap s.metric s.spinConnection σ y -
    s.spinCurvatureEndomorphism y (σ y)
  let Q := fun (p : TotalSpace S s.spinorCore.Fiber) u y =>
    η (p.proj, y) • bundleGaussianPolynomial 4
      (normalPhase (I := I) p.proj (Metric.ball 0 (8 * ρ)))
      (fun k w => B k (p.proj, w) p.2) 6 u y
  let R := fun (p : Param) y => deriv (fun u => Q p.2 u y) p.1 - L (Q p.2 p.1) y
  have hrval (p : Param) : (s.toSpinorSection (r p) : ∀ y, s.spinorCore.Fiber y) = R p := by
    funext y
    have hy := hΦ.2.2.1 p y
    dsimp +instances only [L, Q, R, bundleGaussianPolynomial, consumerSpinorNorm,
      consumerSpinorRealSpace] at hy ⊢
    convert (sameFun := false) hy
  have hn (p : Param) (hp : (s.spinorHermitianFiber p.2.proj p.2.2 p.2.2).re ≤ 1)
      (ht : (p.1 : ℝ) ≤ 1) :
      ‖s.spinorL2Embedding (Φ p)‖ ≤ Real.sqrt (64 * A * (s.metricVolume univ).toReal) := by
    apply norm_smoothSpinorL2_graph_forcing_of_iterate_bound
      (r p) (Φ p) (hΦ.2.2.2.1 p) A
    intro y j hj
    have he := hA.2 p.2.proj y p.2.2 hp p.1 ⟨p.1.property, ht⟩ j hj
    dsimp only
    rw [hrval p]
    dsimp +instances only [L, Q, R, bundleGaussianPolynomial, consumerSpinorNorm,
      consumerSpinorRealSpace] at he ⊢
    convert (sameFun := false) he
  refine (exists_continuous_chiralH3_heat_lifts_of_graph s ζ a b ha hb
    r Φ hΦ.2.1 hΦ.2.2.2.1).elim ?_
  intro uPos huPos
  refine huPos.elim ?_
  intro uNeg hu
  refine hu.2.2.2.2.elim ?_
  intro K hK
  refine ⟨ρ, hρ.1, η, hη.1, B, hF.1, r, Φ, hΦ.1, hΦ.2.1, ?_, hΦ.2.2.2.1,
    uPos, uNeg, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1,
    K * Real.sqrt (64 * A * (s.metricVolume univ).toReal),
    mul_nonneg hK.1 (Real.sqrt_nonneg _), ?_⟩
  · intro p y
    exact congrFun (hrval p) y
  · intro q hp ht
    exact (hK.2 q).trans (mul_le_mul_of_nonneg_left (hn q.2 hp ht) hK.1)

end Smoothability.SpinSpinCCompatibility
