import Continuation.DiracResidualH3.All

/-! The native Gaussian residual has one simultaneous bound in both original H3 spaces. -/

noncomputable section

open Bundle Filter Set IndexTheory.Index TauCeti.Manifold
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff Topology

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

example (c : s.SmoothFrameLiftCover) :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∃ ρ > 0, ∃ η : C^∞⟮I.prod I, M × M; 𝓘(ℝ), ℝ⟯,
      (∀ᶠ q in 𝓝ˢ (diagonal M), η q = 1) ∧
      ∃ B : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2,
        (∀ x, B 0 (x, x) = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber x)) ∧
        ∃ C ≥ 0, ∀ x (v : s.spinorCore.Fiber x), (s.spinorHermitianFiber x v v).re ≤ 1 →
          ∀ t ∈ Ioc (0 : ℝ) 1, ∃ r : s.SmoothSpinorL2,
            (∀ y,
              let L := fun σ z => rawBundleConnLap s.metric s.spinConnection σ z -
                s.spinCurvatureEndomorphism z (σ z)
              let Q : ℝ → ∀ z : M, s.spinorCore.Fiber z := fun u z =>
                η (x, z) • bundleGaussianPolynomial 4
                  (normalPhase (I := I) x (Metric.ball 0 (8 * ρ)))
                  (fun k w => B k (x, w) v) 6 u z
              s.toSpinorSection r y = deriv (fun u => Q u y) t - L (Q t) y) ∧
            ∃ uPos : W₊, ∃ uNeg : W₋,
              j₊ uPos = e₊ (positiveNativeSmoothL2Projection s r) ∧
              j₋ uNeg = e₋ (negativeNativeSmoothL2Projection s r) ∧
              ‖uPos‖ + ‖uNeg‖ ≤ C := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  refine (exists_spinor_gaussian_parametrix_with_H3_residual_bound ζ a b ha hb c).elim ?_
  intro ρ hρ
  refine hρ.2.elim ?_
  intro W hW
  refine hW.2.2.2.2.2.elim ?_
  intro η hη
  refine hη.2.2.2.elim ?_
  intro B hB
  refine hB.elim ?_
  intro F hF
  have hH3 := hF.2.2.2.2.2.2.2.2.2.2.1
  refine (hH3 6 le_rfl).elim ?_
  intro C hC
  refine ⟨ρ, hρ.1, η, hη.1, B, hF.1, 2 * C, mul_nonneg (by norm_num) hC.1, ?_⟩
  intro x v hv t ht
  refine (hC.2 x v hv t ht).elim ?_
  intro r hr
  refine hr.2.elim ?_
  intro up hup
  refine hup.elim ?_
  intro un hu
  refine ⟨r, ?_, up, un, hu.1, hu.2.1, ?_⟩
  · intro y
    have hy := hr.1 y
    dsimp +instances only [bundleGaussianPolynomial, consumerSpinorNorm,
      consumerSpinorRealSpace] at hy ⊢
    convert (sameFun := false) hy
  · exact (add_le_add hu.2.2.1 hu.2.2.2).trans_eq (two_mul C).symm

end Smoothability.SpinSpinCCompatibility
