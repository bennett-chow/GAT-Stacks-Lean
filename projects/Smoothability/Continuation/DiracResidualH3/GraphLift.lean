import Continuation.DiracChiralGraph.All
import Continuation.DiracH3Resolvent.All

/-! The original squared resolvent lifts the actual full-spinor graph forcing to original H3. -/
noncomputable section
open Bundle Set IndexTheory.Index
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff
namespace Smoothability.SpinSpinCCompatibility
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
variable {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] (s : TangentSpinLift I M)
private local instance energySquareH3Borel : MeasurableSpace M := borel M
private local instance energySquareH3BorelSpace : BorelSpace M := ⟨rfl⟩
open HermitianSectionH1
variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ s.smoothFrameLiftCover.cover (b j))
attribute [local instance] positiveEnergyH1Inner positiveEnergyL2Inner
  positiveEnergyTargetInner positiveEnergyH1Complete
  negativeEnergyH1Inner negativeEnergyL2Inner negativeEnergyTargetInner negativeEnergyH1Complete

local notation "Cₛ" => spinCCocycle s.smoothFrameLiftCover
local notation "V₊" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore Cₛ)
local notation "V₋" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore Cₛ)
local notation "H₊" => H1 (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb
local notation "H₋" => H1 (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb
local notation "L₊" => Spin4.PositiveL2Space Cₛ s.metric
local notation "L₋" => Spin4.NegativeL2Space Cₛ s.metric
local notation "Z₊" => HermitianSectionH2.H2 (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "Z₋" => HermitianSectionH2.H2 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb
local notation "i₊" => inclusion (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "i₋" => inclusion (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb
local notation "W₊" => HermitianSectionH3.H3 (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "W₋" => HermitianSectionH3.H3 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb

local notation "e₊" => Spin4.positiveSmoothEmbedding Cₛ s.metric
local notation "e₋" => Spin4.negativeSmoothEmbedding Cₛ s.metric


section Positive
private local instance positiveH3NormedAddCommGroup : NormedAddCommGroup W₊ := inferInstance
private local instance positiveH3SeminormedAddCommGroup : SeminormedAddCommGroup W₊ :=
  (positiveH3NormedAddCommGroup s ρ a b ha hb).toSeminormedAddCommGroup
private local instance positiveH3BoundedSMul : IsBoundedSMul ℂ W₊ :=
  @NormedSpace.toIsBoundedSMul ℂ W₊ _
    (positiveH3SeminormedAddCommGroup s ρ a b ha hb)
    (HermitianSectionH3.originalNormedSpace (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb)

/-- The actual positive H3 lift of full-spinor graph forcing recovers the projected input
and is bounded by the original full-spinor forcing norm. -/
theorem exists_positiveDiracEnergyResolventSqH3_graph_forcing_bound :
    ∃ K ≥ 0, ∀ (ψ Φ : s.SmoothSpinorL2),
    (∀ x,
      let L := fun σ y => rawBundleConnLap s.metric s.spinConnection σ y -
        s.spinCurvatureEndomorphism y (σ y)
      s.toSpinorSection Φ x = s.toSpinorSection ψ x -
        (2 : ℝ) • L (s.toSpinorSection ψ) x + L (L (s.toSpinorSection ψ)) x) →
    HermitianSectionH3.inclusion (F := Spin4.positiveSpinors) (V := V₊)
        I s.metric ρ a b ha hb
        (positiveDiracEnergyResolventSqH3 s ρ a b ha hb
          (e₊ (positiveNativeSmoothL2Projection s Φ))) =
      e₊ (positiveNativeSmoothL2Projection s ψ) ∧
    ‖positiveDiracEnergyResolventSqH3 s ρ a b ha hb
      (e₊ (positiveNativeSmoothL2Projection s Φ))‖ ≤
      K * ‖s.spinorL2Embedding Φ‖ := by
  let : NormedSpace ℂ W₊ := HermitianSectionH3.originalNormedSpace
    (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb
  let Q := positiveDiracEnergyResolventSqH3 s ρ a b ha hb
  refine Q.bound.elim ?_
  intro K hK
  refine ⟨K, hK.1.le, ?_⟩
  intro ψ Φ hΦ
  constructor
  · have h := DFunLike.congr_fun
      (positiveDiracEnergyResolventSqH3_inclusion s ρ a b ha hb)
      (e₊ (positiveNativeSmoothL2Projection s Φ))
    change HermitianSectionH3.inclusion (F := Spin4.positiveSpinors) (V := V₊)
        I s.metric ρ a b ha hb
        (positiveDiracEnergyResolventSqH3 s ρ a b ha hb
          (e₊ (positiveNativeSmoothL2Projection s Φ))) =
      (positiveDiracEnergyResolvent s ρ a b ha hb ^ 2)
        (e₊ (positiveNativeSmoothL2Projection s Φ)) at h
    have hr : (positiveDiracEnergyResolvent s ρ a b ha hb ^ 2)
        (e₊ (positiveNativeSmoothL2Projection s Φ)) =
        e₊ (positiveNativeSmoothL2Projection s ψ) := by
      rw [positiveNativeSmoothL2Projection_graph s ψ Φ hΦ,
        ← positiveSmoothDiracSquare_shifted_sq]
      exact positiveDiracEnergyResolvent_sq_shifted_smooth s ρ a b ha hb _
    exact h.trans hr
  · exact (hK.2 (e₊ (positiveNativeSmoothL2Projection s Φ))).trans
      (mul_le_mul_of_nonneg_left (norm_positiveNativeSmoothL2Projection_le s Φ) hK.1.le)


end Positive

section Negative
private local instance negativeH3NormedAddCommGroup : NormedAddCommGroup W₋ := inferInstance
private local instance negativeH3SeminormedAddCommGroup : SeminormedAddCommGroup W₋ :=
  (negativeH3NormedAddCommGroup s ρ a b ha hb).toSeminormedAddCommGroup
private local instance negativeH3BoundedSMul : IsBoundedSMul ℂ W₋ :=
  @NormedSpace.toIsBoundedSMul ℂ W₋ _
    (negativeH3SeminormedAddCommGroup s ρ a b ha hb)
    (HermitianSectionH3.originalNormedSpace (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb)

/-- The actual negative H3 lift of full-spinor graph forcing recovers the projected input
and is bounded by the original full-spinor forcing norm. -/
theorem exists_negativeDiracEnergyResolventSqH3_graph_forcing_bound :
    ∃ K ≥ 0, ∀ (ψ Φ : s.SmoothSpinorL2),
    (∀ x,
      let L := fun σ y => rawBundleConnLap s.metric s.spinConnection σ y -
        s.spinCurvatureEndomorphism y (σ y)
      s.toSpinorSection Φ x = s.toSpinorSection ψ x -
        (2 : ℝ) • L (s.toSpinorSection ψ) x + L (L (s.toSpinorSection ψ)) x) →
    HermitianSectionH3.inclusion (F := Spin4.negativeSpinors) (V := V₋)
        I s.metric ρ a b ha hb
        (negativeDiracEnergyResolventSqH3 s ρ a b ha hb
          (e₋ (negativeNativeSmoothL2Projection s Φ))) =
      e₋ (negativeNativeSmoothL2Projection s ψ) ∧
    ‖negativeDiracEnergyResolventSqH3 s ρ a b ha hb
      (e₋ (negativeNativeSmoothL2Projection s Φ))‖ ≤
      K * ‖s.spinorL2Embedding Φ‖ := by
  let : NormedSpace ℂ W₋ := HermitianSectionH3.originalNormedSpace
    (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb
  let Q := negativeDiracEnergyResolventSqH3 s ρ a b ha hb
  refine Q.bound.elim ?_
  intro K hK
  refine ⟨K, hK.1.le, ?_⟩
  intro ψ Φ hΦ
  constructor
  · have h := DFunLike.congr_fun
      (negativeDiracEnergyResolventSqH3_inclusion s ρ a b ha hb)
      (e₋ (negativeNativeSmoothL2Projection s Φ))
    change HermitianSectionH3.inclusion (F := Spin4.negativeSpinors) (V := V₋)
        I s.metric ρ a b ha hb
        (negativeDiracEnergyResolventSqH3 s ρ a b ha hb
          (e₋ (negativeNativeSmoothL2Projection s Φ))) =
      (negativeDiracEnergyResolvent s ρ a b ha hb ^ 2)
        (e₋ (negativeNativeSmoothL2Projection s Φ)) at h
    have hr : (negativeDiracEnergyResolvent s ρ a b ha hb ^ 2)
        (e₋ (negativeNativeSmoothL2Projection s Φ)) =
        e₋ (negativeNativeSmoothL2Projection s ψ) := by
      rw [negativeNativeSmoothL2Projection_graph s ψ Φ hΦ,
        ← negativeSmoothDiracSquare_shifted_sq]
      exact negativeDiracEnergyResolvent_sq_shifted_smooth s ρ a b ha hb _
    exact h.trans hr
  · exact (hK.2 (e₋ (negativeNativeSmoothL2Projection s Φ))).trans
      (mul_le_mul_of_nonneg_left (norm_negativeNativeSmoothL2Projection_le s Φ) hK.1.le)

end Negative

end Smoothability.SpinSpinCCompatibility
