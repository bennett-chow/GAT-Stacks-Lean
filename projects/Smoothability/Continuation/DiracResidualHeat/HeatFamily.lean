import Continuation.DiracResidualHeat.ActualPositiveForcing
import Continuation.DiracResidualHeat.ActualNegativeForcing

/-! Original graph forcing gives continuous, uniformly bounded heat lifts in original H3. -/
noncomputable section
open Bundle Set IndexTheory.Index
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff NNReal Topology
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


private local instance positiveH3NormedAddCommGroup : NormedAddCommGroup W₊ := inferInstance
private local instance positiveH3SeminormedAddCommGroup : SeminormedAddCommGroup W₊ :=
  (positiveH3NormedAddCommGroup s ρ a b ha hb).toSeminormedAddCommGroup
private local instance positiveH3BoundedSMul : IsBoundedSMul ℂ W₊ :=
  @NormedSpace.toIsBoundedSMul ℂ W₊ _
    (positiveH3SeminormedAddCommGroup s ρ a b ha hb)
    (HermitianSectionH3.originalNormedSpace (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb)

private local instance negativeH3NormedAddCommGroup : NormedAddCommGroup W₋ := inferInstance
private local instance negativeH3SeminormedAddCommGroup : SeminormedAddCommGroup W₋ :=
  (negativeH3NormedAddCommGroup s ρ a b ha hb).toSeminormedAddCommGroup
private local instance negativeH3BoundedSMul : IsBoundedSMul ℂ W₋ :=
  @NormedSpace.toIsBoundedSMul ℂ W₋ _
    (negativeH3SeminormedAddCommGroup s ρ a b ha hb)
    (HermitianSectionH3.originalNormedSpace (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb)

variable {P : Type*} [TopologicalSpace P]

/-- Continuous original graph forcing gives continuous heat residual lifts in both original H3
spaces for every nonnegative heat time, with one bound independent of heat time and parameter. -/
theorem exists_continuous_chiralH3_heat_lifts_of_graph
    (ψ Φ : P → s.SmoothSpinorL2) (hΦ : Continuous Φ)
    (hgraph : ∀ p x,
      let L := fun σ y => rawBundleConnLap s.metric s.spinConnection σ y -
        s.spinCurvatureEndomorphism y (σ y)
      s.toSpinorSection (Φ p) x = s.toSpinorSection (ψ p) x -
        (2 : ℝ) • L (s.toSpinorSection (ψ p)) x + L (L (s.toSpinorSection (ψ p))) x) :
    ∃ uPos : ℝ≥0 × P → W₊, ∃ uNeg : ℝ≥0 × P → W₋,
      Continuous uPos ∧ Continuous uNeg ∧
      (∀ p,
        HermitianSectionH3.inclusion (F := Spin4.positiveSpinors) (V := V₊)
          I s.metric ρ a b ha hb (uPos p) =
          positiveDiracHeat s ρ a b ha hb p.1 (positiveNativeSmoothL2ToChiralL2 s (ψ p.2)) ∧
        HermitianSectionH3.inclusion (F := Spin4.negativeSpinors) (V := V₋)
          I s.metric ρ a b ha hb (uNeg p) =
          negativeDiracHeat s ρ a b ha hb p.1 (negativeNativeSmoothL2ToChiralL2 s (ψ p.2))) ∧
      (∀ (t : ℝ) (ht : 0 < t) (p : P),
        uPos (t.toNNReal, p) =
          positiveDiracHeatH3 s ρ a b ha hb t ht (positiveNativeSmoothL2ToChiralL2 s (ψ p)) ∧
        uNeg (t.toNNReal, p) =
          negativeDiracHeatH3 s ρ a b ha hb t ht (negativeNativeSmoothL2ToChiralL2 s (ψ p))) ∧
      ∃ K ≥ 0, ∀ p, ‖uPos p‖ + ‖uNeg p‖ ≤ K * ‖s.spinorL2Embedding (Φ p.2)‖ := by
  let uPos := fun p : ℝ≥0 × P => positiveDiracEnergyResolventSqH3 s ρ a b ha hb
    (positiveDiracHeat s ρ a b ha hb p.1 (positiveNativeSmoothL2ToChiralL2 s (Φ p.2)))
  let uNeg := fun p : ℝ≥0 × P => negativeDiracEnergyResolventSqH3 s ρ a b ha hb
    (negativeDiracHeat s ρ a b ha hb p.1 (negativeNativeSmoothL2ToChiralL2 s (Φ p.2)))
  have hc : Continuous (fun p : ℝ≥0 × P => (p.1, Φ p.2)) :=
    continuous_fst.prodMk (hΦ.comp continuous_snd)
  have hcp : Continuous uPos := by
    simpa only [uPos, Function.comp_def] using!
      (continuous_positiveDiracEnergyResolventSqH3_heat s ρ a b ha hb).comp hc
  have hcn : Continuous uNeg := by
    simpa only [uNeg, Function.comp_def] using!
      (continuous_negativeDiracEnergyResolventSqH3_heat s ρ a b ha hb).comp hc
  refine ⟨uPos, uNeg, hcp, hcn, ?_, ?_, ?_⟩
  · intro p
    exact ⟨positiveDiracEnergyResolventSqH3_heat_graph s ρ a b ha hb p.1
      (ψ p.2) (Φ p.2) (hgraph p.2),
      negativeDiracEnergyResolventSqH3_heat_graph s ρ a b ha hb p.1
      (ψ p.2) (Φ p.2) (hgraph p.2)⟩
  · intro t ht p
    exact ⟨(positiveDiracHeatH3_graph_forcing s ρ a b ha hb t ht
      (ψ p) (Φ p) (hgraph p)).symm,
      (negativeDiracHeatH3_graph_forcing s ρ a b ha hb t ht
      (ψ p) (Φ p) (hgraph p)).symm⟩
  · refine (exists_positiveDiracEnergyResolventSqH3_heat_bound s ρ a b ha hb).elim ?_
    intro Kpos hpos
    refine (exists_negativeDiracEnergyResolventSqH3_heat_bound s ρ a b ha hb).elim ?_
    intro Kneg hneg
    refine ⟨Kpos + Kneg, add_nonneg hpos.1 hneg.1, ?_⟩
    intro p
    exact (add_le_add (hpos.2 p.1 (Φ p.2)) (hneg.2 p.1 (Φ p.2))).trans_eq
      (add_mul Kpos Kneg ‖s.spinorL2Embedding (Φ p.2)‖).symm

end Smoothability.SpinSpinCCompatibility
