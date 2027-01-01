import Continuation.DiracResidualContinuity.ChiralContinuity
import Continuation.DiracHeatGenerator.ActualPositiveEvolution
import Continuation.DiracHeatH3.ActualPositiveHeat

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

private theorem positive_heat_continuous_comp {P : Type*} [TopologicalSpace P]
    (t : P → ℝ≥0) (f : P → L₊) (ht : Continuous t) (hf : Continuous f) :
    Continuous (fun p => positiveDiracHeat s ρ a b ha hb (t p) (f p)) := by
  simpa only [Function.comp_def] using!
    (positiveDiracHeat_continuous_uncurry s ρ a b ha hb).comp (ht.prodMk hf)

/-- Joint strong heat continuity transports actual full-spinor forcing into original H3,
including zero heat time. -/
theorem continuous_positiveDiracEnergyResolventSqH3_heat :
    Continuous (fun p : ℝ≥0 × s.SmoothSpinorL2 =>
      positiveDiracEnergyResolventSqH3 s ρ a b ha hb
        (positiveDiracHeat s ρ a b ha hb p.1 (positiveNativeSmoothL2ToChiralL2 s p.2))) := by
  let Q := positiveDiracEnergyResolventSqH3 s ρ a b ha hb
  have hp : Continuous (fun p : ℝ≥0 × s.SmoothSpinorL2 =>
      positiveNativeSmoothL2ToChiralL2 s p.2) :=
    (positiveNativeSmoothL2ToChiralL2 s).continuous.comp continuous_snd
  have hh := positive_heat_continuous_comp s ρ a b ha hb Prod.fst
    (fun p : ℝ≥0 × s.SmoothSpinorL2 => positiveNativeSmoothL2ToChiralL2 s p.2)
    continuous_fst hp
  exact Q.continuous.comp hh

/-- The original inclusion of the lifted heat forcing is heat of the original input projection.
The same identity holds at heat time zero. -/
theorem positiveDiracEnergyResolventSqH3_heat_graph (t : ℝ≥0)
    (ψ Φ : s.SmoothSpinorL2)
    (hgraph : ∀ x,
      let L := fun σ y => rawBundleConnLap s.metric s.spinConnection σ y -
        s.spinCurvatureEndomorphism y (σ y)
      s.toSpinorSection Φ x = s.toSpinorSection ψ x -
        (2 : ℝ) • L (s.toSpinorSection ψ) x + L (L (s.toSpinorSection ψ)) x) :
    HermitianSectionH3.inclusion (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb
      (positiveDiracEnergyResolventSqH3 s ρ a b ha hb
        (positiveDiracHeat s ρ a b ha hb t (positiveNativeSmoothL2ToChiralL2 s Φ))) =
      positiveDiracHeat s ρ a b ha hb t (positiveNativeSmoothL2ToChiralL2 s ψ) := by
  have hi := DFunLike.congr_fun
    (positiveDiracEnergyResolventSqH3_inclusion s ρ a b ha hb)
    (positiveDiracHeat s ρ a b ha hb t (positiveNativeSmoothL2ToChiralL2 s Φ))
  have hc := DFunLike.congr_fun
    ((positiveDiracHeat_commute_resolvent s ρ a b ha hb t).pow_left 2).eq
    (positiveNativeSmoothL2ToChiralL2 s Φ)
  have hg : (positiveDiracEnergyResolvent s ρ a b ha hb ^ 2)
      (positiveNativeSmoothL2ToChiralL2 s Φ) = positiveNativeSmoothL2ToChiralL2 s ψ := by
    rw [positiveNativeSmoothL2ToChiralL2_apply, positiveNativeSmoothL2ToChiralL2_apply,
      positiveNativeSmoothL2Projection_graph s ψ Φ hgraph,
      ← positiveSmoothDiracSquare_shifted_sq]
    exact positiveDiracEnergyResolvent_sq_shifted_smooth s ρ a b ha hb _
  exact hi.trans (hc.trans (congrArg (positiveDiracHeat s ρ a b ha hb t) hg))

/-- The actual original H3 heat lift of a graph-controlled input is the original squared
resolvent applied after heat to its genuine graph forcing. -/
theorem positiveDiracHeatH3_graph_forcing (t : ℝ) (ht : 0 < t)
    (ψ Φ : s.SmoothSpinorL2)
    (hgraph : ∀ x,
      let L := fun σ y => rawBundleConnLap s.metric s.spinConnection σ y -
        s.spinCurvatureEndomorphism y (σ y)
      s.toSpinorSection Φ x = s.toSpinorSection ψ x -
        (2 : ℝ) • L (s.toSpinorSection ψ) x + L (L (s.toSpinorSection ψ)) x) :
    positiveDiracHeatH3 s ρ a b ha hb t ht (positiveNativeSmoothL2ToChiralL2 s ψ) =
      positiveDiracEnergyResolventSqH3 s ρ a b ha hb
        (positiveDiracHeat s ρ a b ha hb t.toNNReal (positiveNativeSmoothL2ToChiralL2 s Φ)) := by
  apply positiveDonorH3Inclusion_injective s ρ a b ha hb
  exact (DFunLike.congr_fun (positiveDiracHeatH3_inclusion s ρ a b ha hb t ht)
    (positiveNativeSmoothL2ToChiralL2 s ψ)).trans
    (positiveDiracEnergyResolventSqH3_heat_graph s ρ a b ha hb t.toNNReal ψ Φ hgraph).symm

/-- Uniform H3 control of the actual heat-evolved forcing is independent of nonnegative
heat time, measured against the original full-spinor L2 norm. -/
theorem exists_positiveDiracEnergyResolventSqH3_heat_bound :
    ∃ K ≥ 0, ∀ (t : ℝ≥0) (Φ : s.SmoothSpinorL2),
      ‖positiveDiracEnergyResolventSqH3 s ρ a b ha hb
        (positiveDiracHeat s ρ a b ha hb t (positiveNativeSmoothL2ToChiralL2 s Φ))‖ ≤
        K * ‖s.spinorL2Embedding Φ‖ := by
  let : NormedSpace ℂ W₊ := HermitianSectionH3.originalNormedSpace
    (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb
  let Q := positiveDiracEnergyResolventSqH3 s ρ a b ha hb
  refine Q.bound.elim ?_
  intro K hK
  refine ⟨K, hK.1.le, ?_⟩
  intro t Φ
  have hh := (positiveDiracHeat s ρ a b ha hb t).le_of_opNorm_le
    (positiveDiracHeat_norm_le s ρ a b ha hb t) (positiveNativeSmoothL2ToChiralL2 s Φ)
  simp only [one_mul] at hh
  exact (hK.2 _).trans (mul_le_mul_of_nonneg_left
    (hh.trans (norm_positiveNativeSmoothL2Projection_le s Φ)) hK.1.le)

end Smoothability.SpinSpinCCompatibility
