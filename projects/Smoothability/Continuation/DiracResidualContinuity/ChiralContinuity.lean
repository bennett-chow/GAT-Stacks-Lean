import Continuation.DiracResidualH3.All

/-! Continuous actual chiral L2 projections and original H3 lifts of graph families. -/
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


omit [I.Boundaryless] in
/-- The original native smooth projection followed by the actual completed chiral L2 embedding,
with continuity proved from its original contraction estimate. -/
def positiveNativeSmoothL2ToChiralL2 : s.SmoothSpinorL2 →L[ℂ] L₊ :=
  ((e₊).toLinearMap.comp (positiveNativeSmoothL2Projection s)).mkContinuous 1 (by
    intro ψ
    change ‖e₊ (positiveNativeSmoothL2Projection s ψ)‖ ≤ 1 * ‖ψ‖
    simpa only [one_mul, LinearIsometry.norm_map] using
      norm_positiveNativeSmoothL2Projection_le s ψ)

omit [I.Boundaryless] in
/-- The continuous map retains the literal original projection and L2 embedding. -/
@[simp] theorem positiveNativeSmoothL2ToChiralL2_apply (ψ : s.SmoothSpinorL2) :
    positiveNativeSmoothL2ToChiralL2 s ψ = e₊ (positiveNativeSmoothL2Projection s ψ) := rfl

omit [I.Boundaryless] in
/-- The original native smooth projection followed by the actual completed chiral L2 embedding,
with continuity proved from its original contraction estimate. -/
def negativeNativeSmoothL2ToChiralL2 : s.SmoothSpinorL2 →L[ℂ] L₋ :=
  ((e₋).toLinearMap.comp (negativeNativeSmoothL2Projection s)).mkContinuous 1 (by
    intro ψ
    change ‖e₋ (negativeNativeSmoothL2Projection s ψ)‖ ≤ 1 * ‖ψ‖
    simpa only [one_mul, LinearIsometry.norm_map] using
      norm_negativeNativeSmoothL2Projection_le s ψ)

omit [I.Boundaryless] in
/-- The continuous map retains the literal original projection and L2 embedding. -/
@[simp] theorem negativeNativeSmoothL2ToChiralL2_apply (ψ : s.SmoothSpinorL2) :
    negativeNativeSmoothL2ToChiralL2 s ψ = e₋ (negativeNativeSmoothL2Projection s ψ) := rfl

variable {P : Type*} [TopologicalSpace P]

/-- Continuous original graph forcing produces continuous lifts into both original H3 spaces.
The original L2 inclusions recover the actual projections of the prescribed smooth input. -/
theorem exists_continuous_chiralH3_lifts_of_graph
    (ψ Φ : P → s.SmoothSpinorL2) (hΦ : Continuous Φ)
    (hgraph : ∀ p y,
      let L := fun σ z => rawBundleConnLap s.metric s.spinConnection σ z -
        s.spinCurvatureEndomorphism z (σ z)
      s.toSpinorSection (Φ p) y = s.toSpinorSection (ψ p) y -
        (2 : ℝ) • L (s.toSpinorSection (ψ p)) y + L (L (s.toSpinorSection (ψ p))) y) :
    ∃ uPos : P → W₊, ∃ uNeg : P → W₋,
      Continuous uPos ∧ Continuous uNeg ∧
      ∀ p,
        HermitianSectionH3.inclusion (F := Spin4.positiveSpinors) (V := V₊)
          I s.metric ρ a b ha hb (uPos p) = e₊ (positiveNativeSmoothL2Projection s (ψ p)) ∧
        HermitianSectionH3.inclusion (F := Spin4.negativeSpinors) (V := V₋)
          I s.metric ρ a b ha hb (uNeg p) = e₋ (negativeNativeSmoothL2Projection s (ψ p)) := by
  let Qpos := positiveDiracEnergyResolventSqH3 s ρ a b ha hb
  let Qneg := negativeDiracEnergyResolventSqH3 s ρ a b ha hb
  let uPos := fun p => Qpos (positiveNativeSmoothL2ToChiralL2 s (Φ p))
  let uNeg := fun p => Qneg (negativeNativeSmoothL2ToChiralL2 s (Φ p))
  refine ⟨uPos, uNeg,
    Qpos.continuous.comp ((positiveNativeSmoothL2ToChiralL2 s).continuous.comp hΦ),
    Qneg.continuous.comp ((negativeNativeSmoothL2ToChiralL2 s).continuous.comp hΦ), ?_⟩
  intro p
  have hp := (exists_positiveDiracEnergyResolventSqH3_graph_forcing_bound
    s ρ a b ha hb).choose_spec.2 (ψ p) (Φ p) (hgraph p)
  have hn := (exists_negativeDiracEnergyResolventSqH3_graph_forcing_bound
    s ρ a b ha hb).choose_spec.2 (ψ p) (Φ p) (hgraph p)
  exact ⟨hp.1, hn.1⟩

end Smoothability.SpinSpinCCompatibility
