import SpinCIndex.evidence.ProPublishedH4LiftConsumer

/-! Actual bounded H4 lifts of the resolvent square and the same heat.
Choice selects the unique lift already proved to exist, so no additional
regularity or compatibility hypothesis is imposed. -/

noncomputable section
open Bundle DifferentialGeometry Set ContinuousLinearMap
open IndexTheory.Index IndexTheory.Index.Spin4
open HermitianSectionH1 H1Dirac4 VariationWeitzenbock4
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProPublishedH4HeatLiftConsumer

section Geometry

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ k, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q k y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet k))
  (β : SmoothRealOneForm (I := I) (M := M))
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ k, tsupport (ρ k) ⊆ (chartAt H (a k)).source)
  (hb : ∀ k, tsupport (ρ k) ⊆ C.baseSet (C.indexAt (b k)))

private local instance cached6 : MeasurableSpace M := borel M
private local instance cached7 : BorelSpace M := ⟨rfl⟩

open IndexTheory.SpinCIndex.ProPublishedH1CoreConsumer
open IndexTheory.SpinCIndex.ProPeetreEnergyConsumer

open IndexTheory.SpinCIndex.ProPublishedH1HeatConsumer
open WeakDirac4

open IndexTheory.SpinCIndex.ProPublishedH1ResolventConsumer

open ProHermitianSobolevAliasesConsumer
open ProPublishedEnergySpacesConsumer

open ProPublishedSobolevResolventConsumer
open DifferentialGeometry.Integral.Measure

private local instance : MeasureTheory.IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

open ProPublishedEnergySpectrumConsumer ProPublishedH4LiftConsumer

section Positive
local notation "inc" => positiveInclusion g ρ a b ha hb
local notation "D" => positiveDirac g q hm hq β ρ a b ha hb
local notation "hc" => positiveCoercive g q hm hq β ρ a b ha hb

/-- Positive-time H4 representative of the original positive L2 heat. -/
def actualPositiveH4Heat (t : ℝ) (ht : 0 < t) :=
  resolventHeatLift (Q := actualPositiveResolventSquaredLift (C := C) g q hm hq β ρ a b ha hb)
    (actualPositiveEigenbasis (C := C) g q hm hq β ρ a b ha hb)
    (energyEigenrate inc D hc) (actualPositiveEigenrate_nonneg (C := C) g q hm hq β ρ a b ha hb)
    2 t ht

/-- The H4 heat has exactly the original L2 image at every positive time. -/
theorem actualPositiveH4Heat_inclusion (t : ℝ) (ht : 0 < t) (u : PositiveL2Space C g) :
    actualPositiveInclusionH4 (C := C) g ρ a b ha hb
      (actualPositiveH4Heat (C := C) g q hm hq β ρ a b ha hb t ht u) =
    actualPositiveHeat (C := C) g q hm hq β ρ a b ha hb t.toNNReal u := by
  have h := resolventHeatLift_inclusion
    (J := actualPositiveInclusionH4 (C := C) g ρ a b ha hb)
    (Q := actualPositiveResolventSquaredLift (C := C) g q hm hq β ρ a b ha hb)
    (actualPositiveEigenbasis (C := C) g q hm hq β ρ a b ha hb) (energyEigenrate inc D hc)
    (actualPositiveEigenrate_nonneg (C := C) g q hm hq β ρ a b ha hb) (actualPositiveResolvent (C := C) g q hm hq β ρ a b ha hb)
    (actualPositiveEigenbasis_resolvent (C := C) g q hm hq β ρ a b ha hb)
    2
    (actualPositiveResolventSquaredLift_power (C := C) g q hm hq β ρ a b ha hb) t ht u
  -- The kernel checks the definitional identification with the original heat.
  run_tac Lean.Elab.Tactic.withMainContext do
    for decl in (← Lean.getLCtx) do
      if decl.userName.eraseMacroScopes.toString == "h" then
        (← Lean.Elab.Tactic.getMainGoal).assign decl.toExpr
        Lean.Elab.Tactic.replaceMainGoal []
        return
    throwError "Missing proved inclusion identity"

#check @actualPositiveH4Heat
#print axioms actualPositiveH4Heat
#print actualPositiveH4Heat
#check @actualPositiveH4Heat_inclusion
#print axioms actualPositiveH4Heat_inclusion
end Positive

section Negative
local notation "inc" => negativeInclusion g ρ a b ha hb
local notation "D" => negativeDirac g q hm hq β ρ a b ha hb
local notation "hc" => negativeCoercive g q hm hq β ρ a b ha hb

/-- Positive-time H4 representative of the original negative L2 heat. -/
def actualNegativeH4Heat (t : ℝ) (ht : 0 < t) :=
  resolventHeatLift (Q := actualNegativeResolventSquaredLift (C := C) g q hm hq β ρ a b ha hb)
    (actualNegativeEigenbasis (C := C) g q hm hq β ρ a b ha hb)
    (energyEigenrate inc D hc) (actualNegativeEigenrate_nonneg (C := C) g q hm hq β ρ a b ha hb)
    2 t ht

/-- The H4 heat has exactly the original L2 image at every positive time. -/
theorem actualNegativeH4Heat_inclusion (t : ℝ) (ht : 0 < t) (u : NegativeL2Space C g) :
    actualNegativeInclusionH4 (C := C) g ρ a b ha hb
      (actualNegativeH4Heat (C := C) g q hm hq β ρ a b ha hb t ht u) =
    actualNegativeHeat (C := C) g q hm hq β ρ a b ha hb t.toNNReal u := by
  have h := resolventHeatLift_inclusion
    (J := actualNegativeInclusionH4 (C := C) g ρ a b ha hb)
    (Q := actualNegativeResolventSquaredLift (C := C) g q hm hq β ρ a b ha hb)
    (actualNegativeEigenbasis (C := C) g q hm hq β ρ a b ha hb) (energyEigenrate inc D hc)
    (actualNegativeEigenrate_nonneg (C := C) g q hm hq β ρ a b ha hb) (actualNegativeResolvent (C := C) g q hm hq β ρ a b ha hb)
    (actualNegativeEigenbasis_resolvent (C := C) g q hm hq β ρ a b ha hb)
    2
    (actualNegativeResolventSquaredLift_power (C := C) g q hm hq β ρ a b ha hb) t ht u
  -- The kernel checks the definitional identification with the original heat.
  run_tac Lean.Elab.Tactic.withMainContext do
    for decl in (← Lean.getLCtx) do
      if decl.userName.eraseMacroScopes.toString == "h" then
        (← Lean.Elab.Tactic.getMainGoal).assign decl.toExpr
        Lean.Elab.Tactic.replaceMainGoal []
        return
    throwError "Missing proved inclusion identity"

#check @actualNegativeH4Heat
#print axioms actualNegativeH4Heat
#print actualNegativeH4Heat
#check @actualNegativeH4Heat_inclusion
#print axioms actualNegativeH4Heat_inclusion
end Negative

end Geometry

end IndexTheory.SpinCIndex.ProPublishedH4HeatLiftConsumer
