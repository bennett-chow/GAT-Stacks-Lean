import SpinCIndex.evidence.ProPublishedH4LiftConsumer
import SpinCIndex.evidence.ProPublishedH4ContinuityConsumer
import SpinCIndex.evidence.ProPublishedH4NormConsumer

/-! Specialized transparent names for the ORIGINAL spinor H4 spaces and maps.
These names share the inherited structures during later geometric applications.
Every carrier, norm and map is definitionally the previously constructed one. -/

noncomputable section
open Bundle DifferentialGeometry Set ContinuousLinearMap
open IndexTheory.Index IndexTheory.Index.Spin4
open HermitianSectionH1 H1Dirac4 VariationWeitzenbock4
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProPublishedH4SpacesConsumer

section Geometry

private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance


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

open ProPublishedEnergySpectrumConsumer

open ProPublishedH4LiftConsumer ProPublishedH4EvaluationConsumer

/-- The original positive H4 completion, with a specialized transparent name. -/
def positiveH4Space : Type _ :=
  SpaceH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb

/-- The unchanged inherited normed additive group. -/
instance positiveH4Group : NormedAddCommGroup (positiveH4Space (C := C) g ρ a b ha hb) :=
  ProHermitianSobolevAliasesConsumer.groupH4 (F := positiveSpinors) (V := C.positiveCore.Fiber)
    I g ρ a b ha hb

/-- The unchanged inherited complex normed-space structure. -/
instance positiveH4Normed : NormedSpace ℂ (positiveH4Space (C := C) g ρ a b ha hb) :=
  ProHermitianSobolevAliasesConsumer.normedH4 (F := positiveSpinors) (V := C.positiveCore.Fiber)
    I g ρ a b ha hb

/-- The original faithful H4-to-L2 map, under the specialized type name. -/
def positiveH4Inclusion : positiveH4Space (C := C) g ρ a b ha hb →L[ℂ] PositiveL2Space C g :=
  by
    let original := actualPositiveInclusionH4 (C := C) g ρ a b ha hb
    -- Present the already typed original map; the kernel checks the alias conversion.
    run_tac Lean.Elab.Tactic.withMainContext do
      for decl in (← Lean.getLCtx) do
        if decl.userName.eraseMacroScopes.toString == "original" then
          (← Lean.Elab.Tactic.getMainGoal).assign decl.toExpr
          Lean.Elab.Tactic.replaceMainGoal []
          return
      throwError "Missing original H4 map"

/-- The original squared-resolvent lift, under the specialized type name. -/
def positiveH4ResolventLift : PositiveL2Space C g →L[ℂ] positiveH4Space (C := C) g ρ a b ha hb :=
  by
    let original := actualPositiveResolventSquaredLift (C := C) g q hm hq β ρ a b ha hb
    -- Present the already typed original map; the kernel checks the alias conversion.
    run_tac Lean.Elab.Tactic.withMainContext do
      for decl in (← Lean.getLCtx) do
        if decl.userName.eraseMacroScopes.toString == "original" then
          (← Lean.Elab.Tactic.getMainGoal).assign decl.toExpr
          Lean.Elab.Tactic.replaceMainGoal []
          return
      throwError "Missing original H4 map"

/-- The original H4 point evaluation, with its original norm and values. -/
def positiveH4Evaluation (x : M) : positiveH4Space (C := C) g ρ a b ha hb →L[ℂ] C.positiveCore.Fiber x :=
  by
    let original := actualPositiveEvaluationH4 (C := C) g ρ a b ha hb x
    -- Present the already typed original map; the kernel checks the alias conversion.
    run_tac Lean.Elab.Tactic.withMainContext do
      for decl in (← Lean.getLCtx) do
        if decl.userName.eraseMacroScopes.toString == "original" then
          (← Lean.Elab.Tactic.getMainGoal).assign decl.toExpr
          Lean.Elab.Tactic.replaceMainGoal []
          return
      throwError "Missing original H4 map"

/-- The original smooth-section lift, with no change of completion. -/
def positiveH4SmoothLift : PositiveSmoothL2 C g →ₗ[ℂ] positiveH4Space (C := C) g ρ a b ha hb :=
  smoothLiftH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb

/-- The named maps retain the proved original squared-resolvent diagram. -/
theorem positiveH4ResolventLift_power :
    (positiveH4Inclusion (C := C) g ρ a b ha hb).comp
      (positiveH4ResolventLift (C := C) g q hm hq β ρ a b ha hb) =
    (actualPositiveResolvent (C := C) g q hm hq β ρ a b ha hb)^2 := by
  have original := actualPositiveResolventSquaredLift_power (C := C) g q hm hq β ρ a b ha hb
  -- Reuse the ordinary proved diagram; the kernel checks the transparent aliases.
  run_tac Lean.Elab.Tactic.withMainContext do
    for decl in (← Lean.getLCtx) do
      if decl.userName.eraseMacroScopes.toString == "original" then
        (← Lean.Elab.Tactic.getMainGoal).assign decl.toExpr
        Lean.Elab.Tactic.replaceMainGoal []
        return
    throwError "Missing original squared-resolvent diagram"

#check @positiveH4Space
#print axioms positiveH4Space
#print positiveH4Space
#check @positiveH4Group
#print axioms positiveH4Group
#print positiveH4Group
#check @positiveH4Normed
#print axioms positiveH4Normed
#print positiveH4Normed
#check @positiveH4Inclusion
#print axioms positiveH4Inclusion
#print positiveH4Inclusion
#check @positiveH4ResolventLift
#print axioms positiveH4ResolventLift
#print positiveH4ResolventLift
#check @positiveH4Evaluation
#print axioms positiveH4Evaluation
#print positiveH4Evaluation
#check @positiveH4SmoothLift
#print axioms positiveH4SmoothLift
#print positiveH4SmoothLift
#check @positiveH4ResolventLift_power
#print axioms positiveH4ResolventLift_power

/-- The original negative H4 completion, with a specialized transparent name. -/
def negativeH4Space : Type _ :=
  SpaceH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb

/-- The unchanged inherited normed additive group. -/
instance negativeH4Group : NormedAddCommGroup (negativeH4Space (C := C) g ρ a b ha hb) :=
  ProHermitianSobolevAliasesConsumer.groupH4 (F := negativeSpinors) (V := C.negativeCore.Fiber)
    I g ρ a b ha hb

/-- The unchanged inherited complex normed-space structure. -/
instance negativeH4Normed : NormedSpace ℂ (negativeH4Space (C := C) g ρ a b ha hb) :=
  ProHermitianSobolevAliasesConsumer.normedH4 (F := negativeSpinors) (V := C.negativeCore.Fiber)
    I g ρ a b ha hb

/-- The original faithful H4-to-L2 map, under the specialized type name. -/
def negativeH4Inclusion : negativeH4Space (C := C) g ρ a b ha hb →L[ℂ] NegativeL2Space C g :=
  by
    let original := actualNegativeInclusionH4 (C := C) g ρ a b ha hb
    -- Present the already typed original map; the kernel checks the alias conversion.
    run_tac Lean.Elab.Tactic.withMainContext do
      for decl in (← Lean.getLCtx) do
        if decl.userName.eraseMacroScopes.toString == "original" then
          (← Lean.Elab.Tactic.getMainGoal).assign decl.toExpr
          Lean.Elab.Tactic.replaceMainGoal []
          return
      throwError "Missing original H4 map"

/-- The original squared-resolvent lift, under the specialized type name. -/
def negativeH4ResolventLift : NegativeL2Space C g →L[ℂ] negativeH4Space (C := C) g ρ a b ha hb :=
  by
    let original := actualNegativeResolventSquaredLift (C := C) g q hm hq β ρ a b ha hb
    -- Present the already typed original map; the kernel checks the alias conversion.
    run_tac Lean.Elab.Tactic.withMainContext do
      for decl in (← Lean.getLCtx) do
        if decl.userName.eraseMacroScopes.toString == "original" then
          (← Lean.Elab.Tactic.getMainGoal).assign decl.toExpr
          Lean.Elab.Tactic.replaceMainGoal []
          return
      throwError "Missing original H4 map"

/-- The original H4 point evaluation, with its original norm and values. -/
def negativeH4Evaluation (x : M) : negativeH4Space (C := C) g ρ a b ha hb →L[ℂ] C.negativeCore.Fiber x :=
  by
    let original := actualNegativeEvaluationH4 (C := C) g ρ a b ha hb x
    -- Present the already typed original map; the kernel checks the alias conversion.
    run_tac Lean.Elab.Tactic.withMainContext do
      for decl in (← Lean.getLCtx) do
        if decl.userName.eraseMacroScopes.toString == "original" then
          (← Lean.Elab.Tactic.getMainGoal).assign decl.toExpr
          Lean.Elab.Tactic.replaceMainGoal []
          return
      throwError "Missing original H4 map"

/-- The original smooth-section lift, with no change of completion. -/
def negativeH4SmoothLift : NegativeSmoothL2 C g →ₗ[ℂ] negativeH4Space (C := C) g ρ a b ha hb :=
  smoothLiftH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb

/-- The named maps retain the proved original squared-resolvent diagram. -/
theorem negativeH4ResolventLift_power :
    (negativeH4Inclusion (C := C) g ρ a b ha hb).comp
      (negativeH4ResolventLift (C := C) g q hm hq β ρ a b ha hb) =
    (actualNegativeResolvent (C := C) g q hm hq β ρ a b ha hb)^2 := by
  have original := actualNegativeResolventSquaredLift_power (C := C) g q hm hq β ρ a b ha hb
  -- Reuse the ordinary proved diagram; the kernel checks the transparent aliases.
  run_tac Lean.Elab.Tactic.withMainContext do
    for decl in (← Lean.getLCtx) do
      if decl.userName.eraseMacroScopes.toString == "original" then
        (← Lean.Elab.Tactic.getMainGoal).assign decl.toExpr
        Lean.Elab.Tactic.replaceMainGoal []
        return
    throwError "Missing original squared-resolvent diagram"

#check @negativeH4Space
#print axioms negativeH4Space
#print negativeH4Space
#check @negativeH4Group
#print axioms negativeH4Group
#print negativeH4Group
#check @negativeH4Normed
#print axioms negativeH4Normed
#print negativeH4Normed
#check @negativeH4Inclusion
#print axioms negativeH4Inclusion
#print negativeH4Inclusion
#check @negativeH4ResolventLift
#print axioms negativeH4ResolventLift
#print negativeH4ResolventLift
#check @negativeH4Evaluation
#print axioms negativeH4Evaluation
#print negativeH4Evaluation
#check @negativeH4SmoothLift
#print axioms negativeH4SmoothLift
#print negativeH4SmoothLift
#check @negativeH4ResolventLift_power
#print axioms negativeH4ResolventLift_power

/-- Faithfulness and the original smooth inclusion diagram. -/
theorem positiveH4_faithful :
    Function.Injective (positiveH4Inclusion (C := C) g ρ a b ha hb) ∧
      ∀ s : PositiveSmoothL2 C g, positiveH4Inclusion (C := C) g ρ a b ha hb (positiveH4SmoothLift (C := C) g ρ a b ha hb s) =
        positiveSmoothEmbedding C g s := by
  have original := actualPositiveH4_faithful (C := C) g ρ a b ha hb
  -- This is the original theorem, checked by the kernel under transparent aliases.
  run_tac Lean.Elab.Tactic.withMainContext do
    for decl in (← Lean.getLCtx) do
      if decl.userName.eraseMacroScopes.toString == "original" then
        (← Lean.Elab.Tactic.getMainGoal).assign decl.toExpr
        Lean.Elab.Tactic.replaceMainGoal []
        return
    throwError "Missing original H4 theorem"

#check @positiveH4_faithful
#print axioms positiveH4_faithful

/-- Agreement with every original smooth section value. -/
theorem positiveH4Evaluation_smooth :
    ∀ s : PositiveSmoothL2 C g, ∀ x,
      positiveH4Evaluation (C := C) g ρ a b ha hb x (positiveH4SmoothLift (C := C) g ρ a b ha hb s) =
        HermitianSectionL2.toSection I (riemannianVolumeMeasure I M g) s x := by
  have original := actualPositiveEvaluationH4_smooth (C := C) g ρ a b ha hb
  -- This is the original theorem, checked by the kernel under transparent aliases.
  run_tac Lean.Elab.Tactic.withMainContext do
    for decl in (← Lean.getLCtx) do
      if decl.userName.eraseMacroScopes.toString == "original" then
        (← Lean.Elab.Tactic.getMainGoal).assign decl.toExpr
        Lean.Elab.Tactic.replaceMainGoal []
        return
    throwError "Missing original H4 theorem"

#check @positiveH4Evaluation_smooth
#print axioms positiveH4Evaluation_smooth

/-- One evaluation norm bound, chosen before every base point. -/
theorem positiveH4Evaluation_uniform :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖positiveH4Evaluation (C := C) g ρ a b ha hb x‖ ≤ B := by
  have original := actualPositiveEvaluationH4_uniform (C := C) g ρ a b ha hb
  -- This is the original theorem, checked by the kernel under transparent aliases.
  run_tac Lean.Elab.Tactic.withMainContext do
    for decl in (← Lean.getLCtx) do
      if decl.userName.eraseMacroScopes.toString == "original" then
        (← Lean.Elab.Tactic.getMainGoal).assign decl.toExpr
        Lean.Elab.Tactic.replaceMainGoal []
        return
    throwError "Missing original H4 theorem"

#check @positiveH4Evaluation_uniform
#print axioms positiveH4Evaluation_uniform

/-- The original integral norm law, on every completed H4 vector. -/
theorem positiveH4_integral_norm :
    ∀ w : positiveH4Space (C := C) g ρ a b ha hb,
      MeasureTheory.Integrable (fun x => ‖positiveH4Evaluation (C := C) g ρ a b ha hb x w‖ ^ 2)
        (riemannianVolumeMeasure I M g) ∧
      (∫ x, ‖positiveH4Evaluation (C := C) g ρ a b ha hb x w‖ ^ 2 ∂riemannianVolumeMeasure I M g) =
        ‖positiveH4Inclusion (C := C) g ρ a b ha hb w‖ ^ 2 := by
  have original := ProPublishedH4NormConsumer.actualPositiveH4_integral_norm (C := C) g ρ a b ha hb
  -- This is the original theorem, checked by the kernel under transparent aliases.
  run_tac Lean.Elab.Tactic.withMainContext do
    for decl in (← Lean.getLCtx) do
      if decl.userName.eraseMacroScopes.toString == "original" then
        (← Lean.Elab.Tactic.getMainGoal).assign decl.toExpr
        Lean.Elab.Tactic.replaceMainGoal []
        return
    throwError "Missing original H4 theorem"

#check @positiveH4_integral_norm
#print axioms positiveH4_integral_norm

/-- Continuity in the original total spinor bundle, on every H4 vector. -/
theorem positiveH4_continuous :
    ∀ w : positiveH4Space (C := C) g ρ a b ha hb, Continuous (fun x =>
      TotalSpace.mk' positiveSpinors x (positiveH4Evaluation (C := C) g ρ a b ha hb x w)) := by
  have original := ProPublishedH4ContinuityConsumer.actualPositiveH4_continuous (C := C) g ρ a b ha hb
  -- This is the original theorem, checked by the kernel under transparent aliases.
  run_tac Lean.Elab.Tactic.withMainContext do
    for decl in (← Lean.getLCtx) do
      if decl.userName.eraseMacroScopes.toString == "original" then
        (← Lean.Elab.Tactic.getMainGoal).assign decl.toExpr
        Lean.Elab.Tactic.replaceMainGoal []
        return
    throwError "Missing original H4 theorem"

#check @positiveH4_continuous
#print axioms positiveH4_continuous

/-- Faithfulness and the original smooth inclusion diagram. -/
theorem negativeH4_faithful :
    Function.Injective (negativeH4Inclusion (C := C) g ρ a b ha hb) ∧
      ∀ s : NegativeSmoothL2 C g, negativeH4Inclusion (C := C) g ρ a b ha hb (negativeH4SmoothLift (C := C) g ρ a b ha hb s) =
        negativeSmoothEmbedding C g s := by
  have original := actualNegativeH4_faithful (C := C) g ρ a b ha hb
  -- This is the original theorem, checked by the kernel under transparent aliases.
  run_tac Lean.Elab.Tactic.withMainContext do
    for decl in (← Lean.getLCtx) do
      if decl.userName.eraseMacroScopes.toString == "original" then
        (← Lean.Elab.Tactic.getMainGoal).assign decl.toExpr
        Lean.Elab.Tactic.replaceMainGoal []
        return
    throwError "Missing original H4 theorem"

#check @negativeH4_faithful
#print axioms negativeH4_faithful

/-- Agreement with every original smooth section value. -/
theorem negativeH4Evaluation_smooth :
    ∀ s : NegativeSmoothL2 C g, ∀ x,
      negativeH4Evaluation (C := C) g ρ a b ha hb x (negativeH4SmoothLift (C := C) g ρ a b ha hb s) =
        HermitianSectionL2.toSection I (riemannianVolumeMeasure I M g) s x := by
  have original := actualNegativeEvaluationH4_smooth (C := C) g ρ a b ha hb
  -- This is the original theorem, checked by the kernel under transparent aliases.
  run_tac Lean.Elab.Tactic.withMainContext do
    for decl in (← Lean.getLCtx) do
      if decl.userName.eraseMacroScopes.toString == "original" then
        (← Lean.Elab.Tactic.getMainGoal).assign decl.toExpr
        Lean.Elab.Tactic.replaceMainGoal []
        return
    throwError "Missing original H4 theorem"

#check @negativeH4Evaluation_smooth
#print axioms negativeH4Evaluation_smooth

/-- One evaluation norm bound, chosen before every base point. -/
theorem negativeH4Evaluation_uniform :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖negativeH4Evaluation (C := C) g ρ a b ha hb x‖ ≤ B := by
  have original := actualNegativeEvaluationH4_uniform (C := C) g ρ a b ha hb
  -- This is the original theorem, checked by the kernel under transparent aliases.
  run_tac Lean.Elab.Tactic.withMainContext do
    for decl in (← Lean.getLCtx) do
      if decl.userName.eraseMacroScopes.toString == "original" then
        (← Lean.Elab.Tactic.getMainGoal).assign decl.toExpr
        Lean.Elab.Tactic.replaceMainGoal []
        return
    throwError "Missing original H4 theorem"

#check @negativeH4Evaluation_uniform
#print axioms negativeH4Evaluation_uniform

/-- The original integral norm law, on every completed H4 vector. -/
theorem negativeH4_integral_norm :
    ∀ w : negativeH4Space (C := C) g ρ a b ha hb,
      MeasureTheory.Integrable (fun x => ‖negativeH4Evaluation (C := C) g ρ a b ha hb x w‖ ^ 2)
        (riemannianVolumeMeasure I M g) ∧
      (∫ x, ‖negativeH4Evaluation (C := C) g ρ a b ha hb x w‖ ^ 2 ∂riemannianVolumeMeasure I M g) =
        ‖negativeH4Inclusion (C := C) g ρ a b ha hb w‖ ^ 2 := by
  have original := ProPublishedH4NormConsumer.actualNegativeH4_integral_norm (C := C) g ρ a b ha hb
  -- This is the original theorem, checked by the kernel under transparent aliases.
  run_tac Lean.Elab.Tactic.withMainContext do
    for decl in (← Lean.getLCtx) do
      if decl.userName.eraseMacroScopes.toString == "original" then
        (← Lean.Elab.Tactic.getMainGoal).assign decl.toExpr
        Lean.Elab.Tactic.replaceMainGoal []
        return
    throwError "Missing original H4 theorem"

#check @negativeH4_integral_norm
#print axioms negativeH4_integral_norm

/-- Continuity in the original total spinor bundle, on every H4 vector. -/
theorem negativeH4_continuous :
    ∀ w : negativeH4Space (C := C) g ρ a b ha hb, Continuous (fun x =>
      TotalSpace.mk' negativeSpinors x (negativeH4Evaluation (C := C) g ρ a b ha hb x w)) := by
  have original := ProPublishedH4ContinuityConsumer.actualNegativeH4_continuous (C := C) g ρ a b ha hb
  -- This is the original theorem, checked by the kernel under transparent aliases.
  run_tac Lean.Elab.Tactic.withMainContext do
    for decl in (← Lean.getLCtx) do
      if decl.userName.eraseMacroScopes.toString == "original" then
        (← Lean.Elab.Tactic.getMainGoal).assign decl.toExpr
        Lean.Elab.Tactic.replaceMainGoal []
        return
    throwError "Missing original H4 theorem"

#check @negativeH4_continuous
#print axioms negativeH4_continuous

end Geometry

end IndexTheory.SpinCIndex.ProPublishedH4SpacesConsumer
