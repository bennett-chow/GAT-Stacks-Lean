import SpinCIndex.evidence.ProPublishedEnergySpectrumConsumer
import SpinCIndex.evidence.ProPublishedH4NormConsumer
import SpinCIndex.evidence.ProHermitianH4KernelConsumer
import SpinCIndex.evidence.ProPublishedH4HeatLiftConsumer

/-! Finite-regularity kernels of both actual chiral spin-c energy heat families.
All fibers, volume, H4 representatives, inclusions, Dirac maps and connections
are the original ones. No joint smoothness or local asymptotics is asserted. -/

noncomputable section
open Bundle DifferentialGeometry Set ContinuousLinearMap
open IndexTheory.Index IndexTheory.Index.Spin4
open HermitianSectionH1 H1Dirac4 VariationWeitzenbock4
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProPublishedFiniteKernelConsumer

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

open ProPublishedSobolevResolventConsumer ProPublishedEnergySpectrumConsumer
open ProPublishedH4EvaluationConsumer ProPublishedH4NormConsumer
open DifferentialGeometry.Integral.Measure

private local instance : MeasureTheory.IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

open ProHermitianH4KernelConsumer ProPublishedH4LiftConsumer ProPublishedH4HeatLiftConsumer

section Positive

private local instance : NormedAddCommGroup
    (SpaceH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha (positiveBundleSupport ρ b hb)) :=
  ProHermitianSobolevAliasesConsumer.groupH4 (F := positiveSpinors) (V := C.positiveCore.Fiber)
    I g ρ a b ha (positiveBundleSupport ρ b hb)
private local instance : NormedSpace ℂ
    (SpaceH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha (positiveBundleSupport ρ b hb)) :=
  ProHermitianSobolevAliasesConsumer.normedH4 (F := positiveSpinors) (V := C.positiveCore.Fiber)
    I g ρ a b ha (positiveBundleSupport ρ b hb)
private local instance : Module ℂ
    (SpaceH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha (positiveBundleSupport ρ b hb)) :=
  (ProHermitianSobolevAliasesConsumer.normedH4 (F := positiveSpinors) (V := C.positiveCore.Fiber)
    I g ρ a b ha (positiveBundleSupport ρ b hb)).toModule
private local instance : ∀ x, FiniteDimensional ℂ (C.positiveCore.Fiber x) :=
  fun x => VectorBundle.finiteDimensional ℂ positiveSpinors C.positiveCore.Fiber x
private local instance : ∀ x, CompleteSpace (C.positiveCore.Fiber x) :=
  fun x => FiniteDimensional.complete ℂ (C.positiveCore.Fiber x)

local notation "inc" => positiveInclusion g ρ a b ha hb
local notation "D" => positiveDirac g q hm hq β ρ a b ha hb
local notation "hc" => positiveCoercive g q hm hq β ρ a b ha hb

/-- The original positive completed H4 mode. -/
def actualPositiveCompletedMode (j : EnergyEigenmode inc D hc) (x : M) : C.positiveCore.Fiber x :=
  actualPositiveEvaluationH4 (C := C) g ρ a b ha hb x
    (actualPositiveResolventSquaredLift (C := C) g q hm hq β ρ a b ha hb
      (((((energyEigenrate inc D hc j + 1) ^ 2 : ℝ)) : ℂ) •
        actualPositiveEigenbasis (C := C) g q hm hq β ρ a b ha hb j))

/-- The same original completed modes define the actual two-fiber series. -/
def actualPositiveFiniteKernel (t : ℝ) (x y : M) : C.positiveCore.Fiber y →L[ℂ] C.positiveCore.Fiber x :=
  spectralSectionKernel (actualPositiveCompletedMode (C := C) g q hm hq β ρ a b ha hb)
    (energyEigenrate inc D hc) t x y

/-- Absolute operator-norm convergence of the same actual kernel series. -/
theorem actualPositiveFiniteKernel_converges (t : ℝ) (ht : 0 < t) (x y : M) :
    Summable (fun j : EnergyEigenmode inc D hc =>
      ‖Real.exp (-t * energyEigenrate inc D hc j) • InnerProductSpace.rankOne ℂ
        (actualPositiveCompletedMode (C := C) g q hm hq β ρ a b ha hb j x) (actualPositiveCompletedMode (C := C) g q hm hq β ρ a b ha hb j y)‖) ∧
    HasSum (fun j : EnergyEigenmode inc D hc =>
      Real.exp (-t * energyEigenrate inc D hc j) • InnerProductSpace.rankOne ℂ
        (actualPositiveCompletedMode (C := C) g q hm hq β ρ a b ha hb j x) (actualPositiveCompletedMode (C := C) g q hm hq β ρ a b ha hb j y)) (actualPositiveFiniteKernel (C := C) g q hm hq β ρ a b ha hb t x y) := by
  have general := hermitianH4Kernel_converges (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha (positiveBundleSupport ρ b hb) (by simp)
    (actualPositiveEigenbasis (C := C) g q hm hq β ρ a b ha hb) (energyEigenrate inc D hc)
    (actualPositiveEigenrate_nonneg (C := C) g q hm hq β ρ a b ha hb)
    (actualPositiveResolvent (C := C) g q hm hq β ρ a b ha hb)
    (actualPositiveEigenbasis_resolvent (C := C) g q hm hq β ρ a b ha hb)
  let Q := actualPositiveResolventSquaredLift (C := C) g q hm hq β ρ a b ha hb
  have hQ := actualPositiveResolventSquaredLift_diagram (C := C) g q hm hq β ρ a b ha hb
  have hdim : ∀ x, Module.finrank ℂ (C.positiveCore.Fiber x) ≤ 2 :=
    fun x => (C.positiveFiber_finrank x).le
  -- Form the displayed ordinary application; Lean's kernel checks every conversion.
  run_tac Lean.Elab.Tactic.withMainContext do
    let ctx ← Lean.getLCtx
    let findLocal (name : String) : Lean.MetaM Lean.Expr := do
      for decl in ctx do
        if decl.userName.eraseMacroScopes.toString == name then return decl.toExpr
      throwError "Missing local term {name}"
    let proof := Lean.mkAppN (← findLocal "general")
      #[(← findLocal "Q"), (← findLocal "hQ"), Lean.mkNatLit 2, (← findLocal "hdim"), (← findLocal "t"), (← findLocal "ht"), (← findLocal "x"), (← findLocal "y")]
    (← Lean.Elab.Tactic.getMainGoal).assign proof
    Lean.Elab.Tactic.replaceMainGoal []
/-- Integrability and the exact real part of the complex diagonal trace integral. -/
theorem actualPositiveFiniteKernel_trace (t : ℝ) (ht : 0 < t) :
    MeasureTheory.Integrable (fun x => (LinearMap.trace ℂ (C.positiveCore.Fiber x)
      (actualPositiveFiniteKernel (C := C) g q hm hq β ρ a b ha hb t x x).toLinearMap).re) (riemannianVolumeMeasure I M g) ∧
    (∫ x, (LinearMap.trace ℂ (C.positiveCore.Fiber x)
      (actualPositiveFiniteKernel (C := C) g q hm hq β ρ a b ha hb t x x).toLinearMap).re ∂riemannianVolumeMeasure I M g) =
      ∑' j : EnergyEigenmode inc D hc, Real.exp (-t * energyEigenrate inc D hc j) := by
  have general := hermitianH4Kernel_trace (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha (positiveBundleSupport ρ b hb) (by simp)
    (actualPositiveEigenbasis (C := C) g q hm hq β ρ a b ha hb) (energyEigenrate inc D hc)
    (actualPositiveEigenrate_nonneg (C := C) g q hm hq β ρ a b ha hb)
    (actualPositiveResolvent (C := C) g q hm hq β ρ a b ha hb)
    (actualPositiveEigenbasis_resolvent (C := C) g q hm hq β ρ a b ha hb)
  let Q := actualPositiveResolventSquaredLift (C := C) g q hm hq β ρ a b ha hb
  have hQ := actualPositiveResolventSquaredLift_diagram (C := C) g q hm hq β ρ a b ha hb
  have hdim : ∀ x, Module.finrank ℂ (C.positiveCore.Fiber x) ≤ 2 :=
    fun x => (C.positiveFiber_finrank x).le
  -- Form the displayed ordinary application; Lean's kernel checks every conversion.
  run_tac Lean.Elab.Tactic.withMainContext do
    let ctx ← Lean.getLCtx
    let findLocal (name : String) : Lean.MetaM Lean.Expr := do
      for decl in ctx do
        if decl.userName.eraseMacroScopes.toString == name then return decl.toExpr
      throwError "Missing local term {name}"
    let proof := Lean.mkAppN (← findLocal "general")
      #[(← findLocal "Q"), (← findLocal "hQ"), Lean.mkNatLit 2, (← findLocal "hdim"), (← findLocal "t"), (← findLocal "ht")]
    (← Lean.Elab.Tactic.getMainGoal).assign proof
    Lean.Elab.Tactic.replaceMainGoal []
/-- The same kernel acts as the actual H4 heat on every original H4 input. -/
theorem actualPositiveFiniteKernel_action (t : ℝ) (ht : 0 < t)
    (w : SpaceH4 (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha (positiveBundleSupport ρ b hb)) (x : M) :
    MeasureTheory.Integrable (fun y => actualPositiveFiniteKernel (C := C) g q hm hq β ρ a b ha hb t x y
      (actualPositiveEvaluationH4 (C := C) g ρ a b ha hb y w)) (riemannianVolumeMeasure I M g) ∧
    actualPositiveEvaluationH4 (C := C) g ρ a b ha hb x
      (actualPositiveH4Heat (C := C) g q hm hq β ρ a b ha hb t ht
        (actualPositiveInclusionH4 (C := C) g ρ a b ha hb w)) =
      ∫ y, actualPositiveFiniteKernel (C := C) g q hm hq β ρ a b ha hb t x y
        (actualPositiveEvaluationH4 (C := C) g ρ a b ha hb y w) ∂riemannianVolumeMeasure I M g := by
  have general := hermitianH4Kernel_action (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha (positiveBundleSupport ρ b hb) (by simp)
    (actualPositiveEigenbasis (C := C) g q hm hq β ρ a b ha hb) (energyEigenrate inc D hc)
    (actualPositiveEigenrate_nonneg (C := C) g q hm hq β ρ a b ha hb)
    (actualPositiveResolvent (C := C) g q hm hq β ρ a b ha hb)
    (actualPositiveEigenbasis_resolvent (C := C) g q hm hq β ρ a b ha hb)
  let Q := actualPositiveResolventSquaredLift (C := C) g q hm hq β ρ a b ha hb
  have hQ := actualPositiveResolventSquaredLift_diagram (C := C) g q hm hq β ρ a b ha hb
  have hdim : ∀ x, Module.finrank ℂ (C.positiveCore.Fiber x) ≤ 2 :=
    fun x => (C.positiveFiber_finrank x).le
  -- Form the displayed ordinary application; Lean's kernel checks every conversion.
  run_tac Lean.Elab.Tactic.withMainContext do
    let ctx ← Lean.getLCtx
    let findLocal (name : String) : Lean.MetaM Lean.Expr := do
      for decl in ctx do
        if decl.userName.eraseMacroScopes.toString == name then return decl.toExpr
      throwError "Missing local term {name}"
    let proof := Lean.mkAppN (← findLocal "general")
      #[(← findLocal "Q"), (← findLocal "hQ"), Lean.mkNatLit 2, (← findLocal "hdim"), (← findLocal "t"), (← findLocal "ht"), (← findLocal "w"), (← findLocal "x")]
    (← Lean.Elab.Tactic.getMainGoal).assign proof
    Lean.Elab.Tactic.replaceMainGoal []
#check @actualPositiveCompletedMode
#print axioms actualPositiveCompletedMode
#print actualPositiveCompletedMode
#check @actualPositiveFiniteKernel
#print axioms actualPositiveFiniteKernel
#print actualPositiveFiniteKernel
#check @actualPositiveFiniteKernel_converges
#print axioms actualPositiveFiniteKernel_converges
#check @actualPositiveFiniteKernel_trace
#print axioms actualPositiveFiniteKernel_trace
#check @actualPositiveFiniteKernel_action
#print axioms actualPositiveFiniteKernel_action

end Positive

section Negative

private local instance : NormedAddCommGroup
    (SpaceH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha (negativeBundleSupport ρ b hb)) :=
  ProHermitianSobolevAliasesConsumer.groupH4 (F := negativeSpinors) (V := C.negativeCore.Fiber)
    I g ρ a b ha (negativeBundleSupport ρ b hb)
private local instance : NormedSpace ℂ
    (SpaceH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha (negativeBundleSupport ρ b hb)) :=
  ProHermitianSobolevAliasesConsumer.normedH4 (F := negativeSpinors) (V := C.negativeCore.Fiber)
    I g ρ a b ha (negativeBundleSupport ρ b hb)
private local instance : Module ℂ
    (SpaceH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha (negativeBundleSupport ρ b hb)) :=
  (ProHermitianSobolevAliasesConsumer.normedH4 (F := negativeSpinors) (V := C.negativeCore.Fiber)
    I g ρ a b ha (negativeBundleSupport ρ b hb)).toModule
private local instance : ∀ x, FiniteDimensional ℂ (C.negativeCore.Fiber x) :=
  fun x => VectorBundle.finiteDimensional ℂ negativeSpinors C.negativeCore.Fiber x
private local instance : ∀ x, CompleteSpace (C.negativeCore.Fiber x) :=
  fun x => FiniteDimensional.complete ℂ (C.negativeCore.Fiber x)

local notation "inc" => negativeInclusion g ρ a b ha hb
local notation "D" => negativeDirac g q hm hq β ρ a b ha hb
local notation "hc" => negativeCoercive g q hm hq β ρ a b ha hb

/-- The original negative completed H4 mode. -/
def actualNegativeCompletedMode (j : EnergyEigenmode inc D hc) (x : M) : C.negativeCore.Fiber x :=
  actualNegativeEvaluationH4 (C := C) g ρ a b ha hb x
    (actualNegativeResolventSquaredLift (C := C) g q hm hq β ρ a b ha hb
      (((((energyEigenrate inc D hc j + 1) ^ 2 : ℝ)) : ℂ) •
        actualNegativeEigenbasis (C := C) g q hm hq β ρ a b ha hb j))

/-- The same original completed modes define the actual two-fiber series. -/
def actualNegativeFiniteKernel (t : ℝ) (x y : M) : C.negativeCore.Fiber y →L[ℂ] C.negativeCore.Fiber x :=
  spectralSectionKernel (actualNegativeCompletedMode (C := C) g q hm hq β ρ a b ha hb)
    (energyEigenrate inc D hc) t x y

/-- Absolute operator-norm convergence of the same actual kernel series. -/
theorem actualNegativeFiniteKernel_converges (t : ℝ) (ht : 0 < t) (x y : M) :
    Summable (fun j : EnergyEigenmode inc D hc =>
      ‖Real.exp (-t * energyEigenrate inc D hc j) • InnerProductSpace.rankOne ℂ
        (actualNegativeCompletedMode (C := C) g q hm hq β ρ a b ha hb j x) (actualNegativeCompletedMode (C := C) g q hm hq β ρ a b ha hb j y)‖) ∧
    HasSum (fun j : EnergyEigenmode inc D hc =>
      Real.exp (-t * energyEigenrate inc D hc j) • InnerProductSpace.rankOne ℂ
        (actualNegativeCompletedMode (C := C) g q hm hq β ρ a b ha hb j x) (actualNegativeCompletedMode (C := C) g q hm hq β ρ a b ha hb j y)) (actualNegativeFiniteKernel (C := C) g q hm hq β ρ a b ha hb t x y) := by
  have general := hermitianH4Kernel_converges (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha (negativeBundleSupport ρ b hb) (by simp)
    (actualNegativeEigenbasis (C := C) g q hm hq β ρ a b ha hb) (energyEigenrate inc D hc)
    (actualNegativeEigenrate_nonneg (C := C) g q hm hq β ρ a b ha hb)
    (actualNegativeResolvent (C := C) g q hm hq β ρ a b ha hb)
    (actualNegativeEigenbasis_resolvent (C := C) g q hm hq β ρ a b ha hb)
  let Q := actualNegativeResolventSquaredLift (C := C) g q hm hq β ρ a b ha hb
  have hQ := actualNegativeResolventSquaredLift_diagram (C := C) g q hm hq β ρ a b ha hb
  have hdim : ∀ x, Module.finrank ℂ (C.negativeCore.Fiber x) ≤ 2 :=
    fun x => (C.negativeFiber_finrank x).le
  -- Form the displayed ordinary application; Lean's kernel checks every conversion.
  run_tac Lean.Elab.Tactic.withMainContext do
    let ctx ← Lean.getLCtx
    let findLocal (name : String) : Lean.MetaM Lean.Expr := do
      for decl in ctx do
        if decl.userName.eraseMacroScopes.toString == name then return decl.toExpr
      throwError "Missing local term {name}"
    let proof := Lean.mkAppN (← findLocal "general")
      #[(← findLocal "Q"), (← findLocal "hQ"), Lean.mkNatLit 2, (← findLocal "hdim"), (← findLocal "t"), (← findLocal "ht"), (← findLocal "x"), (← findLocal "y")]
    (← Lean.Elab.Tactic.getMainGoal).assign proof
    Lean.Elab.Tactic.replaceMainGoal []
/-- Integrability and the exact real part of the complex diagonal trace integral. -/
theorem actualNegativeFiniteKernel_trace (t : ℝ) (ht : 0 < t) :
    MeasureTheory.Integrable (fun x => (LinearMap.trace ℂ (C.negativeCore.Fiber x)
      (actualNegativeFiniteKernel (C := C) g q hm hq β ρ a b ha hb t x x).toLinearMap).re) (riemannianVolumeMeasure I M g) ∧
    (∫ x, (LinearMap.trace ℂ (C.negativeCore.Fiber x)
      (actualNegativeFiniteKernel (C := C) g q hm hq β ρ a b ha hb t x x).toLinearMap).re ∂riemannianVolumeMeasure I M g) =
      ∑' j : EnergyEigenmode inc D hc, Real.exp (-t * energyEigenrate inc D hc j) := by
  have general := hermitianH4Kernel_trace (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha (negativeBundleSupport ρ b hb) (by simp)
    (actualNegativeEigenbasis (C := C) g q hm hq β ρ a b ha hb) (energyEigenrate inc D hc)
    (actualNegativeEigenrate_nonneg (C := C) g q hm hq β ρ a b ha hb)
    (actualNegativeResolvent (C := C) g q hm hq β ρ a b ha hb)
    (actualNegativeEigenbasis_resolvent (C := C) g q hm hq β ρ a b ha hb)
  let Q := actualNegativeResolventSquaredLift (C := C) g q hm hq β ρ a b ha hb
  have hQ := actualNegativeResolventSquaredLift_diagram (C := C) g q hm hq β ρ a b ha hb
  have hdim : ∀ x, Module.finrank ℂ (C.negativeCore.Fiber x) ≤ 2 :=
    fun x => (C.negativeFiber_finrank x).le
  -- Form the displayed ordinary application; Lean's kernel checks every conversion.
  run_tac Lean.Elab.Tactic.withMainContext do
    let ctx ← Lean.getLCtx
    let findLocal (name : String) : Lean.MetaM Lean.Expr := do
      for decl in ctx do
        if decl.userName.eraseMacroScopes.toString == name then return decl.toExpr
      throwError "Missing local term {name}"
    let proof := Lean.mkAppN (← findLocal "general")
      #[(← findLocal "Q"), (← findLocal "hQ"), Lean.mkNatLit 2, (← findLocal "hdim"), (← findLocal "t"), (← findLocal "ht")]
    (← Lean.Elab.Tactic.getMainGoal).assign proof
    Lean.Elab.Tactic.replaceMainGoal []
/-- The same kernel acts as the actual H4 heat on every original H4 input. -/
theorem actualNegativeFiniteKernel_action (t : ℝ) (ht : 0 < t)
    (w : SpaceH4 (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha (negativeBundleSupport ρ b hb)) (x : M) :
    MeasureTheory.Integrable (fun y => actualNegativeFiniteKernel (C := C) g q hm hq β ρ a b ha hb t x y
      (actualNegativeEvaluationH4 (C := C) g ρ a b ha hb y w)) (riemannianVolumeMeasure I M g) ∧
    actualNegativeEvaluationH4 (C := C) g ρ a b ha hb x
      (actualNegativeH4Heat (C := C) g q hm hq β ρ a b ha hb t ht
        (actualNegativeInclusionH4 (C := C) g ρ a b ha hb w)) =
      ∫ y, actualNegativeFiniteKernel (C := C) g q hm hq β ρ a b ha hb t x y
        (actualNegativeEvaluationH4 (C := C) g ρ a b ha hb y w) ∂riemannianVolumeMeasure I M g := by
  have general := hermitianH4Kernel_action (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha (negativeBundleSupport ρ b hb) (by simp)
    (actualNegativeEigenbasis (C := C) g q hm hq β ρ a b ha hb) (energyEigenrate inc D hc)
    (actualNegativeEigenrate_nonneg (C := C) g q hm hq β ρ a b ha hb)
    (actualNegativeResolvent (C := C) g q hm hq β ρ a b ha hb)
    (actualNegativeEigenbasis_resolvent (C := C) g q hm hq β ρ a b ha hb)
  let Q := actualNegativeResolventSquaredLift (C := C) g q hm hq β ρ a b ha hb
  have hQ := actualNegativeResolventSquaredLift_diagram (C := C) g q hm hq β ρ a b ha hb
  have hdim : ∀ x, Module.finrank ℂ (C.negativeCore.Fiber x) ≤ 2 :=
    fun x => (C.negativeFiber_finrank x).le
  -- Form the displayed ordinary application; Lean's kernel checks every conversion.
  run_tac Lean.Elab.Tactic.withMainContext do
    let ctx ← Lean.getLCtx
    let findLocal (name : String) : Lean.MetaM Lean.Expr := do
      for decl in ctx do
        if decl.userName.eraseMacroScopes.toString == name then return decl.toExpr
      throwError "Missing local term {name}"
    let proof := Lean.mkAppN (← findLocal "general")
      #[(← findLocal "Q"), (← findLocal "hQ"), Lean.mkNatLit 2, (← findLocal "hdim"), (← findLocal "t"), (← findLocal "ht"), (← findLocal "w"), (← findLocal "x")]
    (← Lean.Elab.Tactic.getMainGoal).assign proof
    Lean.Elab.Tactic.replaceMainGoal []
#check @actualNegativeCompletedMode
#print axioms actualNegativeCompletedMode
#print actualNegativeCompletedMode
#check @actualNegativeFiniteKernel
#print axioms actualNegativeFiniteKernel
#print actualNegativeFiniteKernel
#check @actualNegativeFiniteKernel_converges
#print axioms actualNegativeFiniteKernel_converges
#check @actualNegativeFiniteKernel_trace
#print axioms actualNegativeFiniteKernel_trace
#check @actualNegativeFiniteKernel_action
#print axioms actualNegativeFiniteKernel_action

end Negative

end Geometry
end IndexTheory.SpinCIndex.ProPublishedFiniteKernelConsumer
