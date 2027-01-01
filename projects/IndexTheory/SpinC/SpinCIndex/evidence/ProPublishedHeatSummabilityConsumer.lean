import SpinCIndex.evidence.ProPublishedEnergySpectrumConsumer
import SpinCIndex.evidence.ProPublishedH4NormConsumer
import SpinCIndex.evidence.ProHermitianH4SummabilityConsumer

/-! Positive-time heat summability for both original spin-c energy spectra.
Finite H4 regularity suffices: no smooth eigenspinor input, characteristic
number, asymptotic coefficient or assumed heat trace enters this theorem. -/

noncomputable section
open Bundle DifferentialGeometry Set ContinuousLinearMap
open IndexTheory.Index IndexTheory.Index.Spin4
open HermitianSectionH1 H1Dirac4 VariationWeitzenbock4
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProPublishedHeatSummabilityConsumer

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

/-- The actual positive spinor spectrum has fourth inverse-power summability
and heat summability at every strictly positive real time. -/
theorem actualPositiveHeat_summable :
    Summable (fun j : EnergyEigenmode inc D hc =>
      (((energyEigenrate inc D hc j + 1) ^ 2)⁻¹) ^ 2) ∧
      ∀ t : ℝ, 0 < t → Summable (fun j : EnergyEigenmode inc D hc =>
        Real.exp (-energyEigenrate inc D hc j * t)) := by
  have hq₄ := exists_actualPositiveResolventSquared_H4 g q hm hq β ρ a b ha hb
  refine Exists.elim hq₄.exists (fun Q hQ => ?_)
  let basis := actualPositiveEigenbasis (C := C) g q hm hq β ρ a b ha hb
  have hR := actualPositiveEigenbasis_resolvent (C := C) g q hm hq β ρ a b ha hb
  have general := ProHermitianH4SummabilityConsumer.hermitianH4_spectral_summability
    (F := positiveSpinors) (V := C.positiveCore.Fiber)
    I g ρ a b ha (positiveBundleSupport ρ b hb) (by simp)
    basis (energyEigenrate inc D hc)
    (actualPositiveEigenrate_nonneg (C := C) g q hm hq β ρ a b ha hb)
    (actualPositiveResolvent (C := C) g q hm hq β ρ a b ha hb) hR
  have hdim : ∀ x, Module.finrank ℂ (C.positiveCore.Fiber x) ≤ 2 :=
    fun x => (C.positiveFiber_finrank x).le
  have h : Summable (fun j : EnergyEigenmode inc D hc =>
        (((energyEigenrate inc D hc j + 1) ^ 2)⁻¹) ^ 2) ∧
      ∀ t : ℝ, 0 < t → Summable (fun j : EnergyEigenmode inc D hc =>
        Real.exp (-t * energyEigenrate inc D hc j)) := by
    -- Construct exactly `general Q hQ 2 hdim`. The kernel checks every
    -- argument conversion, including the unchanged original H4 structures.
    -- This avoids repeating the elaborator's large inherited-instance search;
    -- it changes no type, hypothesis, axiom or compiler resource setting.
    run_tac Lean.Elab.Tactic.withMainContext do
      let ctx ← Lean.getLCtx
      let findLocal (name : String) : Lean.MetaM Lean.Expr := do
        for decl in ctx do
          if decl.userName.eraseMacroScopes.toString == name then
            return decl.toExpr
        throwError "Missing local term {name}"
      let proof := Lean.mkAppN (← findLocal "general")
        #[(← findLocal "Q"), (← findLocal "hQ"), Lean.mkNatLit 2, (← findLocal "hdim")]
      (← Lean.Elab.Tactic.getMainGoal).assign proof
      Lean.Elab.Tactic.replaceMainGoal []
  refine ⟨h.1, ?_⟩
  intro t ht
  have he : (fun j : EnergyEigenmode inc D hc => Real.exp (-t * energyEigenrate inc D hc j)) =
      (fun j : EnergyEigenmode inc D hc => Real.exp (-energyEigenrate inc D hc j * t)) := by
    funext j
    congr 1
    ring
  exact he ▸ h.2 t ht

#check @actualPositiveHeat_summable
#print axioms actualPositiveHeat_summable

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

/-- The actual negative spinor spectrum has fourth inverse-power summability
and heat summability at every strictly positive real time. -/
theorem actualNegativeHeat_summable :
    Summable (fun j : EnergyEigenmode inc D hc =>
      (((energyEigenrate inc D hc j + 1) ^ 2)⁻¹) ^ 2) ∧
      ∀ t : ℝ, 0 < t → Summable (fun j : EnergyEigenmode inc D hc =>
        Real.exp (-energyEigenrate inc D hc j * t)) := by
  have hq₄ := exists_actualNegativeResolventSquared_H4 g q hm hq β ρ a b ha hb
  refine Exists.elim hq₄.exists (fun Q hQ => ?_)
  let basis := actualNegativeEigenbasis (C := C) g q hm hq β ρ a b ha hb
  have hR := actualNegativeEigenbasis_resolvent (C := C) g q hm hq β ρ a b ha hb
  have general := ProHermitianH4SummabilityConsumer.hermitianH4_spectral_summability
    (F := negativeSpinors) (V := C.negativeCore.Fiber)
    I g ρ a b ha (negativeBundleSupport ρ b hb) (by simp)
    basis (energyEigenrate inc D hc)
    (actualNegativeEigenrate_nonneg (C := C) g q hm hq β ρ a b ha hb)
    (actualNegativeResolvent (C := C) g q hm hq β ρ a b ha hb) hR
  have hdim : ∀ x, Module.finrank ℂ (C.negativeCore.Fiber x) ≤ 2 :=
    fun x => (C.negativeFiber_finrank x).le
  have h : Summable (fun j : EnergyEigenmode inc D hc =>
        (((energyEigenrate inc D hc j + 1) ^ 2)⁻¹) ^ 2) ∧
      ∀ t : ℝ, 0 < t → Summable (fun j : EnergyEigenmode inc D hc =>
        Real.exp (-t * energyEigenrate inc D hc j)) := by
    -- Construct exactly `general Q hQ 2 hdim`. The kernel checks every
    -- argument conversion, including the unchanged original H4 structures.
    -- This avoids repeating the elaborator's large inherited-instance search;
    -- it changes no type, hypothesis, axiom or compiler resource setting.
    run_tac Lean.Elab.Tactic.withMainContext do
      let ctx ← Lean.getLCtx
      let findLocal (name : String) : Lean.MetaM Lean.Expr := do
        for decl in ctx do
          if decl.userName.eraseMacroScopes.toString == name then
            return decl.toExpr
        throwError "Missing local term {name}"
      let proof := Lean.mkAppN (← findLocal "general")
        #[(← findLocal "Q"), (← findLocal "hQ"), Lean.mkNatLit 2, (← findLocal "hdim")]
      (← Lean.Elab.Tactic.getMainGoal).assign proof
      Lean.Elab.Tactic.replaceMainGoal []
  refine ⟨h.1, ?_⟩
  intro t ht
  have he : (fun j : EnergyEigenmode inc D hc => Real.exp (-t * energyEigenrate inc D hc j)) =
      (fun j : EnergyEigenmode inc D hc => Real.exp (-energyEigenrate inc D hc j * t)) := by
    funext j
    congr 1
    ring
  exact he ▸ h.2 t ht

#check @actualNegativeHeat_summable
#print axioms actualNegativeHeat_summable

end Negative

end Geometry

end IndexTheory.SpinCIndex.ProPublishedHeatSummabilityConsumer
