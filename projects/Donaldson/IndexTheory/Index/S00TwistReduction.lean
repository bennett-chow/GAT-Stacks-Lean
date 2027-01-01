import IndexTheory.Index.S00CoreReduction
import IndexTheory.Index.TwistIndexCharacteristic
import IndexTheory.Index.DonaldsonBlueprintConsumer
import Mathlib.Tactic.Linter

/-!
# S00 without the Wu formula: one spin-c structure and twisting

S00 asks that every characteristic vector be realized by a spin-c structure with positive frames.
Air's unconditional index theorem gives `8 · index = Q(c⁺, c⁺) - σ` for **every** spin-c datum,
where `c⁺` is Air's positive determinant class. Characteristic vectors can therefore be detected
by index identities (`TwistIndexCharacteristic.isCharacteristic_of_twist_index_identities`), and
S00 splits into two standard existence statements that do not mention characteristic vectors:
- **S00a:** some spin-c structure has matching smooth coframes positive for the orientation;
- **S00b (twisting):** if `c` is realized, so is `c + 2a` for every `a ∈ H²(M; ℤ)`. This is twisting
  by a line bundle `L` with `c₁(L) = a`.

From S00a and S00b: the realized class `c₀` satisfies the twist index identities, so it is
characteristic. Every characteristic vector is `c₀ + 2a` by the characteristic coset
(`characteristic_twist_difference_for_intersectionForm`), so S00b realizes it.

`donaldsonGoal_of_twist_inputs : AllS00aInput → AllS00bInput → AllS02Input → AllS03S06Input → DonaldsonGoal`.
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open Bundle DifferentialGeometry Set ContinuousLinearMap
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection
open IndexTheory.Index IndexTheory.Index.Spin4
open HermitianSectionH1 H1Dirac4 VariationWeitzenbock4
open IndexTheory.Analysis
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index.S00TwistReduction
open IndexTheory IndexTheory.SpinCIndex
open IndexTheory.SpinCIndex.IntegralRealSmoothComparison4
open ProSuppliedConnectionConsumer ProPublishedChernWeilIndexConsumer
open ProPublishedEnergySpacesConsumer
open ProSignatureCarrierConsumer
open DifferentialGeometry.DifferentialForm
open IndexTheory.SpinCIndex.NaturalIntegralPairing4 IndexTheory.SpinCIndex.IntegralSignatureCalibration4
open IntegralTangentChartOrientation4
open ConditionalSWBoundGoalCanonical ConditionalSWBoundGoalSignFree ConditionalSWBoundGoalBounded
open ConditionalSWBoundGoalNear ConditionalSWBoundGoalSplit ConditionalSWBoundGoalAir S00CoreReduction

private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
private local instance : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) := ⟨by simp⟩

local notation "I₄" => 𝓘(ℝ, Euclidean4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold I₄ ∞ M] [T2Space M] [CompactSpace M]

private local instance : SigmaCompactSpace M := inferInstance
private local instance : BoundarylessManifold I₄ M := inferInstance
private local instance : T2Space (TangentBundle I₄ M) := inferInstance

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [SimplyConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The class `c` is Air's positive determinant class of a spin-c cocycle with matching smooth
metric coframes positive for `o`. -/
def SpinCPositiveRealizes (o : ManifoldOrientation I₄ M 4) (c : Donaldson.IntegralH2 M) : Prop :=
  ∃ (g : SmoothRiemannianMetric I₄ M) (ι : Type) (C : SpinCCocycle4 I₄ M ι)
    (q : ι → ∀ x : M, MetricTangentCoframe g x)
    (_hm : MatchesMetricCoframes (C := C) g q)
    (_hq : ∀ i, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I₄ (I₄).tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I₄ M))
      (C.baseSet i)),
    And (SpinCIndexProPositiveDeterminantClass.positiveDeterminantClass C = c)
    (∀ j, ∀ x ∈ C.baseSet j, metricVolumeFormAt g o x
      (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (q j x)) = 1)

/-- **S00a.** Some spin-c structure has matching smooth coframes positive for `o`. -/
def S00aInput (o : ManifoldOrientation I₄ M 4) : Prop :=
  ∃ c : Donaldson.IntegralH2 M, SpinCPositiveRealizes o c

/-- **S00b (twisting).** If `c` is realized, so is `c + 2a` for every `a`. -/
def S00bInput (o : ManifoldOrientation I₄ M 4) : Prop :=
  ∀ c : Donaldson.IntegralH2 M, SpinCPositiveRealizes o c →
    ∀ a : Donaldson.IntegralH2 M, SpinCPositiveRealizes o (c + (2 : ℤ) • a)

/-- Air's index identity for every realized class at the canonical orientation. -/
theorem index_identity_of_realizes
    (u : DifferentialGeometry.Topology.integralSingularHomology 4 M)
    (hu : Donaldson.IsFundamentalClass4 u)
    (hneg : Donaldson.PositiveDefinite (-Donaldson.intersectionForm u))
    {c : Donaldson.IntegralH2 M} (h : SpinCPositiveRealizes (canonicalOrientation u hu hneg) c) :
    ∃ k : ℤ, 8 * k = Donaldson.intersectionForm u c c - integralSignature u := by
  have hcal := (canonicalOrientation_spec u hu hneg).1
  obtain ⟨g, ι, C, q, hm, hq, hclass, hvol⟩ := h
  obtain ⟨J, hJ, ρ, cc, ha, hb⟩ := HermitianSectionChartCover.exists_finite_chart_partition_of_nhds
    I₄ (fun x => C.baseSet (C.indexAt x))
    (fun x => (C.isOpen_baseSet _).mem_nhds (C.mem_baseSet_at x))
  have hA := DeterminantCurvatureVariation4.determinantCovariantDerivative_contMDiff
    (BundleDiracComposition4.geometricForms g q hm hq) g q
    (BundleDiracComposition4.geometricForms_regularity g q hm hq)
  have h8 := (SpinCIndexUnconditionalPositiveIndexConsumer.spinC_dirac_index_intersection4 g q hm hq
    (BundleDiracComposition4.geometricForms g q hm hq) hA (fun _ _ _ => rfl) ρ cc cc ha hb
    (canonicalOrientation u hu hneg) hvol u hcal).2
  rw [hclass] at h8
  exact ⟨_, h8⟩

/-- **S00a and S00b realize every characteristic vector** at the canonical orientation. -/
theorem realizes_characteristic_of_twist
    (u : DifferentialGeometry.Topology.integralSingularHomology 4 M)
    (hu : Donaldson.IsFundamentalClass4 u)
    (hneg : Donaldson.PositiveDefinite (-Donaldson.intersectionForm u))
    (ha : S00aInput (canonicalOrientation u hu hneg))
    (hb : S00bInput (canonicalOrientation u hu hneg)) :
    ∀ c, Donaldson.IsCharacteristic (Donaldson.intersectionForm u) c →
      SpinCPositiveRealizes (canonicalOrientation u hu hneg) c := by
  obtain ⟨c₀, h₀⟩ := ha
  obtain ⟨k₀, hk₀⟩ := index_identity_of_realizes u hu hneg h₀
  have hc₀ : Donaldson.IsCharacteristic (Donaldson.intersectionForm u) c₀ :=
    TwistIndexCharacteristic.isCharacteristic_of_twist_index_identities _
      (Donaldson.intersectionForm_isSymm u) c₀ (integralSignature u) k₀ hk₀
      (fun a => index_identity_of_realizes u hu hneg (hb c₀ h₀ a))
  intro c hc
  obtain ⟨a, rfl⟩ := characteristic_twist_difference_for_intersectionForm u hu hc₀ hc
  exact hb c₀ h₀ a

omit [T2Space M] [SimplyConnectedSpace M] in
/-- Realizations of every characteristic vector give S00⁺ (the auxiliary partitions and coframe
cover are constructed as in `S00CoreReduction.s00Input_of_core`). -/
theorem s00PlusInput_of_realizes [T2Space M]
    (u : DifferentialGeometry.Topology.integralSingularHomology 4 M)
    (o : ManifoldOrientation I₄ M 4)
    (h : ∀ c, Donaldson.IsCharacteristic (Donaldson.intersectionForm u) c →
      SpinCPositiveRealizes o c) : S00PlusInput u o := by
  intro c hc
  obtain ⟨g, ι, C, q, hm, hq, hclass, hvol⟩ := h c hc
  obtain ⟨J, hJ, ρ, cc, ha, hb⟩ := HermitianSectionChartCover.exists_finite_chart_partition_of_nhds
    I₄ (fun x => C.baseSet (C.indexAt x))
    (fun x => (C.isOpen_baseSet _).mem_nhds (C.mem_baseSet_at x))
  let Qc : MetricComplexCotangent.MetricCoframeCover g ι :=
    ⟨C.baseSet, C.isOpen_baseSet, C.indexAt, C.mem_baseSet_at, q, hq⟩
  obtain ⟨J₀, hJ₀, σ, c₀, ha₀, hb₀⟩ := HermitianSectionChartCover.exists_finite_chart_partition_of_nhds
    I₄ (fun x => (trivializationAt MetricComplexCotangent.C4 Qc.complexCore.Fiber x).baseSet)
    (fun x => (trivializationAt MetricComplexCotangent.C4 Qc.complexCore.Fiber x).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt MetricComplexCotangent.C4 Qc.complexCore.Fiber x))
  exact ⟨g, ι, C, q, hm, hq, J, hJ, ρ, cc, cc, ha, hb, ι, Qc, J₀, hJ₀, σ, c₀, c₀, ha₀, hb₀,
    hclass, hvol⟩

/-- S00a on every relevant manifold, at the canonical orientation. -/
def AllS00aInput : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Euclidean4 X]
    [IsManifold I₄ ∞ X] [SimplyConnectedSpace X]
    (u : DifferentialGeometry.Topology.integralSingularHomology 4 X)
    (hu : Donaldson.IsFundamentalClass4 u)
    (hneg : Donaldson.PositiveDefinite (-Donaldson.intersectionForm u)),
    S00aInput (canonicalOrientation u hu hneg)

/-- S00b on every relevant manifold, at the canonical orientation. -/
def AllS00bInput : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Euclidean4 X]
    [IsManifold I₄ ∞ X] [SimplyConnectedSpace X]
    (u : DifferentialGeometry.Topology.integralSingularHomology 4 X)
    (hu : Donaldson.IsFundamentalClass4 u)
    (hneg : Donaldson.PositiveDefinite (-Donaldson.intersectionForm u)),
    S00bInput (canonicalOrientation u hu hneg)

/-- S00a and S00b give S00⁺. -/
theorem allS00PlusInput_of_twist (ha : AllS00aInput) (hb : AllS00bInput) : AllS00PlusInput :=
  fun X _ _ _ _ _ _ u hu hneg => s00PlusInput_of_realizes u _
    (realizes_characteristic_of_twist u hu hneg (ha X u hu hneg) (hb X u hu hneg))

/-- **The original `DonaldsonGoal` from four standard inputs, with no Wu formula and no
Chern–Weil input**: one spin-c structure with positive frames (S00a), twisting (S00b), Gårding
and injectivity of the Coulomb d⁺ (S02), and the uniform H4 bound with orientability near
compact sets (S03/S06). -/
theorem donaldsonGoal_of_twist_inputs (ha : AllS00aInput) (hb : AllS00bInput)
    (h2 : AllS02Input) (h36 : AllS03S06Input) : Donaldson.DonaldsonGoal :=
  donaldsonGoal_of_air_inputs (allS00PlusInput_of_twist ha hb) h2 h36

end IndexTheory.Index.S00TwistReduction
#lint- only unusedArguments simpNF checkType synTaut
