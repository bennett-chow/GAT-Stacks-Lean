import IndexTheory.Index.ConditionalSWBoundGoalSignFree
import IndexTheory.Index.LiteralSWInputsBounded4
import IndexTheory.Index.CoulombDenseRange4
import IndexTheory.Index.ActualSuppliedImaginarySelfDualConsumer4
import IndexTheory.Integration.MetricVolumeForm
import Mathlib.Tactic.Linter

/-!
# `DonaldsonGoal` with S02 as the Coulomb estimate

`ConditionalSWBoundGoalSignFree` needs, among the named inputs, a two-sided bounded inverse `T3`
of the literal completed Coulomb d⁺ `L : K4 → Z` (S02). This file replaces S02 by the analytic
estimate `‖v‖ ≤ c · ‖L v‖` on `K4` (`LiteralSWInputsBounded4.literalS02BS03S06`). The other half
of S02, dense range, is now proved at the canonical orientation:
- `framePositive_of_volume`: spin frames with volume `1` for `o` are positively oriented for `o`;
- `canonical_coulomb_dense`: every element of the literal target is a limit of
  `T (e⁻¹ v)` with `v ∈ K4`, at the canonical orientation (item E/F density followed by
  `CoulombDenseRange4`);
- `NamedSWInputsBounded`, `swIndexBound_of_bounded_inputs`, `donaldsonGoal_of_bounded_inputs`.

`allNamedSWInputsBounded_of_signFree` shows that the new inputs are implied by the sign-free
ones, using `LiteralSWInputsBounded4.literalS02BS03S06_of_literalS02S03S06`.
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
namespace IndexTheory.Index.ConditionalSWBoundGoalBounded
open IndexTheory IndexTheory.SpinCIndex
open IndexTheory.SpinCIndex.IntegralRealSmoothComparison4
open ProSuppliedConnectionConsumer ProPublishedChernWeilIndexConsumer
open ProPublishedEnergySpacesConsumer
open ProSignatureCarrierConsumer
open DifferentialGeometry.DifferentialForm
open IndexTheory.SpinCIndex.NaturalIntegralPairing4 IndexTheory.SpinCIndex.IntegralSignatureCalibration4
open IntegralTangentChartOrientation4
open ConditionalSWBoundGoalCanonical ConditionalSWBoundGoalSignFree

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

omit [T2Space M] [CompactSpace M] [SimplyConnectedSpace M] in
/-- Spin frames whose volume is `1` for `o` are positively oriented for `o`. -/
theorem framePositive_of_volume (g : SmoothRiemannianMetric I₄ M) {ι : Type*}
    (C : SpinCCocycle4 I₄ M ι) (q : ι → ∀ x : M, MetricTangentCoframe g x)
    (o : ManifoldOrientation I₄ M 4)
    (hvol : ∀ j, ∀ x ∈ C.baseSet j, metricVolumeFormAt g o x
      (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (q j x)) = 1) :
    ∀ x, (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      g (q (C.indexAt x) x)).orientation = o.orientation x := by
  intro x
  have h := hvol (C.indexAt x) x (C.mem_baseSet_at x)
  rw [metricVolumeFormAt_apply_basis_eq_signed_sqrt_det] at h
  by_contra hne
  simp only [hne, ↓reduceIte] at h
  have hs := Real.sqrt_nonneg (Matrix.of fun i j => g.inner x
    ((metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (q (C.indexAt x) x)) i)
    ((metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (q (C.indexAt x) x)) j)).det
  linarith

/-- **Dense range of the completed Coulomb d⁺ at the canonical orientation.** For spin frames
positive for the canonical orientation, every element of the literal target is a limit of
`T (e⁻¹ v)` with `v ∈ K4`. The statement is the conclusion of
`CoulombDenseRange4.literalTarget_subset_closure_coulombDPlus`, inferred (not re-elaborated). -/
abbrev canonical_coulomb_dense
    (u : DifferentialGeometry.Topology.integralSingularHomology 4 M)
    (hu : Donaldson.IsFundamentalClass4 u)
    (hneg : Donaldson.PositiveDefinite (-Donaldson.intersectionForm u))
    (g : SmoothRiemannianMetric I₄ M) {ι : Type*} (C : SpinCCocycle4 I₄ M ι)
    (q : ι → ∀ x : M, MetricTangentCoframe g x)
    (hm : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I₄ (I₄).tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I₄ M))
      (C.baseSet i))
    {κ : Type*} (Q : MetricComplexCotangent.MetricCoframeCover g κ)
    (hp : ∀ x, (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      g (q (C.indexAt x) x)).orientation = (canonicalOrientation u hu hneg).orientation x)
    {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I₄ M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt Euclidean4 (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
    {J₀ : Type*} [Fintype J₀] (σ : SmoothPartitionOfUnity J₀ I₄ M Set.univ) (a₀ b₀ : J₀ → M)
    (ha₀ : ∀ j, tsupport (σ j) ⊆ (chartAt Euclidean4 (a₀ j)).source)
    (hb₀ : ∀ j, tsupport (σ j) ⊆
      (trivializationAt MetricComplexCotangent.C4 Q.complexCore.Fiber (b₀ j)).baseSet) :=
  CoulombDenseRange4.literalTarget_subset_closure_coulombDPlus g C q hm hq Q σ a₀ b₀ ha₀ hb₀
    ρ a b ha hb
    ((SelfDualH3Density4.literalTarget_subset_closure C g ρ a b ha hb).trans
      (closure_mono (image_mono fun s hs =>
        SmoothImaginarySelfDualSurjection4.smooth_imaginarySelfDual_surjective C g q hm hq Q
          (canonicalOrientation u hu hneg) hp u hu hneg
          ((canonicalOrientation_spec u hu hneg).2.1 g) s hs)))

open Lean Meta Elab Term in
/-- `denseBoundedInputs% hdens hb`: from the closure inclusion `hdens` of
`canonical_coulomb_dense` and `hb : literalS02BS03S06 (geometry)`, the term
`literalS02S03S06_of_bounded (geometry) hd hb`, where `hd` is the dense range of the literal
Coulomb d⁺ obtained by `CoulombInverseOfBound.denseRange_of_subset_closure` with the pointwise
identity `rfl`. All arguments are passed explicitly, so the identification of the literal
operator and carriers with those of `CoulombDenseRange4` is a definitional check left to the
kernel. -/
elab "denseBoundedInputs% " hdTerm:term:max hbTerm:term:max : term => do
  let hdens ← elabTerm hdTerm none
  let hbd ← elabTerm hbTerm none
  synthesizeSyntheticMVarsNoPostponing
  let hdens ← instantiateMVars hdens
  let hbd ← instantiateMVars hbd
  let hdensTy ← instantiateMVars (← inferType hdens)
  let hbTy ← instantiateMVars (← inferType hbd)
  unless hbTy.isAppOf ``LiteralSWInputsBounded4.literalS02BS03S06 do
    throwError "Expected a proof of literalS02BS03S06"
  let fwd := mkAppN (mkConst ``LiteralSWInputsBounded4.literalS02S03S06_of_bounded
    hbTy.getAppFn.constLevels!) hbTy.getAppArgs
  let fwdTy ← inferType fwd
  unless fwdTy.isForall do throwError "Expected the density binder"
  let drTy := fwdTy.bindingDomain!
  unless drTy.isAppOfArity ``DenseRange 4 do throwError "Expected DenseRange"
  let zTy := drTy.getAppArgs[0]!
  let xTy := drTy.getAppArgs[2]!
  let coeL := drTy.getAppArgs[3]!
  unless zTy.isAppOfArity ``Subtype 2 do throwError "Expected a subtype target"
  let wTy := zTy.getAppArgs[0]!
  let pPred := zTy.getAppArgs[1]!
  let hdensTy := hdensTy.consumeMData
  unless hdensTy.isAppOfArity ``HasSubset.Subset 4 || hdensTy.isAppOfArity ``LE.le 4 do
    throwError "Expected a closure inclusion"
  let cl := hdensTy.getAppArgs[3]!
  unless cl.isAppOfArity ``closure 3 do throwError "Expected closure"
  let topW := cl.getAppArgs[1]!
  let rng := cl.getAppArgs[2]!
  unless rng.isAppOfArity ``Set.range 3 do throwError "Expected Set.range"
  let f := rng.getAppArgs[2]!
  let hf ← withLocalDeclD `v xTy fun v => do
    mkLambdaFVars #[v] (mkAppN (mkConst ``Eq.refl [1]) #[wTy, mkApp f v])
  let dr := mkAppN (mkConst ``CoulombInverseOfBound.denseRange_of_subset_closure [0, 0])
    #[xTy, wTy, topW, pPred, coeL, f, hf, hdens]
  return mkAppN fwd #[dr, hbd]

/-- The named inputs with S02 as the Coulomb estimate and R1 up to sign. -/
def NamedSWInputsBounded (u : DifferentialGeometry.Topology.integralSingularHomology 4 M)
    (o : ManifoldOrientation I₄ M 4) : Prop :=
  ∀ c : Donaldson.IntegralH2 M, Donaldson.IsCharacteristic (Donaldson.intersectionForm u) c →
    ∃ (g : SmoothRiemannianMetric I₄ M) (ι : Type) (C : SpinCCocycle4 I₄ M ι)
      (q : ι → ∀ x : M, MetricTangentCoframe g x)
      (hm : MatchesMetricCoframes (C := C) g q)
      (hq : ∀ i, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I₄ (I₄).tangent ∞
        (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I₄ M))
        (C.baseSet i))
      (J : Type) (_ : Fintype J) (ρ : SmoothPartitionOfUnity J I₄ M Set.univ) (a b : J → M)
      (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt Euclidean4 (a j)).source)
      (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
      (κ : Type) (Qc : MetricComplexCotangent.MetricCoframeCover g κ)
      (J₀ : Type) (_ : Fintype J₀) (σ : SmoothPartitionOfUnity J₀ I₄ M Set.univ) (a₀ b₀ : J₀ → M)
      (ha₀ : ∀ j, tsupport (σ j) ⊆ (chartAt Euclidean4 (a₀ j)).source)
      (hb₀ : ∀ j, tsupport (σ j) ⊆
        (trivializationAt MetricComplexCotangent.C4 Qc.complexCore.Fiber (b₀ j)).baseSet),
      And (Spin4.DeterminantIntegralClass4.firstChernClass C = c)
      (And (∀ j, ∀ x ∈ C.baseSet j, metricVolumeFormAt g o x
        (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (q j x)) = 1)
      (And (let Aref := BundleDiracComposition4.geometricForms g q hm hq
       let RAref := BundleDiracComposition4.geometricForms_regularity g q hm hq
       Or (Spin4.DeterminantDeRhamImage4.realImage C =
        closedFormToDeRham 2 ⟨suppliedFirstChernForm g q hm hq Aref RAref,
          ProDeterminantClosednessConsumer.suppliedFirstChernForm_isClosed g q hm hq Aref RAref⟩)
       (-Spin4.DeterminantDeRhamImage4.realImage C =
        closedFormToDeRham 2 ⟨suppliedFirstChernForm g q hm hq Aref RAref,
          ProDeterminantClosednessConsumer.suppliedFirstChernForm_isClosed g q hm hq Aref RAref⟩))
      (LiteralSWInputsBounded4.literalS02BS03S06 C g q hm hq ρ a b ha hb Qc σ a₀ b₀ ha₀ hb₀)))

omit [SimplyConnectedSpace M] in
/-- The sign-free named inputs give the bounded ones. -/
theorem namedSWInputsBounded_of_signFree
    (u : DifferentialGeometry.Topology.integralSingularHomology 4 M)
    (o : ManifoldOrientation I₄ M 4) (h : NamedSWInputsSignFree u o) :
    NamedSWInputsBounded u o := by
  intro c hc
  obtain ⟨g, ι, C, q, hm, hq, J, hJ, ρ, a, b, ha, hb, κ, Qc, J₀, hJ₀, σ, a₀, b₀, ha₀, hb₀,
    hchern, hvol, himage, hinputs⟩ := h c hc
  exact ⟨g, ι, C, q, hm, hq, J, hJ, ρ, a, b, ha, hb, κ, Qc, J₀, hJ₀, σ, a₀, b₀, ha₀, hb₀,
    hchern, hvol, himage,
    LiteralSWInputsBounded4.literalS02BS03S06_of_literalS02S03S06 C g q hm hq ρ a b ha hb Qc σ
      a₀ b₀ ha₀ hb₀ hinputs⟩

/-- **The SW index bound from the bounded named inputs at the canonical orientation.** -/
theorem swIndexBound_of_bounded_inputs
    (u : DifferentialGeometry.Topology.integralSingularHomology 4 M)
    (hu : Donaldson.IsFundamentalClass4 u)
    (hneg : Donaldson.PositiveDefinite (-Donaldson.intersectionForm u))
    (h : NamedSWInputsBounded u (canonicalOrientation u hu hneg)) :
    Donaldson.SWIndexBound (Donaldson.intersectionForm u) := by
  have hcal := (canonicalOrientation_spec u hu hneg).1
  intro c hc
  obtain ⟨g, ι, C, q, hm, hq, J, hJ, ρ, a, b, ha, hb, κ, Qc, J₀, hJ₀, σ, a₀, b₀, ha₀, hb₀,
    hchern, hvol, himage, hbounded⟩ := h c hc
  have hdens := canonical_coulomb_dense u hu hneg g C q hm hq Qc
    (framePositive_of_volume g C q _ hvol) ρ a b ha hb σ a₀ b₀ ha₀ hb₀
  have hinputs := denseBoundedInputs% hdens hbounded
  have hA := DeterminantCurvatureVariation4.determinantCovariantDerivative_contMDiff
    (BundleDiracComposition4.geometricForms g q hm hq) g q
    (BundleDiracComposition4.geometricForms_regularity g q hm hq)
  have h8 := (original_determinant_negative_index_of_signed_image g q hm hq
    (BundleDiracComposition4.geometricForms g q hm hq) hA (fun _ _ _ => rfl) ρ a b ha hb
    (canonicalOrientation u hu hneg) hvol u hu hneg hcal himage).2
  rw [hchern] at h8
  exact ⟨_, h8, LiteralSWInputs4.literal_index_nonpos_of_inputs C g q hm hq ρ a b ha hb Qc σ a₀ b₀
    ha₀ hb₀ hinputs⟩

/-- The bounded named inputs at the canonical orientation, on every relevant manifold. -/
def AllNamedSWInputsBounded : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Euclidean4 X]
    [IsManifold I₄ ∞ X] [SimplyConnectedSpace X]
    (u : DifferentialGeometry.Topology.integralSingularHomology 4 X)
    (hu : Donaldson.IsFundamentalClass4 u)
    (hneg : Donaldson.PositiveDefinite (-Donaldson.intersectionForm u)),
    NamedSWInputsBounded u (canonicalOrientation u hu hneg)

/-- The sign-free named inputs give the bounded ones. -/
theorem allNamedSWInputsBounded_of_signFree (h : AllNamedSWInputsSignFree) :
    AllNamedSWInputsBounded := fun X _ _ _ _ _ _ u hu hneg =>
  namedSWInputsBounded_of_signFree u _ (h X u hu hneg)

/-- **`SWBoundGoal` from the bounded named inputs.** -/
theorem swBoundGoal_of_bounded_inputs (h : AllNamedSWInputsBounded) :
    Donaldson.SWBoundGoal := by
  intro X _ _ _ _ _ _ u hu hneg
  exact swIndexBound_of_bounded_inputs u hu hneg (h X u hu hneg)

/-- **The original `DonaldsonGoal` from the bounded named inputs** at the canonical orientation:
S00, R1 up to sign, the Coulomb estimate on `K4` (S02), and S03/S06 for the Coulomb inverse. -/
theorem donaldsonGoal_of_bounded_inputs (h : AllNamedSWInputsBounded) :
    Donaldson.DonaldsonGoal :=
  Donaldson.donaldsonGoal_of_SW_and_Elkies (swBoundGoal_of_bounded_inputs h)
    (Donaldson.elkies_of_latticePoisson Donaldson.latticePoissonStatement)

end IndexTheory.Index.ConditionalSWBoundGoalBounded
#lint- only unusedArguments simpNF checkType synTaut
