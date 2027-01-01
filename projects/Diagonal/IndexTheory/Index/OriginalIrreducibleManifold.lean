import IndexTheory.Index.IrreducibleQuotientManifold
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.OriginalIrreducibleManifold
open Set Topology
open scoped ContDiff Manifold
open RegularFiberQuotientPatch RegularFiberQuotientChart PositivePhaseChartData
open IrreducibleQuotientManifold
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {f : P × E → F} {g : P × E → Z} {u : E} {η : Z}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- Every physically nonzero solution lies in its own positive inner-product phase slice. -/
theorem self_phase {x : P × E} (hf : f x=0) (hx : u+x.2 ≠ 0) :
    x ∈ UniversalPhaseSlice4.phaseSliceSet f u (innerSL ℂ (u+x.2)) := by
  exact ⟨hf,inner_self_im (𝕜 := ℂ) (u+x.2),(re_inner_self_pos (𝕜 := ℂ)).mpr hx⟩

/-- Any actual phase-regular producer returning Data and the common reference
index supplies the precise pointwise premise of global quotient assembly. -/
theorem pointData_of_phase_family (k : ℤ)
    (h : ∀ (ψ : E) (x : P × E),
      x ∈ UniversalPhaseSlice4.phaseSliceSet f u (innerSL ℂ ψ) → g x=η →
      Nonempty (Data f g u ψ x) ∧
        ((fderiv ℝ g x).comp
          (fderiv ℝ (UniversalPhaseSplit4.jointEquation f u ψ) x).ker.subtypeL).toLinearMap.index=2*k-1) :
    PointData f g u η k := by
  intro x hx
  exact h (u+x.val.2) x.val (self_phase x.property.1 hx) x.property.2

omit [InnerProductSpace ℂ E] [NormedAddCommGroup Z]
  [NormedSpace ℝ P] [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ Z] in
/-- Compactness of Circle and continuity of the actual action prove Hausdorffness
of the original quotient and its open nonzero locus. -/
theorem quotient_t2 (act : MulAction Circle (equationFiber f g η))
    (hc : @ContinuousSMul Circle (equationFiber f g η) act.toSMul _ _) :
    T2Space (UniversalCircleQuotient4.orbitQuotient act) := by
  let := act
  let := hc
  have hp : ProperSMul Circle (equationFiber f g η) := by
    constructor
    exact isProperMap_of_comp_of_t2 (continuous_smul.prodMk continuous_snd)
      continuous_snd isProperMap_snd_of_compactSpace
  let := hp
  infer_instance

omit [InnerProductSpace ℂ E] [NormedAddCommGroup Z]
  [NormedSpace ℝ P] [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ Z] in
/-- Hausdorffness of the inherited open locus is derived from the actual quotient. -/
theorem locus_t2 (act : MulAction Circle (equationFiber f g η))
    (hc : @ContinuousSMul Circle (equationFiber f g η) act.toSMul _ _) :
    T2Space (openLocus (u := u) act hc) := by
  let := quotient_t2 act hc
  infer_instance

omit [InnerProductSpace ℂ E] [NormedAddCommGroup Z]
  [NormedSpace ℝ P] [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ Z] in
/-- Second countability descends from the original ambient space through the
actual equation fiber, open orbit quotient map, and open locus subtype. -/
theorem locus_secondCountable [SecondCountableTopology (P × E)]
    (act : MulAction Circle (equationFiber f g η))
    (hc : @ContinuousSMul Circle (equationFiber f g η) act.toSMul _ _) :
    SecondCountableTopology (openLocus (u := u) act hc) := by
  let := act
  let := hc
  have hq : SecondCountableTopology (UniversalCircleQuotient4.orbitQuotient act) :=
    TopologicalSpace.Quotient.secondCountableTopology isOpenMap_quotient_mk'_mul
  let := hq
  infer_instance

/-- Local compactness is produced by the finite-dimensional charts. -/
theorem locus_locallyCompact (act : MulAction Circle (equationFiber f g η))
    (hc : @ContinuousSMul Circle (equationFiber f g η) act.toSMul _ _) (k : ℤ)
    (w : ∀ q : IrreducibleQuotientLocus.locus u act, Witness act k q) :
    LocallyCompactSpace (openLocus (u := u) act hc) := by
  let := IrreducibleQuotientManifold.chartedSpace act hc k w
  exact ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin (2*k-1).toNat)) _

variable [IsScalarTower ℝ ℂ E]

/-- The original shifted action and continuity are constructed. The only
analytic inputs to global smoothness are pointwise original Data and its common
index formula. Hausdorffness and local compactness are outputs. -/
theorem exists_physical_manifold
    (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ equationFiber f g η ↔
      x ∈ equationFiber f g η)
    (k : ℤ) (hData : PointData f g u η k) :
    let act := physicalAction f g u η hS
    let hc := physicalAction_continuous f g u η hS
    ∃ w : ∀ q : IrreducibleQuotientLocus.locus u act, Witness act k q,
      @IsManifold ℝ _ (EuclideanSpace ℝ (Fin (2*k-1).toNat)) _ _
        (EuclideanSpace ℝ (Fin (2*k-1).toNat)) _
        (𝓘(ℝ,EuclideanSpace ℝ (Fin (2*k-1).toNat))) ∞ (openLocus (u := u) act hc) _
        (IrreducibleQuotientManifold.chartedSpace act hc k w) ∧
      T2Space (openLocus (u := u) act hc) ∧ LocallyCompactSpace (openLocus (u := u) act hc) := by
  let act := physicalAction f g u η hS
  let hc := physicalAction_continuous f g u η hS
  obtain ⟨w,hw⟩ := exists_manifold hS act hc (fun _ _ => rfl) k hData
  exact ⟨w,hw,locus_t2 act hc,locus_locallyCompact act hc k w⟩
end IndexTheory.Index.OriginalIrreducibleManifold
#lint- only unusedArguments simpNF synTaut
