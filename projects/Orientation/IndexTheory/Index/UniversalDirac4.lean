import IndexTheory.Index.MetricCotangentCoulombH4
import IndexTheory.Index.RoughH4NamedIndex4
import IndexTheory.Index.FredholmRealification
import IndexTheory.Index.FiniteCokernelSurjectivity
import Lean
-- Pinned aliases of the SAME inherited structures in the FULL Coulomb donor.
macro "universalCoulombDict%" n:ident : term => do
  let base := Lean.Name.num `_private.IndexTheory.Index.MetricCotangentCoulombH4 0
  return Lean.mkIdent (base ++ `IndexTheory.Index.ProCoulomb4 ++ n.getId)
macro "universalVariationDict%" n:ident : term => do
  let base := Lean.Name.num `_private.IndexTheory.Index.SpinorVariationH3JointRealization4 0
  return Lean.mkIdent (base ++ `IndexTheory.Index.Spin4.VariationJointCompletion4 ++ n.getId)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.UniversalDirac4

private def choose_family {X : Type*} {P : ℝ → X → Prop}
    (h : ∃ K : ℝ, 0 ≤ K ∧ ∃! V : X, P K V) : X :=
  h.choose_spec.2.choose

private def inverse_restrict {X Y : Type*}
    [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    [Module ℝ X] [Module ℝ Y]
    (e : X ≃ₗᵢ[ℝ] Y) (P : Submodule ℝ Y) :=
  e.symm.toLinearIsometry.toContinuousLinearMap.comp P.subtypeL

/-- Apply the proved ordinary helper with the literal dictionaries stored in the
actual isometry. This only constructs an ordinary kernel-checked application. -/
elab "storedInverse% " e:term " on " p:term : term => do
  let ee ← Lean.Elab.Term.elabTerm e none
  let pp ← Lean.Elab.Term.elabTerm p none
  let et ← Lean.Meta.whnf (← Lean.Meta.inferType ee)
  unless et.getAppFn.isConstOf ``LinearIsometryEquiv && et.getAppArgs.size == 14 do
    throwError "Expected the actual linear isometry equivalence"
  let a := et.getAppArgs
  let lx ← Lean.Meta.getDecLevel a[8]!
  let ly ← Lean.Meta.getDecLevel a[9]!
  return Lean.mkAppN (Lean.mkConst ``inverse_restrict [lx,ly])
    #[a[8]!, a[9]!, a[10]!, a[11]!, a[12]!, a[13]!, ee, pp]

private theorem surjective_of_closed_annihilator {E F : Type*}
    [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : E →L[ℝ] F) (hc : IsClosed (U.range : Set F))
    (hann : ∀ ℓ : F →L[ℝ] ℝ, (∀ x, ℓ (U x) = 0) → ℓ = 0) :
    Function.Surjective U := by
  let R := U.range
  let : IsClosed (R : Set F) := hc
  intro y
  have hy : R.mkQ y = 0 := by
    apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
    intro ℓ
    have hz : ℓ.comp R.mkQL = 0 := by
      apply hann
      intro x
      simp only [ContinuousLinearMap.comp_apply, Submodule.mkQL_apply, Submodule.mkQ_apply]
      exact (congrArg ℓ ((Submodule.Quotient.mk_eq_zero R).mpr
        (show U x ∈ R from ⟨x,rfl⟩))).trans (map_zero ℓ)
    exact congrArg (fun L : F →L[ℝ] ℝ => L y) hz
  exact (Submodule.Quotient.mk_eq_zero R).mp hy

private theorem exists_block {E F Y X P : Type*}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [AddCommMonoid P] [Module ℝ P] [TopologicalSpace P]
    (D : E →L[ℂ] F) (V : X →L[ℝ] (Y →L[ℂ] F))
    (J : E → Y) (r : P →L[ℝ] X) (u : E) (hD : D.IsFredholm) :
    ∃ U : P × E →L[ℝ] F,
      (∀ p v, U (p,v) = D v + V (r p) (J u)) ∧
      IsClosed (U.range : Set F) ∧
      ((∀ ℓ : F →L[ℝ] ℝ, (∀ z, ℓ (U z) = 0) → ℓ = 0) → Function.Surjective U) ∧
      ((∀ ℓ : F →L[ℝ] ℝ, (∀ v, ℓ (D v) = 0) →
        (∀ p, ℓ (V (r p) (J u)) = 0) → ℓ = 0) → Function.Surjective U) := by
  let B : P →L[ℝ] F :=
    (((ContinuousLinearMap.apply ℂ F (J u)).restrictScalars ℝ).comp V).comp r
  let DR := D.restrictScalars ℝ
  let U := B.coprod DR
  have : FiniteDimensional ℂ (F ⧸ D.range) := hD.finite_coker
  have : FiniteDimensional ℝ (F ⧸ D.range) := FiniteDimensional.trans ℝ ℂ _
  have : FiniteDimensional ℝ (F ⧸ DR.range) :=
    (Submodule.Quotient.restrictScalarsEquiv ℝ D.range).symm.finiteDimensional
  have hc : IsClosed (U.range : Set F) := by
    apply Submodule.isClosed_mono_of_finiteDimensional_quotient
      (show IsClosed (DR.range : Set F) from hD.isClosed_range)
    rintro y ⟨v,rfl⟩
    exact ⟨(0,v), by simp [U, DR]⟩
  refine ⟨U, fun _ _ => add_comm _ _, hc, surjective_of_closed_annihilator U hc, ?_⟩
  intro hann y
  let R := U.range
  let : IsClosed (R : Set F) := hc
  have hy : R.mkQ y = 0 := by
    apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
    intro ℓ
    have hz : ℓ.comp R.mkQL = 0 := by
      apply hann
      · intro v
        have hv : D v ∈ R := ⟨(0,v), by simp [U, DR]⟩
        simp only [ContinuousLinearMap.comp_apply, Submodule.mkQL_apply, Submodule.mkQ_apply]
        rw [(Submodule.Quotient.mk_eq_zero R).mpr hv, map_zero]
      · intro p
        have hp : V (r p) (J u) ∈ R := ⟨(p,0), by simp [U, DR, B]⟩
        simp only [ContinuousLinearMap.comp_apply, Submodule.mkQL_apply, Submodule.mkQ_apply]
        rw [(Submodule.Quotient.mk_eq_zero R).mpr hp, map_zero]
    exact congrArg (fun L : F →L[ℝ] ℝ => L y) hz
  exact (Submodule.Quotient.mk_eq_zero R).mp hy

open Bundle Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open MetricComplexCotangent MetricCotangentH4Real MetricCotangentImaginaryH4 Spin4
open scoped Manifold ContDiff Topology
variable    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {g : SmoothRiemannianMetric I M} {ι : Type*} (Q : MetricCoframeCover g ι)
    [I.Boundaryless] [T2Space M] [CompactSpace M] [SigmaCompactSpace M]
    {J : Type*} [Fintype J]
    (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance complexH4NG : NormedAddCommGroup (ComplexH4 Q ρ a b ha hb) :=
  (universalCoulombDict% complexH4NG) Q ρ a b ha hb
private local instance complexH4Module : Module ℝ (ComplexH4 Q ρ a b ha hb) :=
  (universalCoulombDict% complexH4Module) Q ρ a b ha hb
private local instance complexH4NS : NormedSpace ℝ (ComplexH4 Q ρ a b ha hb) :=
  (universalCoulombDict% complexH4NS) Q ρ a b ha hb
private local instance imaginaryH4NG : NormedAddCommGroup (imaginaryH4Subspace Q ρ a b ha hb) :=
  (universalCoulombDict% imaginaryH4NG) Q ρ a b ha hb
private local instance imaginaryH4Module : Module ℝ (imaginaryH4Subspace Q ρ a b ha hb) :=
  (universalCoulombDict% imaginaryH4Module) Q ρ a b ha hb
private local instance imaginaryH4NS : NormedSpace ℝ (imaginaryH4Subspace Q ρ a b ha hb) :=
  (universalCoulombDict% imaginaryH4NS) Q ρ a b ha hb

private local instance realH4NG : NormedAddCommGroup (realH4Subspace Q ρ a b ha hb) :=
  @Submodule.normedAddCommGroup ℝ (ComplexH4 Q ρ a b ha hb) _
    (complexH4NG Q ρ a b ha hb) (complexH4Module Q ρ a b ha hb)
    (realH4Subspace Q ρ a b ha hb)
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance

set_option backward.isDefEq.respectTransparency true in
/-- The genuine Coulomb universal real-linear formula on the original H4/H3 graphs.
Closed range is constructed from the actual named Dirac Fredholm theorem;
only annihilator vanishing is required for the final surjectivity implication. -/
abbrev exists_positive_universal
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {g : SmoothRiemannianMetric I M} (Q : MetricCoframeCover g ι)
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
  {κ : Type*} {C : SpinCCocycle4 I M κ}
  (q : κ → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  [SigmaCompactSpace M] [BoundarylessManifold I M]
  {K : Type*} [Fintype K]
  (η : SmoothPartitionOfUnity K I M Set.univ) (c d : K → M)
  (hc : ∀ k, tsupport (η k) ⊆ (chartAt H (c k)).source)
  (hd : ∀ k, tsupport (η k) ⊆ C.baseSet (C.indexAt (d k)))

    (β : realH4Subspace Q ρ a b ha hb)
    (u : HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) :=
  let D := RoughH4CompletedOperator4.positiveH4Dirac Q ρ a b ha hb q hm hq η c d hc hd β
  let r := storedInverse% (realToImaginaryH4 Q ρ a b ha hb) on (ProCoulomb4.K4 Q ρ a b ha hb)
  @exists_block _ _ _ _ _ _ _ _
    _ (HermitianSectionH3.h3InnerProductSpace
      (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd).toNormedSpace
    ((universalVariationDict% negativeH3RealNormedSpace) η c d hc hd)
    (by exact ⟨fun r z v => Subtype.ext (smul_assoc r z v.val)⟩)
    _ (HermitianSectionH3.h3InnerProductSpace
      (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd).toNormedSpace
    ((universalVariationDict% coefficientNG) Q ρ a b ha hb)
    ((universalVariationDict% coefficientSpace) Q ρ a b ha hb) _ _ _
    D
    (choose_family (Spin4.VariationJointCompletion4.exists_positiveH3_family
      Q ρ a b ha hb q hm hq η c d hc hd))
    (HermitianSectionH4.toH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
    r u
    (RoughH4NamedIndex4.positiveH4Dirac_fredholm_and_index
      Q ρ a b ha hb q hm hq η c d hc hd β).1

end IndexTheory.Index.UniversalDirac4
