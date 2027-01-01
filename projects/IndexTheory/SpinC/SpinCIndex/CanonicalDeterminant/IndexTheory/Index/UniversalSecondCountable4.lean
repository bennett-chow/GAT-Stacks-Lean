import SpinCIndex.CanonicalDeterminant.IndexTheory.Index.HermitianFiniteSecondCountable4
import SpinCIndex.CanonicalDeterminant.IndexTheory.Index.CoulombBanach4
import SpinCIndex.CanonicalDeterminant.IndexTheory.Index.CoulombJointCalculus4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.UniversalSecondCountable4
private theorem subtype_countable {X : Type*} [TopologicalSpace X]
    (h : SecondCountableTopology X) (s : Set X) : SecondCountableTopology s := by
  let := h
  infer_instance
private theorem product_countable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : SecondCountableTopology X) (hY : SecondCountableTopology Y) :
    SecondCountableTopology (X × Y) := by
  let := hX
  let := hY
  infer_instance
private theorem all_subtypes_countable {X : Type*} [TopologicalSpace X]
    (h : SecondCountableTopology X) : ∀ s : Set X, SecondCountableTopology s := by
  let := h
  intro s
  infer_instance
open Lean Meta Elab Term in
elab "storedSubsetCountable% " ht:term " using " ct:term : term => do
  let h ← elabTerm ht none
  let c ← elabTerm ct none
  let ht ← inferType h
  let ct ← inferType c
  unless ht.isAppOfArity ``SecondCountableTopology 2 && ct.isAppOfArity ``CompleteSpace 2 do
    throwError "Expected actual countability and complete subtype"
  let st ← whnf ct.getAppArgs[0]!
  unless st.isAppOfArity ``Subtype 2 do throwError "Expected literal original closed subtype"
  let ha := ht.getAppArgs
  let u ← getDecLevel ha[0]!
  return mkAppN (mkConst ``subtype_countable [u]) #[ha[0]!,ha[1]!,h,st.getAppArgs[1]!]
open Lean Meta Elab Term in
elab "storedProductCountable% " xt:term " and " yt:term : term => do
  let x ← elabTerm xt none
  let y ← elabTerm yt none
  let tx ← inferType x
  let ty ← inferType y
  unless tx.isAppOfArity ``SecondCountableTopology 2 && ty.isAppOfArity ``SecondCountableTopology 2 do
    throwError "Expected actual factor topologies"
  let xa := tx.getAppArgs
  let ya := ty.getAppArgs
  let u ← getDecLevel xa[0]!
  let v ← getDecLevel ya[0]!
  return mkAppN (mkConst ``product_countable [u,v]) #[xa[0]!,ya[0]!,xa[1]!,ya[1]!,x,y]
open Lean Meta Elab Term in
elab "storedAllSubtypesCountable% " ht:term : term => do
  let h ← elabTerm ht none
  let ht ← inferType h
  unless ht.isAppOfArity ``SecondCountableTopology 2 do throwError "Expected actual product topology"
  let ha := ht.getAppArgs
  let u ← getDecLevel ha[0]!
  return mkAppN (mkConst ``all_subtypes_countable [u]) #[ha[0]!,ha[1]!,h]
private theorem nonzero_level {P E F : Type*} [TopologicalSpace (P × E)]
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    (h : SecondCountableTopology (P × E)) (u : E) (f : P × E → F) :
    SecondCountableTopology {x // u + x.2 ≠ 0 ∧ f x = 0} :=
  subtype_countable h {x | u + x.2 ≠ 0 ∧ f x = 0}
open Lean Meta Elab Term in
elab "storedNonzeroLevel% " ht:term " against " ct:term " at " ut:term : term => do
  let h ← elabTerm ht none
  let c ← elabTerm ct none
  let u ← elabTerm ut none
  let ht ← inferType h
  unless ht.isAppOfArity ``SecondCountableTopology 2 do throwError "Expected actual domain topology"
  let ct ← whnf (← inferType c)
  unless ct.isAppOfArity ``And 2 do throwError "Expected actual joint calculus"
  let cd := ct.getAppArgs[0]!
  unless cd.isAppOfArity ``ContDiff 10 do throwError "Expected actual named-family smoothness"
  let ca := cd.getAppArgs
  let ng := ca[3]!.getAppArgs
  let prod := ht.getAppArgs[0]!
  unless prod.isAppOfArity ``Prod 2 do throwError "Expected original Coulomb and spinor product"
  let pa := prod.getAppArgs
  let up ← getDecLevel pa[0]!
  let ue ← getDecLevel pa[1]!
  let uf ← getDecLevel ca[5]!
  return mkAppN (mkConst ``nonzero_level [up,ue,uf])
    #[pa[0]!,pa[1]!,ca[5]!,ht.getAppArgs[1]!,ng[3]!,ca[6]!,h,u,ca[9]!]
open Bundle Set MeasureTheory DifferentialGeometry Spin4
open MetricComplexCotangent MetricCotangentH4Real MetricCotangentImaginaryH4
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {g : SmoothRiemannianMetric I M} (Q : MetricCoframeCover g ι)
  [I.Boundaryless] [T2Space M] [CompactSpace M] [SigmaCompactSpace M]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [SigmaCompactSpace M] in
/-- The SAME imaginary H4 coefficient space inherits second countability from
its actual complex graph. No Hodge or scalar-product identification is used. -/
theorem imaginaryH4_secondCountable :
    SecondCountableTopology (imaginaryH4Subspace Q ρ a b ha hb) := by
  let := HermitianFiniteSecondCountable4.originalH4_secondCountable
    (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb
  exact TopologicalSpace.Subtype.secondCountableTopology _

/-- The literal kernel of the existing imaginary codifferential, with its
original inherited norm and topology. -/
abbrev K4_secondCountable :=
  storedSubsetCountable% (imaginaryH4_secondCountable Q ρ a b ha hb)
    using (CoulombBanach4.K4CompleteSpace Q ρ a b ha hb)

variable {κ : Type*} (C : SpinCCocycle4 I M κ)
  {K : Type*} [Fintype K]
  (η : SmoothPartitionOfUnity K I M Set.univ) (c d : K → M)
  (hc : ∀ k, tsupport (η k) ⊆ (chartAt H (c k)).source)
  (hd : ∀ k, tsupport (η k) ⊆ C.baseSet (C.indexAt (d k)))

/-- The genuine Coulomb/positive-spinor universal domain, with its default
product topology and original factor norms, is second countable. -/
abbrev K4PositiveH4_secondCountable :=
  storedProductCountable% (K4_secondCountable Q ρ a b ha hb) and
    (HermitianFiniteSecondCountable4.originalH4_secondCountable
      (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)

/-- Every actual level or nonzero-level subtype keeps the induced topology of
that same universal domain; this does not assert a manifold structure. -/
abbrev K4PositiveH4_subtypes_secondCountable :=
  storedAllSubtypesCountable% (K4PositiveH4_secondCountable Q ρ a b ha hb C η c d hc hd)
/-- The actual nonzero named-Dirac zero level in the SAME shifted Coulomb/H4
product has its original induced second-countable topology. -/
abbrev positive_nonzero_named_kernel_level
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
  storedNonzeroLevel% (UniversalSecondCountable4.K4PositiveH4_secondCountable
    Q ρ a b ha hb C η c d hc hd) against
    (CoulombJointCalculus4.positive_coulomb_joint_calculus Q ρ a b ha hb q hm hq η c d hc hd β u) at u
end IndexTheory.Index.UniversalSecondCountable4
