import IndexTheory.Index.CompletedBoundedParameters4
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.CompletedCurvatureFamilies4
open CompletedSWSpinorBound4
private def lowered_submodule_hom {Z V : Type*}
    [AddCommGroup Z] [Module ℝ Z] [AddCommGroup V]
    (R : Submodule ℝ Z) (i : Z →+ V) : R →+ V := i.comp R.subtype.toAddMonoidHom
private theorem actual_operators_bound {A E R V F : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedAddCommGroup V]
    (B : E →L[ℝ] E →L[ℝ] R) (d : A →L[ℝ] R) (r : R) (j : R →+ V)
    (D : A × E → F) (zeroF : F)
    (h : ∀ L : ℝ, 0 ≤ L → ∃ K : ℝ, 0 ≤ K ∧ ∀ η, ‖j η‖≤L → ∀ a s,
      D (a,s)=zeroF → B s s-(r+d a)=η → ‖j (B s s)‖≤K) :
    ∀ L : ℝ, 0 ≤ L → ∃ K : ℝ, 0 ≤ K ∧ ∀ η, ‖j η‖≤L → ∀ a s,
      D (a,s)=zeroF → B s s-(r+d a)=η →
      ‖j (B s s)‖≤K ∧ ‖j (r+d a)‖≤K ∧ ‖j (d a)‖≤K :=
  ResidualBoundedParameters.simultaneous_on_parameter_ball (fun s => B s s) d r j D zeroF h

private theorem actual_affine_bound {A E R V F P : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedAddCommGroup V]
    (B : E →L[ℝ] E →L[ℝ] R) (d : A →L[ℝ] R) (r : R) (j : R →+ V)
    (D : A × E → F) (zeroF : F)
    (h : ∀ L : ℝ, 0 ≤ L → ∃ K : ℝ, 0 ≤ K ∧ ∀ η, ‖j η‖≤L → ∀ a s,
      D (a,s)=zeroF → B s s-(r+d a)=η →
      ‖j (B s s)‖≤K ∧ ‖j (r+d a)‖≤K ∧ ‖j (d a)‖≤K)
    (J : P → A) (β : A) (u : E) :
    ∀ L : ℝ, 0 ≤ L → ∃ K : ℝ, 0 ≤ K ∧ ∀ η, ‖j η‖≤L → ∀ x : P × E,
      D (β+J x.1,u+x.2)=zeroF → B (u+x.2) (u+x.2)-((r+d β)+d (J x.1))=η →
      ‖j (B (u+x.2) (u+x.2))‖≤K ∧ ‖j ((r+d β)+d (J x.1))‖≤K ∧ ‖j (d (J x.1))‖≤K :=
  ResidualBoundedParameters.affine_simultaneous_on_parameter_ball (fun s => B s s) d r j D zeroF h
    (fun a b => map_add d a b) J β u

open Lean Meta Elab Term in
elab "originalAffineCurvatureFamily% " ht:term " inclusion " jt:term
    " base " bt:term " spinor " ut:term : term => do
  let h ← elabTerm ht none
  let j ← elabTerm jt none
  let b ← elabTerm bt none
  let u ← elabTerm ut none
  let raw ← whnf h
  unless raw.isAppOfArity ``actual_operators_bound 19 do
    throwError "Expected the proved original simultaneous curvature bound"
  let a := raw.getAppArgs
  let jt ← instantiateMVars (← inferType j)
  unless jt.isForall do throwError "Expected original Coulomb inclusion"
  let P := jt.bindingDomain!
  return mkAppN (mkConst ``actual_affine_bound
    [← getDecLevel a[0]!,← getDecLevel a[1]!,← getDecLevel a[2]!,
      ← getDecLevel a[3]!,← getDecLevel a[4]!,← getDecLevel P])
    (a[:5].toArray ++ #[P] ++ a[5:18].toArray ++ #[h,j,b,u])

open Lean Meta Elab Term in
elab "originalCurvatureFamily% " ht:term " quadratic " bt:term " linear " dt:term
    " reference " rt:term " calculus " qt:term " inclusion " it:term : term => do
  let h ← elabTerm ht none
  let B ← elabTerm bt none
  let d ← elabTerm dt none
  let r ← elabTerm rt none
  let hq ← elabTerm qt none
  let i ← elabTerm it none
  let raw ← whnf h
  unless raw.isAppOfArity ``ResidualBoundedParameters.uniform_on_parameter_ball 19 do
    throwError "Expected the proved actual full-field quadratic bound"
  let hf := raw.getAppArgs
  let bty ← instantiateMVars (← inferType B)
  let dty ← instantiateMVars (← inferType d)
  let qty ← instantiateMVars (← inferType hq)
  unless bty.isAppOfArity ``ContinuousLinearMap 13 && dty.isAppOfArity ``ContinuousLinearMap 13 &&
      qty.isAppOfArity ``ContDiff 10 do throwError "Expected the exact selected original operators"
  let ba := bty.getAppArgs
  let da := dty.getAppArgs
  let qa := qty.getAppArgs
  let A := da[5]!
  let E := ba[5]!
  let R := da[8]!
  let V := hf[4]!
  let F := hf[2]!
  let na := da[7]!.getAppArgs[1]!.getAppArgs[1]!
  let sa := da[11]!.getAppArgs[4]!
  let ne := ba[7]!.getAppArgs[1]!.getAppArgs[1]!
  let se := ba[11]!.getAppArgs[4]!
  let nr := qa[6]!
  let sr := qa[7]!
  unless nr.isAppOfArity ``Submodule.normedAddCommGroup 6 do
    throwError "Expected the literal closed curvature range norm"
  let sub := nr.getAppArgs
  let Z := sub[1]!
  let gz := mkAppN (mkConst ``NormedAddCommGroup.toAddCommGroup [← getDecLevel Z]) #[Z,sub[3]!]
  let gv := mkAppN (mkConst ``NormedAddCommGroup.toAddCommGroup [← getDecLevel V]) #[V,hf[8]!]
  let j := mkAppN (mkConst ``lowered_submodule_hom [← getDecLevel Z,← getDecLevel V])
    #[Z,V,gz,sub[4]!,gv,sub[5]!,i]
  let zf := mkAppN (mkConst ``Zero.zero [← getDecLevel F]) #[F,hf[7]!]
  return mkAppN (mkConst ``actual_operators_bound
    [← getDecLevel A,← getDecLevel E,← getDecLevel R,← getDecLevel V,← getDecLevel F])
    #[A,E,R,V,F,na,sa,ne,se,nr,sr,hf[8]!,B,d,r,j,hf[12]!,zf,h]

open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open Spin4 Spin4.VariationWeitzenbock4 Spin4.QuadraticCompletedRange4
open MetricComplexTwoForm4 MetricTwoFormRange4 HermitianSectionH3ClosedRange
open SmoothSWSpinorCoercivity4
open scoped Manifold ContDiff Topology
local notation "R4" => EuclideanSpace ℝ (Fin 4)
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
private local instance : NormedAddCommGroup C6 :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℂ (Fin 6)))
private local instance : InnerProductSpace ℂ C6 :=
  inferInstanceAs (InnerProductSpace ℂ (EuclideanSpace ℂ (Fin 6)))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  [SigmaCompactSpace M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
  {κ : Type*} (Q : MetricComplexCotangent.MetricCoframeCover g κ)
  {J₀ : Type*} [Fintype J₀]
  (σ : SmoothPartitionOfUnity J₀ I M Set.univ) (a₀ b₀ : J₀ → M)
  (ha₀ : ∀ j, tsupport (σ j) ⊆ (chartAt H (a₀ j)).source)
  (hb₀ : ∀ j, tsupport (σ j) ⊆
    (trivializationAt MetricComplexCotangent.C4 Q.complexCore.Fiber (b₀ j)).baseSet)
private local instance exteriorFiberNormed : ∀ x, NormedAddCommGroup ((complexCore C).Fiber x) :=
  fun x => MetricComplexTwoForm4.fiberNormedAddCommGroup C x
private local instance exteriorFiberInner : ∀ x, InnerProductSpace ℂ ((complexCore C).Fiber x) :=
  fun x => MetricComplexTwoForm4.fiberInnerProductSpace C x
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : NeZero (Module.finrank ℝ R4) := ⟨by simp⟩

local notation "A4" => MetricCotangentH4Real.realH4Subspace Q σ a₀ b₀ ha₀ hb₀
local notation "P4" => HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
local notation "N3" => HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
local notation "Z3" => HermitianSectionH3.H3 (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb
/-- Genuine uniform L2 bounds for the selected quadratic, perturbed positive
curvature, and actual completed d-plus simultaneously on every original full H4 SW fiber in a physical L2 parameter ball. -/
abbrev uniform_quadratic_curvature_dPlus_family_bound :=
  originalCurvatureFamily%
    (CompletedBoundedParameters4.uniform_quadratic_bound_on_parameter_ball
      C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀)
    quadratic (polarizationH3Closed g q hm hq ρ a b ha hb)
    linear ((CompletedDPlus4.exists_unique_completed_dPlus C g q hm hq Q σ a₀ b₀ ha₀ hb₀
      ρ a b ha hb).choose_spec.2.choose)
    reference (SWCurvatureCalculus4.referenceCurvature C g q hm hq ρ a b ha hb)
    calculus ((QuadraticCompletedCalculus4.quadratic_analysis (C := C) g q hm hq ρ a b ha hb).1)
    inclusion ((HermitianSectionH3.inclusion (F := C6) (V := (complexCore C).Fiber)
      I g ρ a b ha hb).toLinearMap.toAddMonoidHom)
/-- Simultaneous quadratic, perturbed-curvature, and Coulomb-displacement
completed-d-plus L2 bounds on the literal original affine H4 family over a physical L2 parameter ball. -/
abbrev uniform_coulomb_quadratic_curvature_dPlus_family_bound (β : A4) (u : P4) :=
  originalAffineCurvatureFamily%
    (uniform_quadratic_curvature_dPlus_family_bound C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀)
    inclusion (fun κ : ProCoulomb4.K4 Q σ a₀ b₀ ha₀ hb₀ =>
      (MetricCotangentImaginaryH4.realToImaginaryH4 Q σ a₀ b₀ ha₀ hb₀).symm κ.1)
    base β spinor u
end IndexTheory.Index.CompletedCurvatureFamilies4
#lint- only unusedArguments simpNF synTaut
