import IndexTheory.Index.SWCurvatureFredholm4
import IndexTheory.Index.UniversalSecondCountable4
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.SWCommonRegularValues4
open Set Topology Filter
open scoped ContDiff
open LevelSetFredholmCriticalValues
private theorem common_parameters {P E F Z : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (hcZ : CompleteSpace Z) (hcPE : CompleteSpace (P × E))
    (hsc : SecondCountableTopology (P × E))
    (G : P × E → F) (u : E) (hG : ContDiff ℝ ∞ G)
    (f1 f2 : P × E → Z) (h1 : ContDiff ℝ ∞ f1) (h2 : ContDiff ℝ ∞ f2)
    (hsplit : ∀ x : P × E, u+x.2 ≠ 0 → G x = 0 →
      ∃ S : F →L[ℝ] P × E, (fderiv ℝ G x).comp S = ContinuousLinearMap.id ℝ F)
    (hfred1 : ∀ x : P × E, u+x.2 ≠ 0 → G x = 0 →
      (restrictedDerivative G f1 x).IsFredholm)
    (hfred2 : ∀ x : P × E, u+x.2 ≠ 0 → G x = 0 →
      (restrictedDerivative G f2 x).IsFredholm) :
    IsOpen {x : P × E | u+x.2 ≠ 0} ∧
      IsMeagre (criticalValuesWithin G f1 {x | u+x.2 ≠ 0} 0) ∧
      IsMeagre (criticalValuesWithin G f2 {x | u+x.2 ≠ 0} 0) ∧
      regularValuesWithin G f1 {x | u+x.2 ≠ 0} 0 ∩
        regularValuesWithin G f2 {x | u+x.2 ≠ 0} 0 ∈ residual Z ∧
      ∀ W : Set Z, IsOpen W → W.Nonempty → ∃ z ∈ W,
        (∀ x : P × E, u+x.2 ≠ 0 → G x = 0 → f1 x = z →
          Function.Surjective (restrictedDerivative G f1 x)) ∧
        (∀ x : P × E, u+x.2 ≠ 0 → G x = 0 → f2 x = z →
          Function.Surjective (restrictedDerivative G f2 x)) := by
  let := hcZ
  let := hcPE
  let := hsc
  have ho : IsOpen {x : P × E | u+x.2 ≠ 0} :=
    isOpen_ne.preimage (continuous_const.add continuous_snd)
  refine ⟨ho,isMeagre_criticalValuesWithin ho hG.contDiffOn h1.contDiffOn hsplit hfred1,
    isMeagre_criticalValuesWithin ho hG.contDiffOn h2.contDiffOn hsplit hfred2,
    common_regularValuesWithin_mem_residual ho hG.contDiffOn h1.contDiffOn h2.contDiffOn
      hsplit hfred1 hfred2,?_⟩
  intro W hW hne
  exact exists_common_regularValue_open ho hG.contDiffOn h1.contDiffOn h2.contDiffOn
    hsplit hfred1 hfred2 hW hne

/- The remaining actual T3 and its inverse identities are retained as binders.
All Sard inputs are assembled from actual producer proofs and exact structures.
The first-projection and splitting exports have the identical 37-argument geometric
telescope, checked in split-types02. Reusing the explicit argument array avoids
expensive elaboration of the splitting abbreviation; the complete resulting
application is still checked by the kernel. -/
open Lean Meta Elab Term in
elab "storedCommonSard% " ct:term " on " gt:term " spinor " ut:term
    " split " st:term " indices " it:term " complete " zt:term "," xt:term
    " countable " qt:term : term => do
  let hc ← elabTerm ct none
  let hg ← elabTerm gt none
  let u ← elabTerm ut none
  let splitSeed ← elabTerm st none
  unless splitSeed.getAppFn.isConstOf ``UniversalFirstParameter4.positive_first_projection_at_all_points do
    throwError "Expected actual first-projection application with the exact common geometric telescope"
  let hs := mkAppN (mkConst ``UniversalAllPoints4.positive_fderiv_split_at_all_points
    splitSeed.getAppFn.constLevels!) splitSeed.getAppArgs
  let hi ← elabTerm it none
  let cz ← elabTerm zt none
  let cx ← elabTerm xt none
  let cq ← elabTerm qt none
  let ty ← whnf (← inferType hc)
  unless ty.isAppOfArity ``And 2 do throwError "Expected actual curvature calculus"
  let c1 := ty.getAppArgs[0]!
  let rest := ty.getAppArgs[1]!
  let c2 := rest.getAppArgs[0]!
  let h1 := mkAppN (mkConst ``And.left) #[c1,rest,hc]
  let hr := mkAppN (mkConst ``And.right) #[c1,rest,hc]
  let h2 := mkAppN (mkConst ``And.left) #[c2,rest.getAppArgs[1]!,hr]
  let cg ← instantiateMVars (← inferType hg)
  unless c1.isAppOfArity ``ContDiff 10 && c2.isAppOfArity ``ContDiff 10 &&
      cg.isAppOfArity ``ContDiff 10 do throwError "Expected SAME actual smooth maps"
  let a1 := c1.getAppArgs
  let a2 := c2.getAppArgs
  let ag := cg.getAppArgs
  let prod := ag[2]!.getAppArgs
  let ng := ag[3]!.getAppArgs
  let ns := ag[4]!.getAppArgs
  let up ← getDecLevel prod[0]!
  let ue ← getDecLevel prod[1]!
  let uf ← getDecLevel ag[5]!
  let uz ← getDecLevel a1[5]!
  forallTelescopeReducing (← inferType hi) fun xs conclusion => do
    unless xs.size == 6 && conclusion.isAppOfArity ``And 2 do
      throwError "Expected actual T3, two inverse identities, point and two level hypotheses"
    let t1 := conclusion.getAppArgs[0]!
    let t2 := conclusion.getAppArgs[1]!
    let hv := mkAppN hi xs
    let hf1 := mkAppN (mkConst ``And.left) #[t1,t2,hv]
    let hv2 := mkAppN (mkConst ``And.right) #[t1,t2,hv]
    unless t2.isAppOfArity ``And 2 do throwError "Expected both actual Fredholm derivatives"
    let hf2 := mkAppN (mkConst ``And.left) #[t2.getAppArgs[0]!,t2.getAppArgs[1]!,hv2]
    let hfred1 ← mkLambdaFVars xs[3:] hf1
    let hfred2 ← mkLambdaFVars xs[3:] hf2
    let result := mkAppN (mkConst ``common_parameters [up,ue,uf,uz])
      #[prod[0]!,prod[1]!,ag[5]!,a1[5]!,ng[2]!,ns[6]!,ng[3]!,ns[7]!,
        ag[6]!,ag[7]!,a1[6]!,a1[7]!,cz,cx,cq,ag[9]!,u,hg,a1[9]!,a2[9]!,h1,h2,hs,
        hfred1,hfred2]
    mkLambdaFVars xs[:3] result

open Bundle Set DifferentialGeometry
open Spin4 Spin4.VariationWeitzenbock4 Spin4.DeterminantCurvatureDescent4
open DeterminantCurvatureVariation4 SmoothDPlus4
open MetricComplexTwoForm4 MetricSelfDualSmoothProjection4
open MetricTwoFormRange4 HermitianSectionH3ClosedRange
open scoped Manifold ContDiff
local notation "R4" => EuclideanSpace ℝ (Fin 4)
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

variable {κ : Type*} (Q : MetricComplexCotangent.MetricCoframeCover g κ)
  {J₀ : Type*} [Fintype J₀]
  (σ : SmoothPartitionOfUnity J₀ I M Set.univ) (a₀ b₀ : J₀ → M)
  (ha₀ : ∀ j, tsupport (σ j) ⊆ (chartAt H (a₀ j)).source)
  (hb₀ : ∀ j, tsupport (σ j) ⊆
    (trivializationAt MetricComplexCotangent.C4 Q.complexCore.Fiber (b₀ j)).baseSet)

/-- The two SAME actual closed-target curvature maps have common regular
parameters in every nonempty open Z3 set, conditional on the displayed genuine
Hodge inverse. Their critical images are meagre on the SAME nonzero Dirac level.
No global quotient atlas, nonempty parameter fiber or nonlinear compactness is
assumed or concluded. -/
abbrev positive_common_regular_parameters_of_hodge_inverse
    (β : MetricCotangentH4Real.realH4Subspace Q σ a₀ b₀ ha₀ hb₀)
    (u : HermitianSectionH4.H4 (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g ρ a b ha hb) [ConnectedSpace M] :=
  storedCommonSard%
    (SWCurvatureCalculus4.positive_parameter_calculus
      C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ β u)
    on ((CoulombJointCalculus4.positive_coulomb_joint_calculus
      Q σ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb β u).1)
    spinor u
    split (UniversalFirstParameter4.positive_first_projection_at_all_points
      Q σ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb β u)
    indices (SWCurvatureFredholm4.positive_parameter_indices_of_hodge_inverse
      C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ β u)
    complete (SWCurvatureFredholm4.targetComplete C g ρ a b ha hb),
      (CoulombBanach4.K4PositiveH4ProductCompleteSpace
        Q σ a₀ b₀ ha₀ hb₀ C ρ a b ha hb)
    countable (UniversalSecondCountable4.K4PositiveH4_secondCountable
      Q σ a₀ b₀ ha₀ hb₀ C ρ a b ha hb)
end IndexTheory.Index.SWCommonRegularValues4
#lint- only unusedArguments simpNF synTaut
