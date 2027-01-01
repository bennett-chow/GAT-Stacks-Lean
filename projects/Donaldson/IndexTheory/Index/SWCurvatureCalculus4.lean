import IndexTheory.Index.CompletedDPlus4
import IndexTheory.Index.DeterminantCurvatureVariation4
import IndexTheory.Index.CoulombJointCalculus4
import IndexTheory.Index.SpinorQuadraticDerivativeCompact4
import IndexTheory.Index.SpinorQuadraticCompletedCalculus4
import IndexTheory.Index.QuadraticBilinearCalculus
import IndexTheory.Index.TwoParameterFredholm
import Mathlib.Analysis.Calculus.ContDiff.Operations
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.SWCurvatureCalculus4
open scoped ContDiff
section Ordinary
variable {P E R : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup R] [NormedSpace ℝ R]

private def parameterMap (L : P →L[ℝ] R) (B : E →L[ℝ] E →L[ℝ] R)
    (c : R) (u : E) (x : P × E) : R := B (u+x.2) (u+x.2) - (c + L x.1)

private theorem curvature_contDiff (L : P →L[ℝ] R) (B : E →L[ℝ] E →L[ℝ] R)
    (c : R) (u : E) : ContDiff ℝ ∞ (parameterMap L B c u) :=
  ((QuadraticBilinearCalculus.contDiff_diagonal B).comp
    ((contDiff_const : ContDiff ℝ ∞ (fun _ : P × E => u)).add contDiff_snd)).sub
    ((contDiff_const : ContDiff ℝ ∞ (fun _ : P × E => c)).add (L.contDiff.comp contDiff_fst))

private theorem curvature_hasFDerivAt (L : P →L[ℝ] R)
    (B : E →L[ℝ] E →L[ℝ] R) (hB : ∀ v w, B v w = B w v)
    (c : R) (u : E) (x : P × E) :
    HasFDerivAt (parameterMap L B c u)
      (((2 : ℝ) • B (u+x.2)).comp (ContinuousLinearMap.snd ℝ P E) -
        L.comp (ContinuousLinearMap.fst ℝ P E)) x := by
  have hL := (L.hasFDerivAt.comp x (ContinuousLinearMap.fst ℝ P E).hasFDerivAt).const_add c
  have hq := (QuadraticBilinearCalculus.hasFDerivAt_diagonal B hB (u+x.2)).comp x
    ((ContinuousLinearMap.snd ℝ P E).hasFDerivAt.const_add u)
  exact hq.sub hL

private theorem curvature_derivative_compact_correction (L : P →L[ℝ] R)
    (B : E →L[ℝ] E →L[ℝ] R) (hB : ∀ v w, B v w = B w v)
    (hc : ∀ v, IsCompactOperator ((2 : ℝ) • B v)) (c : R) (u : E) (x : P × E) :
    IsCompactOperator (fderiv ℝ (parameterMap L B c u) x -
      (-L.comp (ContinuousLinearMap.fst ℝ P E))) := by
  rw [(curvature_hasFDerivAt L B hB c u x).fderiv]
  have he : (((2 : ℝ) • B (u+x.2)).comp (ContinuousLinearMap.snd ℝ P E) -
      L.comp (ContinuousLinearMap.fst ℝ P E)) -
        (-L.comp (ContinuousLinearMap.fst ℝ P E)) =
      ((2 : ℝ) • B (u+x.2)).comp (ContinuousLinearMap.snd ℝ P E) := by abel
  rw [he]
  exact (hc (u+x.2)).comp_clm (ContinuousLinearMap.snd ℝ P E)

private def curvatureOnlyMap (L : P →L[ℝ] R) (c : R) (x : P × E) : R :=
  -(c + L x.1)

private theorem curvatureOnly_contDiff (L : P →L[ℝ] R) (c : R) :
    ContDiff ℝ ∞ (curvatureOnlyMap (E := E) L c) :=
  ((contDiff_const : ContDiff ℝ ∞ (fun _ : P × E => c)).add
    (L.contDiff.comp contDiff_fst)).neg

private theorem curvatureOnly_hasFDerivAt (L : P →L[ℝ] R) (c : R) (x : P × E) :
    HasFDerivAt (curvatureOnlyMap L c)
      (-L.comp (ContinuousLinearMap.fst ℝ P E)) x :=
  ((L.hasFDerivAt.comp x (ContinuousLinearMap.fst ℝ P E).hasFDerivAt).const_add c).neg

private theorem curvature_analysis (L : P →L[ℝ] R)
    (B : E →L[ℝ] E →L[ℝ] R) (hB : ∀ v w, B v w = B w v)
    (hc : ∀ v, IsCompactOperator (B v)) (c : R) (u : E) :
    ContDiff ℝ ∞ (parameterMap L B c u) ∧
    ContDiff ℝ ∞ (curvatureOnlyMap (E := E) L c) ∧
    (∀ x, HasFDerivAt (parameterMap L B c u)
      (((2 : ℝ) • B (u+x.2)).comp (ContinuousLinearMap.snd ℝ P E) -
        L.comp (ContinuousLinearMap.fst ℝ P E)) x) ∧
    (∀ x, HasFDerivAt (curvatureOnlyMap L c)
      (-L.comp (ContinuousLinearMap.fst ℝ P E)) x) ∧
    ∀ x, IsCompactOperator (fderiv ℝ (parameterMap L B c u) x -
      fderiv ℝ (curvatureOnlyMap L c) x) := by
  refine ⟨curvature_contDiff L B c u,curvatureOnly_contDiff L c,
    curvature_hasFDerivAt L B hB c u,curvatureOnly_hasFDerivAt L c,?_⟩
  intro x
  rw [(curvatureOnly_hasFDerivAt L c x).fderiv]
  exact curvature_derivative_compact_correction L B hB (fun v => (hc v).smul 2) c u x

private abbrev slice_analysis
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : X →L[ℝ] R) (B : E →L[ℝ] E →L[ℝ] R)
    (hB : ∀ v w, B v w = B w v) (hc : ∀ v, IsCompactOperator (B v))
    (c : R) (e : X ≃ₗᵢ[ℝ] Y) (S : Submodule ℝ Y) (β : X) (u : E) :=
  curvature_analysis
    (D.comp (e.symm.toLinearIsometry.toContinuousLinearMap.comp S.subtypeL))
    B hB hc (c + D β) u

end Ordinary

/- These adapters only assemble ordinary kernel-checked proof applications with
the exact inherited dictionaries already exported by genuine producer types. -/
macro "swCoulombDict%" n:ident : term => do
  let base := Lean.Name.num `_private.IndexTheory.Index.MetricCotangentCoulombH4 0
  return Lean.mkIdent (base ++ `IndexTheory.Index.ProCoulomb4 ++ n.getId)

open Lean Meta Elab Term in
elab "storedSWCurvature% " dt:term " quadratic " bt:term " symmetric " ht:term
    " compact " kt:term " analysis " qt:term " base " jt:term
    " via " et:term " on " pt:term " spaces " ynt:term "," yst:term
    " reference " rt:term " at " xt:term "," ut:term : term => do
  let D ← elabTerm dt none
  let B ← elabTerm bt none
  let hB ← elabTerm ht none
  let hc ← elabTerm kt none
  let hq ← elabTerm qt none
  let hj ← elabTerm jt none
  let e ← elabTerm et none
  let S ← elabTerm pt none
  let yn ← elabTerm ynt none
  let ys ← elabTerm yst none
  let r ← elabTerm rt none
  let beta ← elabTerm xt none
  let u ← elabTerm ut none
  let cq ← instantiateMVars (← inferType hq)
  let cj ← instantiateMVars (← inferType hj)
  unless cq.isAppOfArity ``ContDiff 10 && cj.isAppOfArity ``ContDiff 10 do
    throwError "Expected actual quadratic and named joint smoothness"
  let qa := cq.getAppArgs
  let ja := cj.getAppArgs
  let prod := ja[2]!.getAppArgs
  let ng := ja[3]!.getAppArgs
  let ns := ja[4]!.getAppArgs
  let ety ← whnf (← inferType e)
  unless ety.isAppOfArity ``LinearIsometryEquiv 14 do
    throwError "Expected SAME actual real-imaginary H4 isometry"
  let Y := ety.getAppArgs[9]!
  let ue ← getDecLevel qa[2]!
  let ur ← getDecLevel qa[5]!
  let ux ← getDecLevel prod[0]!
  let uy ← getDecLevel Y
  return mkAppN (mkConst ``slice_analysis [ue,ur,ux,uy])
    #[qa[2]!,qa[5]!,qa[3]!,qa[4]!,qa[6]!,qa[7]!,
      prod[0]!,Y,ng[2]!,ns[6]!,yn,ys,D,B,hB,hc,r,e,S,beta,u]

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

/-- The genuine reference determinant curvature in the SAME closed original H3 target. -/
def referenceCurvature :
    allChartRange (F := C6) (V := (complexCore C).Fiber)
      I g ρ a b ha hb imaginarySelfDual :=
  ⟨HermitianSectionH3.smoothEmbeddingH3 (F := C6) (V := (complexCore C).Fiber)
      I g ρ a b ha hb
      (projectSection C (fromComplexForm C g q hm hq (determinantCurvatureSection C))),
    projectSection_mem_allChartRange C g ρ a b ha hb _⟩


variable {κ : Type*} (Q : MetricComplexCotangent.MetricCoframeCover g κ)
  {J₀ : Type*} [Fintype J₀]
  (σ : SmoothPartitionOfUnity J₀ I M Set.univ) (a₀ b₀ : J₀ → M)
  (ha₀ : ∀ j, tsupport (σ j) ⊆ (chartAt H (a₀ j)).source)
  (hb₀ : ∀ j, tsupport (σ j) ⊆
    (trivializationAt MetricComplexCotangent.C4 Q.complexCore.Fiber (b₀ j)).baseSet)

/-- Actual F1=q(psi)-F_A^+ on the genuine K4 affine slice is smooth and its
derivative is the actual compact quadratic correction of the curvature derivative. -/
abbrev positive_parameter_calculus
    (β : MetricCotangentH4Real.realH4Subspace Q σ a₀ b₀ ha₀ hb₀)
    (u : HermitianSectionH4.H4 (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  storedSWCurvature%
    ((CompletedDPlus4.exists_unique_completed_dPlus
      C g q hm hq Q σ a₀ b₀ ha₀ hb₀ ρ a b ha hb).choose_spec.2.choose)
    quadratic ((QuadraticCompletedRange4.exists_unique_closedPolarizationH3
      (C := C) g q hm hq ρ a b ha hb).choose_spec.2.choose)
    symmetric ((QuadraticCompletedRange4.exists_unique_closedPolarizationH3
      (C := C) g q hm hq ρ a b ha hb).choose_spec.2.choose_spec.1.2.2)
    compact ((QuadraticDerivativeCompact4.factorization_and_compactness
      (C := C) g q hm hq ρ a b ha hb).2)
    analysis ((QuadraticCompletedCalculus4.quadratic_analysis
      (C := C) g q hm hq ρ a b ha hb).1)
    base ((InferredJointAffine4.positive_joint_calculus
      Q σ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb).1)
    via (MetricCotangentImaginaryH4.realToImaginaryH4 Q σ a₀ b₀ ha₀ hb₀)
    on (ProCoulomb4.K4 Q σ a₀ b₀ ha₀ hb₀)
    spaces ((swCoulombDict% imaginaryH4NG) Q σ a₀ b₀ ha₀ hb₀),
      ((swCoulombDict% imaginaryH4NS) Q σ a₀ b₀ ha₀ hb₀)
    reference (referenceCurvature C g q hm hq ρ a b ha hb)
    at β, u

end IndexTheory.Index.SWCurvatureCalculus4
#lint- only unusedArguments simpNF synTaut
