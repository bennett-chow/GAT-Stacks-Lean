/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.CanonicalComplexCovectorHeat.Support.CanonicalComplexCovectorHeatProofGenericNormalization

/-! Whole-proof implementation SOURCE; no frontend has been allocated yet.
Normalize the actual physical maps on their existing real structures. In particular,
we do not replace the inherited real graph module by an unproved scalar restriction. -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorOriginal
open DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatOriginal
open scoped Manifold ContDiff Topology InnerProductSpace RealInnerProductSpace
namespace DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatProof

open Lean Elab Term in
/-- Assemble an ordinary fully explicit theorem application from independently elaborated
arguments. This avoids repeated backward elaboration of the physical quotient dictionaries;
the resulting term and every argument are still checked by the kernel. -/
elab "heat_exact_app% " f:ident " [" xs:term,* "]" : term => do
  let fn ← elabTerm (← `(@$f)) none
  let args ← xs.getElems.mapM fun x => elabTerm x none
  return mkAppN fn args

open Lean Elab Term Meta in
/-- Assemble only ordinary Exists/And constructors and the six already checked physical
normalization theorems, using the literal goal parameters. No mathematical evidence is
created by this elaborator: the complete resulting expression is kernel checked. -/
elab "assemble_physical_normalization% " q:term ", " hf:term ", " c:term ", " hg:term :
    term <= expectedType => do
  let outer ← whnf expectedType
  let first := outer.getAppArgs
  unless outer.isAppOf ``Exists && first.size == 2 && first[1]!.isLambda do
    throwError "expected the literal first normalization witness"
  let inner := first[1]!.bindingBody!
  let second := inner.getAppArgs
  unless inner.isAppOf ``Exists && second.size == 2 && second[1]!.isLambda do
    throwError "expected the literal second normalization witness"
  let native := second[1]!.bindingBody!
  let .const name levels := native.getAppFn | throwError "expected NormalizationLaws"
  unless name == ``CanonicalComplexCovectorHeatOriginal.NormalizationLaws do
    throwError "expected the original complete normalization law"
  let a := native.getAppArgs
  unless a.size == 22 do throwError "unexpected normalization argument count {a.size}"
  let qv ← elabTerm q none
  let hfv ← elabTerm hf none
  let cv ← elabTerm c none
  let hgv ← elabTerm hg none
  let baseArgs :=  a.extract 0 10
  let mass := baseArgs ++ #[a[10]!, a[11]!, a[12]!, a[13]!, qv, a[14]!, hfv]
  let domain := baseArgs ++ #[a[10]!, a[12]!, a[13]!, a[14]!, a[15]!, cv,
    a[16]!, a[17]!, a[18]!, a[19]!, hgv]
  let both := mass ++ #[a[15]!, cv, a[16]!, a[17]!, a[18]!, a[19]!, hgv]
  let t := mkAppN (mkConst ``physicalNormalization levels) mass
  let v := mkAppN (mkConst ``domainNormalization levels) domain
  let proofs := #[mkAppN (mkConst ``physicalNormalization_apply levels) mass,
    mkAppN (mkConst ``domainNormalization_apply levels) domain,
    mkAppN (mkConst ``physicalNormalization_J levels) mass,
    mkAppN (mkConst ``domainNormalization_J levels) domain,
    mkAppN (mkConst ``domainNormalization_mass levels) both,
    mkAppN (mkConst ``domainNormalization_energy levels) domain]
  let innerActual ← whnf (first[1]!.beta #[t])
  let ia := innerActual.getAppArgs
  let mut target := ia[1]!.beta #[v]
  let mut frames : Array (Expr × Expr) := #[]
  for _ in [:5] do
    target ← whnf target
    unless target.isAppOf ``And do throwError "expected the six original conjunction clauses"
    let args := target.getAppArgs
    frames := frames.push (args[0]!, args[1]!)
    target := args[1]!
  let mut proof := proofs[5]!
  for i in (List.range 5).reverse do
    let (left, right) := frames[i]!
    proof := mkAppN (mkConst ``And.intro) #[left, right, proofs[i]!, proof]
  let .const _ il := innerActual.getAppFn | throwError "expected inner Exists"
  proof := mkAppN (mkConst ``Exists.intro il) #[ia[0]!, ia[1]!, v, proof]
  let .const _ ol := outer.getAppFn | throwError "expected outer Exists"
  return mkAppN (mkConst ``Exists.intro ol) #[first[0]!, first[1]!, t, proof]

section Geometry
universe uE uM
variable {E : Type uE} [eN : NormedAddCommGroup E] [eC : NormedSpace ℂ E]
  [eF : FiniteDimensional ℂ E] {M : Type uM} [mT : TopologicalSpace M]
  [mC : ChartedSpace E M] [mI : IsManifold 𝓘(ℂ, E) ∞ M]
  [mH : T2Space M] [mS : SigmaCompactSpace M]
/-- The inherited real structure on the same carrier, scoped to this proof. -/
local instance assemblyRealManifold : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
/-- The inherited real structure on the same carrier, scoped to this proof. -/
local instance assemblyRealPhysicalSpace (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    [NormedAddCommGroup (QL2 g)] [InnerProductSpace ℂ (QL2 g)] : NormedSpace ℝ (QL2 g) :=
  NormedSpace.restrictScalars ℝ ℂ _

variable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
  (hg : CanonicalCovectorJOriginal.IsKahler g)
  [qN : NormedAddCommGroup (QL2 g)] [qI : InnerProductSpace ℂ (QL2 g)]
  (Q : CanonicalCovectorJOriginal.PhysicalL2 g ≃ QL2 g) (F : PhysicalMap g)
  (hF : L2Laws g hg Q F)

variable (B : CoreMaps g)
  (C : CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M) →ₗ[ℝ]
    CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M))
  (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B)
  [gI : InnerProductSpace ℂ (complexGraphDomain B)]
  (K : graphDomain B ≃L[ℝ] complexGraphDomain B)
  (P : complexGraphDomain B →L[ℂ] QL2 g) (hG : GraphLaws g F B C H K P)

include Q C hF hG in
/-- All six original normalization clauses follow from the same unnormalized physical
maps and the actual factor-two energy law, with no change of carrier or dictionary. -/
theorem normalization_exists :
    ∃ (T : CovectorL2 g ≃ₗᵢ[ℝ] QL2 g)
      (V : graphDomain B ≃ₗᵢ[ℝ] complexGraphDomain B),
      @NormalizationLaws E eN eC eF M mT mC mI mH mS
      g hg qN qI F B H gI K P T V := by
  exact assemble_physical_normalization% Q, hF, C, hG

end Geometry
end DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatProof
