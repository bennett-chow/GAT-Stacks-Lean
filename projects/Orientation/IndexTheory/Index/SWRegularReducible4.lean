import IndexTheory.Index.SWActualReducible4
import IndexTheory.Index.SWCurvatureFredholm4
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.SWRegularReducible4
open LevelSetFredholmCriticalValues

private theorem nonzero_kernel_of_index_pos {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (D : E →L[ℂ] F) (hk : 0 < D.toLinearMap.index) :
    ∃ v : E, v ≠ 0 ∧ D v=0 := by
  by_contra hn
  have hz (v : E) (hv : D v=0) : v=0 := by
    by_contra hne
    exact hn ⟨v,hne,hv⟩
  have hi : Function.Injective D := by
    intro v w h
    apply sub_eq_zero.mp
    apply hz
    rw [map_sub,h,sub_self]
  have he := LinearMap.index_of_injective (f := D.toLinearMap) hi
  rw [he] at hk
  have hn := Int.natCast_nonneg (Module.finrank ℂ (F ⧸ D.range))
  omega

private theorem regular_reducible_kernel {P E F Z : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (D : P → E →L[ℂ] F) (G : P × E → F) (f2 : P × E → Z) (u : E)
    (hG : G = fun x => D x.1 (u+x.2)) (k : ℤ)
    (hindex : ∀ p, (D p).IsFredholm ∧ (D p).toLinearMap.index=k)
    (honto : ∀ x : P × E, u+x.2≠0 → G x=0 →
      Function.Surjective (restrictedDerivative G f2 x) → Function.Surjective (D x.1))
    (z : Z) (p : P) (hfiber : ∀ x : P × E, f2 x=z ↔ x.1=p) :
    (∀ x : P × E, u+x.2≠0 → G x=0 → f2 x=z →
      Function.Surjective (restrictedDerivative G f2 x)) →
    0 < k → (D p).IsFredholm ∧ Function.Surjective (D p) ∧
      FiniteDimensional ℂ (D p).ker ∧ (Module.finrank ℂ (D p).ker : ℤ)=k ∧
      ∃ v : E, v≠0 ∧ D p v=0 := by
  intro hreg hk
  have hpos : 0 < (D p).toLinearMap.index := by rw [(hindex p).2];exact hk
  obtain ⟨v,hv,hker⟩ := nonzero_kernel_of_index_pos (D p) hpos
  have huv : u+(v-u)=v := by abel
  have hn : u+(p,v-u).2≠0 := by change u+(v-u)≠0;rw [huv];exact hv
  have hg : G (p,v-u)=0 := by
    rw [hG]
    change D p (u+(v-u))=0
    rw [huv]
    exact hker
  have hf : f2 (p,v-u)=z := (hfiber _).mpr rfl
  have hs := honto (p,v-u) hn hg (hreg (p,v-u) hn hg hf)
  have hd : (Module.finrank ℂ (D p).ker : ℤ)=k :=
    (LinearMap.index_of_surjective hs).symm.trans (hindex p).2
  exact ⟨(hindex p).1,hs,(hindex p).1.finite_ker,hd,v,hv,hker⟩

open Lean Meta Elab Term in
elab "storedRegularReducible% " ct:term " on " gt:term " reducible " rt:term
    " indices " it:term " fredholm " ft:term " spinor " ut:term
    " complex " ent:term "," fnt:term : term => do
  let hc ← elabTerm ct none
  let hg ← elabTerm gt none
  let hr ← elabTerm rt none
  let hi ← elabTerm it none
  let hD ← elabTerm ft none
  let u ← elabTerm ut none
  let en ← elabTerm ent none
  let fn ← elabTerm fnt none
  let ty ← whnf (← inferType hc)
  unless ty.isAppOfArity ``And 2 do throwError "Expected actual curvature calculus"
  let c1 := ty.getAppArgs[0]!
  let c2 := ty.getAppArgs[1]!.getAppArgs[0]!
  let cg ← instantiateMVars (← inferType hg)
  unless c1.isAppOfArity ``ContDiff 10 && c2.isAppOfArity ``ContDiff 10 &&
      cg.isAppOfArity ``ContDiff 10 do throwError "Expected SAME actual equations"
  let a1 := c1.getAppArgs
  let a2 := c2.getAppArgs
  let ag := cg.getAppArgs
  let prod := ag[2]!.getAppArgs
  let ng := ag[3]!.getAppArgs
  let ns := ag[4]!.getAppArgs
  let P := prod[0]!
  let E := prod[1]!
  let F := ag[5]!
  let Z := a1[5]!
  let G := ag[9]!
  let f2 := a2[9]!
  let up ← getDecLevel P
  let ue ← getDecLevel E
  let uf ← getDecLevel F
  let uz ← getDecLevel Z
  withLocalDeclD `parameter P fun parameter => do
    withLocalDeclD `v E fun vexpr => do
      let pair := mkAppN (mkConst ``Prod.mk [up,ue]) #[P,E,parameter,vexpr]
      let mut value := (mkApp G pair).headBeta
      while value.isApp && value.getAppFn.isLambda do value := value.headBeta
      let d := value.appFn!.getAppArgs.back!
      let reducePair := fun e =>
        match e with
        | .proj ``Prod 0 pair =>
          if pair.isAppOfArity ``Prod.mk 4 then some pair.getAppArgs[2]! else none
        | _ =>
          if e.isAppOfArity ``Prod.fst 3 && e.getAppArgs[2]!.isAppOfArity ``Prod.mk 4 then
            some e.getAppArgs[2]!.getAppArgs[2]!
          else none
      let d := ((d.replace reducePair).replace reducePair).replace reducePair
      let D ← mkLambdaFVars #[parameter] d
      let hidx := mkApp hD d.getAppArgs.back!
      let ity ← whnf (← inferType hidx)
      unless ity.isAppOfArity ``And 2 do throwError "Expected actual named Fredholm proof"
      let ip := mkAppN (mkConst ``And.left) #[ity.getAppArgs[0]!,ity.getAppArgs[1]!,hidx]
      let tail := ity.getAppArgs[1]!
      unless tail.isAppOfArity ``And 2 do throwError "Expected actual H1 and reference index comparisons"
      let tp := mkAppN (mkConst ``And.right) #[ity.getAppArgs[0]!,tail,hidx]
      let ref := mkAppN (mkConst ``And.right) #[tail.getAppArgs[0]!,tail.getAppArgs[1]!,tp]
      let eq := tail.getAppArgs[1]!
      unless eq.isAppOfArity ``Eq 3 do throwError "Expected SAME genuine reference complex index"
      let k := eq.getAppArgs[2]!
      let both := mkAppN (mkConst ``And.intro) #[ity.getAppArgs[0]!,eq,ip,ref]
      let hfamily ← mkLambdaFVars #[parameter] both
      let hG ← mkEqRefl G
      forallTelescopeReducing (← inferType hr) fun xs conclusion => do
        unless xs.size == 4 && conclusion.isAppOfArity ``And 2 do
          throwError "Expected actual T3, its two inverse laws, and actual curvature target"
        let hfiber := mkAppN (mkConst ``And.left)
          #[conclusion.getAppArgs[0]!,conclusion.getAppArgs[1]!,mkAppN hr xs]
        let p ← forallTelescopeReducing (← inferType hfiber) fun ps iffType => do
          unless ps.size == 1 && iffType.isAppOfArity ``Iff 2 do
            throwError "Expected actual affine curvature fiber equivalence"
          let peq := iffType.getAppArgs[1]!
          unless peq.isAppOfArity ``Eq 3 do throwError "Expected actual unique affine parameter"
          pure peq.getAppArgs[2]!
        let hp := mkAppN hi xs[:3]
        let honto ← forallTelescopeReducing (← inferType hp) fun ys body => do
          unless ys.size == 3 do throwError "Expected actual nonzero-level point hypotheses"
          let mut proof := mkAppN hp ys
          let mut t := body
          for _ in [:5] do
            unless t.isAppOfArity ``And 2 do throwError "Expected onto SAME Dirac implication"
            proof := mkAppN (mkConst ``And.right) #[t.getAppArgs[0]!,t.getAppArgs[1]!,proof]
            t ← whnf t.getAppArgs[1]!
          mkLambdaFVars ys proof
        let result := mkAppN (mkConst ``regular_reducible_kernel [up,ue,uf,uz])
          #[P,E,F,Z,ng[2]!,ns[6]!,ng[3]!,en,ns[7]!,ag[6]!,fn,ag[7]!,a1[6]!,a1[7]!,
            D,G,f2,u,hG,k,hfamily,honto,xs[3]!,p,hfiber]
        mkLambdaFVars xs result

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

/-- At the actual unique reducible, curvature-only regularity and positive
SAME reference complex index imply onto genuine Dirac and complex kernel dimension k.
A nonzero original-H4 kernel vector is constructed first and used as an actual
preimage, so regularity is never used vacuously. Actual T3 remains explicit. -/
abbrev positive_regular_reducible_kernel_of_hodge_inverse
    (β : MetricCotangentH4Real.realH4Subspace Q σ a₀ b₀ ha₀ hb₀)
    (u : HermitianSectionH4.H4 (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g ρ a b ha hb) [ConnectedSpace M] :=
  storedRegularReducible%
    (SWCurvatureCalculus4.positive_parameter_calculus
      C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ β u)
    on ((CoulombJointCalculus4.positive_coulomb_joint_calculus
      Q σ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb β u).1)
    reducible (SWActualReducible4.positive_unique_reducible_of_hodge_inverse
      C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ β u)
    indices (SWCurvatureFredholm4.positive_parameter_indices_of_hodge_inverse
      C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ β u)
    fredholm (RoughH4NamedIndex4.positiveH4Dirac_fredholm_and_index
      Q σ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb)
    spinor u
    complex (HermitianSectionH4.h4InnerProductSpace
      (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb).toNormedSpace,
      (HermitianSectionH3.h3InnerProductSpace
        (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb).toNormedSpace
end IndexTheory.Index.SWRegularReducible4
#lint- only unusedArguments simpNF synTaut
