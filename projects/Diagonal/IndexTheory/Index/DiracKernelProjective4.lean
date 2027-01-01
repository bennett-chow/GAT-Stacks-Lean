import IndexTheory.Index.UniversalPositiveIndex4
import IndexTheory.Donaldson.ComplexHopfAtlas
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.DiracKernelProjective4
open Set Topology Metric
open scoped ContDiff InnerProductSpace
open IndexTheory.Donaldson IndexTheory.Donaldson.ComplexProjectiveLink

private theorem finite_kernel_geometry {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (D : E →L[ℂ] F) (hD : D.IsFredholm) (k : ℤ)
    (hdim : (Module.finrank ℂ D.ker : ℤ) = k)
    (hv : ∃ v : E, v ≠ 0 ∧ D v = 0) :
    FiniteDimensional ℂ D.ker ∧ CompactSpace (Projectivization ℂ D.ker) ∧
      Nonempty (UnitSphere D.ker) ∧
      (∀ v w : D.ker, Inner.inner ℂ v w = Inner.inner ℂ (v : E) (w : E)) ∧
      (∀ s : UnitSphere D.ker, ‖((s : D.ker) : E)‖ = 1 ∧ D ((s : D.ker) : E) = 0) ∧
      (∀ z : Circle, ∀ s : UnitSphere D.ker, z • s = s → z = 1) ∧
      (∃ e : CircleQuotient D.ker ≃ₜ Projectivization ℂ D.ker,
        ∀ s : UnitSphere D.ker, e (Quotient.mk _ s) = IndexTheory.Donaldson.ComplexProjectiveLink.projection s) ∧
      (∀ p : Projectivization ℂ D.ker,
        Module.finrank ℂ (ComplexHopfAtlas.AssociatedLine (E := D.ker) (-1) p) = 1) ∧
      (k = 1 → Nonempty (CircleQuotient D.ker ≃ₜ ComplexProjectiveZero) ∧
        Nonempty (CircleQuotient D.ker ≃ₜ PUnit.{1})) := by
  let : FiniteDimensional ℂ D.ker := hD.finite_ker
  obtain ⟨v,hv,hker⟩ := hv
  let vk : D.ker := ⟨v,hker⟩
  have hvk : vk ≠ 0 := by
    intro he
    exact hv (congrArg Subtype.val he)
  refine ⟨inferInstance,compactSpace_projectivization,
    ⟨normalize ⟨vk,hvk⟩⟩,fun _ _ => rfl,?_,weightOne_free,
    ⟨quotientHomeomorph,quotientHomeomorph_mk⟩,
    ComplexHopfAtlas.associatedLine_finrank (-1),?_⟩
  · intro s
    exact ⟨mem_sphere_zero_iff_norm.mp s.property,(s : D.ker).property⟩
  · intro hk
    have hd : Module.finrank ℂ D.ker = 1 := by rw [hk] at hdim; exact_mod_cast hdim
    let ec : D.ker ≃L[ℂ] ℂ := ContinuousLinearEquiv.ofFinrankEq
      (hd.trans (Module.finrank_self ℂ).symm)
    let ep : CircleQuotient D.ker ≃ₜ ComplexProjectiveZero := quotientCoordinates ec
    exact ⟨⟨ep⟩,⟨ep.trans complexProjectiveZeroHomeomorphPoint⟩⟩

private theorem selected_kernel_geometry {P E F : Type*} [TopologicalSpace P]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (D : P → E →L[ℂ] F) (k : ℤ)
    (h : 0 < k → ∀ W : Set P, IsOpen W → W.Nonempty → ∃ p ∈ W,
      (D p).IsFredholm ∧ Function.Surjective (D p) ∧
      (Module.finrank ℂ (D p).ker : ℤ) = k ∧ ∃ v : E, v ≠ 0 ∧ D p v = 0) :
    0 < k → ∀ W : Set P, IsOpen W → W.Nonempty → ∃ p ∈ W,
      (D p).IsFredholm ∧ Function.Surjective (D p) ∧
      (Module.finrank ℂ (D p).ker : ℤ) = k ∧
      FiniteDimensional ℂ (D p).ker ∧ CompactSpace (Projectivization ℂ (D p).ker) ∧
      Nonempty (UnitSphere (D p).ker) ∧
      (∀ v w : (D p).ker, Inner.inner ℂ v w = Inner.inner ℂ (v : E) (w : E)) ∧
      (∀ s : UnitSphere (D p).ker, ‖((s : (D p).ker) : E)‖ = 1 ∧ D p ((s : (D p).ker) : E) = 0) ∧
      (∀ z : Circle, ∀ s : UnitSphere (D p).ker, z • s = s → z = 1) ∧
      (∃ e : CircleQuotient (D p).ker ≃ₜ Projectivization ℂ (D p).ker,
        ∀ s : UnitSphere (D p).ker, e (Quotient.mk _ s) = IndexTheory.Donaldson.ComplexProjectiveLink.projection s) ∧
      (∀ q : Projectivization ℂ (D p).ker,
        Module.finrank ℂ (ComplexHopfAtlas.AssociatedLine (E := (D p).ker) (-1) q) = 1) ∧
      (k = 1 → Nonempty (CircleQuotient (D p).ker ≃ₜ ComplexProjectiveZero) ∧
        Nonempty (CircleQuotient (D p).ker ≃ₜ PUnit.{1})) := by
  intro hk W hW hne
  obtain ⟨p,hp,hf,hs,hd,hv⟩ := h hk W hW hne
  exact ⟨p,hp,hf,hs,hd,finite_kernel_geometry (D p) hf k hd hv⟩

/- Exact original H4/H3 dictionaries and the already constructed parameter
are retained. This only builds an ordinary checked specialization. -/
open Lean Meta Elab Term in
elab "storedKernelProjective% " ht:term " smooth " ct:term
    " inner " et:term " output " ft:term : term => do
  let h ← elabTerm ht none
  let hc ← elabTerm ct none
  let ips ← elabTerm et none
  let fn ← elabTerm ft none
  let cd ← instantiateMVars (← inferType hc)
  unless cd.isAppOfArity ``ContDiff 10 do throwError "Expected original inherited structures"
  let ca := cd.getAppArgs
  let ng := ca[3]!.getAppArgs
  forallTelescopeReducing (← inferType h) fun xs conclusion => do
    unless xs.size == 4 && conclusion.isAppOfArity ``Exists 2 do
      throwError "Expected actual positive-index regular kernel"
    let pos ← inferType xs[0]!
    let k := pos.getAppArgs.back!
    let hopen ← inferType xs[2]!
    unless hopen.isAppOfArity ``IsOpen 3 do throwError "Expected original open K4 set"
    let po := hopen.getAppArgs
    withLocalDeclD `p conclusion.getAppArgs[0]! fun p => do
      let b ← whnf (mkApp conclusion.getAppArgs[1]! p)
      let tail ← whnf b.getAppArgs[1]!
      let fred := tail.getAppArgs[0]!
      unless fred.isAppOfArity ``ContinuousLinearMap.IsFredholm 11 do
        throwError "Expected SAME actual named Fredholm operator"
      let fa := fred.getAppArgs
      let D ← mkLambdaFVars #[p] fa[10]!
      let up ← getDecLevel po[0]!
      let ue ← getDecLevel fa[1]!
      let uf ← getDecLevel fa[2]!
      return mkAppN (mkConst ``selected_kernel_geometry [up,ue,uf])
        #[po[0]!,fa[1]!,fa[2]!,po[1]!,ng[3]!,ips,ca[6]!,fn,D,k,h]
open Bundle Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open MetricComplexCotangent MetricCotangentH4Real MetricCotangentImaginaryH4 Spin4
open scoped Manifold ContDiff Topology
/-- The SAME actual selected Dirac kernel has its inherited finite Hermitian
geometry and actual weight-one sphere quotient/projective identification, including CP0. -/
abbrev positive_index_kernel_projective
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
    (u : HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
    [ConnectedSpace M] :=
  storedKernelProjective%
    (UniversalPositiveIndex4.positive_index_regular_kernel
      Q ρ a b ha hb q hm hq η c d hc hd β u)
    smooth ((CoulombJointCalculus4.positive_coulomb_joint_calculus
      Q ρ a b ha hb q hm hq η c d hc hd β u).1)
    inner (HermitianSectionH4.h4InnerProductSpace
      (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
    output (HermitianSectionH3.h3InnerProductSpace
      (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd).toNormedSpace
end IndexTheory.Index.DiracKernelProjective4
#lint- only unusedArguments simpNF synTaut
