import IndexTheory.Index.ActualRetainedCollar
import IndexTheory.Index.IrreducibleQuotientManifold
import Mathlib.Tactic.Linter

/-!
# The retained interior embeds openly into the irreducible locus

This works in the original Coulomb-slice SW model, with a parameter `p` whose Dirac
operator is onto and a compact solution fibre. For every excision radius `δ > 0` and
every `r > 0`, consider the retained configuration set `eS '' exterior f π δ r` of Codex's
excision construction, with the original phase action. Let `U` be its orbit base minus the
orbit image of the whole frontier `eS '' frontier (exterior f π δ r)`. This is the
interior used by `ActualRetainedInteriorConsumer`.

Then `U` maps by an open embedding into the orbit quotient of the full original solution
fibre (Codex's `physicalAction`), and lands in Codex's irreducible locus
`IrreducibleQuotientLocus.locus`. The proof uses three facts:
- removing the frontier leaves `eS '' interior (exterior …)`, which is open in the full
  solution fibre;
- orbit projections are open;
- the only zero-spinor solution, the recentered reducible point, lies in the excised ball.

This is the topological step for transferring Codex's charts on the irreducible locus
(`PhaseIrreducibleManifold.regular_irreducible_manifold`, at a regular value) to `U`.
-/
noncomputable section
set_option autoImplicit false
namespace IndexTheory.Index.ActualRetainedInteriorEmbedding
open Set Metric Topology OrbitPrincipalFiber
open OriginalProductCircleAction ReducibleBlockSplitting ReducibleEquationRecenter
open SplitSubmersionLevelSet EquivariantExcisionGraph ZeroSetCircleExcision
open RecenterSolutionQuotient
open scoped ContDiff

/-- The orbit base of `Y` minus the orbit image of `Fr` maps by an open embedding into
the orbit quotient of `S` (for the action `actS`) along `incl`, with image in `L`. -/
def EmbedsInLocus {X : Type} [TopologicalSpace X] (Y : Type) [TopologicalSpace Y] [MulAction Circle Y]
    (S : Set X) (actS : MulAction Circle S) (incl : Y → S) (Fr : Set Y)
    (L : Set (UniversalCircleQuotient4.orbitQuotient actS)) : Prop :=
  ∃ j : C(((OrbitPrincipalFiber.projection '' Fr)ᶜ : Set (QuotientBase (X := Y))),
      UniversalCircleQuotient4.orbitQuotient actS),
    IsOpenEmbedding j ∧ range j ⊆ L ∧
    ∀ y (hy : OrbitPrincipalFiber.projection y ∈ (OrbitPrincipalFiber.projection '' Fr)ᶜ),
      j ⟨OrbitPrincipalFiber.projection y, hy⟩ = @Quotient.mk _ (@MulAction.orbitRel Circle S _ actS) (incl y)

variable {P E F Z : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

omit [CompleteSpace P] in
/-- **The retained interior embeds openly into the irreducible locus.** -/
theorem actual_retained_interior_embeds
    (G : P × E → F) (f1 : P × E → Z) (D : P → E →L[ℂ] F)
    (L : P →L[ℝ] Z) (B : E →L[ℝ] E →L[ℝ] Z) (c : Z) (u : E)
    (hG : G=fun x => D x.1 (u+x.2))
    (hf1 : f1=fun x => B (u+x.2) (u+x.2)-(c+L x.1))
    (hg : ContDiff ℝ ∞ G)
    (hB : ∀ v w, B v w=B w v)
    (hinv : ∀ (z : Circle) v, B ((z : ℂ) • v) ((z : ℂ) • v)=B v v)
    (T3 : Z →L[ℝ] P)
    (hr : L.comp T3=ContinuousLinearMap.id ℝ Z)
    (hl : T3.comp L=ContinuousLinearMap.id ℝ P)
    (p : P) (η : Z) (hη : -(c+L p)=η) (hD : Function.Surjective (D p))
    (hcompact : IsCompact {x | G x=0 ∧ f1 x=η}) :
    let f := equation G f1 p u η
    let R := rightInverse (D p) hD T3
    ∃ hR : (fderiv ℝ f 0).comp R=ContinuousLinearMap.id ℝ (F × Z),
    ∃ hs : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ {x | G x=0 ∧ f1 x=η} ↔
      x ∈ {x | G x=0 ∧ f1 x=η},
    let := originalSolutionAction G f1 u η hs
    let eS := solutionHomeomorph G f1 p u η
    ∀ δ r : ℝ, 0 < δ → 0 < r →
      let upstairs := eS '' LocalGraphExcision.exterior f
        (kernelProjection (fderiv ℝ f 0) R hR) δ r
      ∃ hup : ∀ (z : Circle) (x : {x : P × E // G x=0 ∧ f1 x=η}), z • x ∈ upstairs ↔ x ∈ upstairs,
      let := CompactCircleSolutionQuotient.invariantSetAction upstairs (fun z x => z • x)
        (fun x => one_smul Circle x) (fun z t x => mul_smul z t x) hup
      EmbedsInLocus upstairs (RegularFiberQuotientPatch.equationFiber G f1 η)
        (RegularFiberQuotientChart.physicalAction G f1 u η hs) (fun y => ⟨y.1.1, y.1.2⟩)
        {y | eS.symm y.1 ∈ frontier (LocalGraphExcision.exterior f
          (kernelProjection (fderiv ℝ f 0) R hR) δ r)}
        (IrreducibleQuotientLocus.locus u (RegularFiberQuotientChart.physicalAction G f1 u η hs)) := by
  intro f R
  obtain ⟨hsm, hzero, hd, heq⟩ := equation_analysis G f1 D L B c u hG hf1 hg hB hinv p η hη
  have hR : (fderiv ℝ f 0).comp R = ContinuousLinearMap.id ℝ (F × Z) := by
    change (fderiv ℝ (equation G f1 p u η) 0).comp R = _
    rw [hd]
    exact comp_rightInverse (D p) hD L T3 hr
  have hGeq (z : Circle) (x : P × E) :
      G (UniversalCircle4.shiftCircle u z x) = (z : ℂ) • G x := by
    rw [hG]
    change D x.1 (u + ((z : ℂ) • (u + x.2) - u)) = (z : ℂ) • D x.1 (u + x.2)
    have hphys : u + ((z : ℂ) • (u + x.2) - u) = (z : ℂ) • (u + x.2) := by abel
    rw [hphys, map_smul]
  have hfeq (z : Circle) (x : P × E) :
      f1 (UniversalCircle4.shiftCircle u z x) = f1 x := by
    rw [hf1]
    change B (u + ((z : ℂ) • (u + x.2) - u)) (u + ((z : ℂ) • (u + x.2) - u)) - (c + L x.1) = _
    have hphys : u + ((z : ℂ) • (u + x.2) - u) = (z : ℂ) • (u + x.2) := by abel
    rw [hphys, hinv]
  let hs := CompactCircleSolutionQuotient.solution_set_invariant
    G f1 (UniversalCircle4.shiftCircle u) hGeq hfeq η
  have hred : ∀ x : P × E, f1 (recenter p u x) - η = 0 → x.2 = 0 → x = 0 := by
    intro x h hx2
    rw [hf1] at h
    change B (u + (x.2 - u)) (u + (x.2 - u)) - (c + L (p + x.1)) - η = 0 at h
    rw [hx2, zero_sub, add_neg_cancel, map_zero, map_add, ← hη] at h
    have hL : L x.1 = 0 := by
      have h' : -(L x.1) = 0 := by rw [← h]; abel
      exact neg_eq_zero.1 h'
    have h1 : x.1 = 0 := by
      have := congrArg (fun A : P →L[ℝ] P => A x.1) hl
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hL, map_zero] at this
      exact this.symm
    exact Prod.ext h1 hx2
  refine ⟨hR, hs, ?_⟩
  intro _ eS δ r hδ hr0 upstairs
  let πk := kernelProjection (fderiv ℝ f 0) R hR
  let ext := LocalGraphExcision.exterior f πk δ r
  let a0 := zeroAction f (fixedFirst P E) (fixedSecond F Z) heq
  have hball0 := zeroBall_invariant f (hsm.differentiable (by simp) 0)
    R hR (fixedFirst P E) (fixedSecond F Z) heq (rightInverse_circle (D p) hD T3) δ r
  have hEq (z : Circle) (y : {x : P × E // f x = 0}) : eS (z • y) = z • eS y := by
    apply Subtype.ext
    exact recenter_circle p u z y.val
  have hmem (y : {x : P × E // f x = 0}) : eS y ∈ upstairs ↔ y ∈ ext := by
    constructor
    · rintro ⟨w, hw, he⟩
      simpa only [eS.injective he] using hw
    · intro hy
      exact ⟨y, hy, rfl⟩
  have hup : ∀ (z : Circle) (x : {x : P × E // G x=0 ∧ f1 x=η}), z • x ∈ upstairs ↔ x ∈ upstairs := by
    intro z x
    obtain ⟨y, rfl⟩ := eS.surjective x
    rw [← hEq, hmem, hmem]
    exact not_congr (hball0 z y)
  refine ⟨hup, ?_⟩
  intro _
  have hzeroC := ReducibleCompactExcision.compact_recentered_zeroSet G f1 p u η hcompact
  have hcU : IsCompact upstairs :=
    (LocalGraphExcision.isCompact_exterior f _ πk.continuous δ r hzeroC).image eS.continuous
  have hcont : ContinuousSMul Circle upstairs :=
    ⟨Continuous.subtype_mk (Continuous.subtype_mk
      ((ActualRetainedFramedSpace.continuous_shiftCircle u).comp
        (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_subtype_val).comp continuous_snd))) _) _⟩
  have hcU' : CompactSpace upstairs := isCompact_iff_compactSpace.mp hcU
  obtain ⟨hcB, htB⟩ := SpinorFramedBundle.compact_t2_base (X := upstairs)
  have hspin_ne : ∀ y : upstairs, u + y.1.1.2 ≠ 0 := by
    rintro ⟨_, a, ha, rfl⟩ h0
    have ha2 : a.1.2 = 0 := by
      have hp : u + (a.1.2 - u) = a.1.2 := by abel
      rw [← hp]
      exact h0
    have h00 : a.1 = 0 := hred a.1 (congrArg Prod.snd a.2) ha2
    apply ha
    refine ⟨by rw [h00]; exact mem_ball_self hδ, ?_⟩
    rw [h00, map_zero, norm_zero]
    exact hr0
  let Fr : Set upstairs := {y | eS.symm y.1 ∈ frontier ext}
  have hx_cont : Continuous fun y : upstairs => eS.symm y.1 :=
    eS.symm.continuous.comp continuous_subtype_val
  have hFr_closed : IsClosed Fr := isClosed_frontier.preimage hx_cont
  have : T2Space (Quot ⇑(MulAction.orbitRel Circle ↑upstairs)) := htB
  have hU_open : IsOpen (OrbitPrincipalFiber.projection '' Fr)ᶜ :=
    ((hFr_closed.isCompact).image continuous_quot_mk).isClosed.isOpen_compl
  let act' := RegularFiberQuotientChart.physicalAction G f1 u η hs
  have hc' := RegularFiberQuotientChart.physicalAction_continuous G f1 u η hs
  let qS : RegularFiberQuotientPatch.equationFiber G f1 η → UniversalCircleQuotient4.orbitQuotient act' :=
    @Quotient.mk _ (@MulAction.orbitRel Circle _ _ act')
  let incl : upstairs → RegularFiberQuotientPatch.equationFiber G f1 η := fun y => ⟨y.1.1, y.1.2⟩
  have hincl : Continuous incl :=
    Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
  let j₀ : QuotientBase (X := upstairs) → UniversalCircleQuotient4.orbitQuotient act' :=
    Quotient.lift (fun y => qS (incl y)) (by
      intro y y' hyy
      obtain ⟨z, hz⟩ := hyy
      apply Quotient.sound
      refine ⟨z, ?_⟩
      apply Subtype.ext
      exact congrArg (fun t : upstairs => t.1.1) hz)
  have hj₀ : Continuous j₀ := (continuous_quot_mk.comp hincl).quotient_lift _
  have hj₀_inj : Function.Injective j₀ := by
    rintro ⟨y⟩ ⟨y'⟩ hab
    change qS (incl y) = qS (incl y') at hab
    obtain ⟨z, hz⟩ := @Quotient.exact _ (@MulAction.orbitRel Circle _ _ act') _ _ hab
    exact Quot.sound ⟨z, Subtype.ext (Subtype.ext (congrArg Subtype.val hz))⟩
  have hqS_open : IsOpenMap qS := by
    let := act'
    have := hc'
    exact isOpenMap_quotient_mk'_mul
  let I : Set (RegularFiberQuotientPatch.equationFiber G f1 η) :=
    {w | eS.symm ⟨w.1, w.2⟩ ∈ interior ext}
  have hI : IsOpen I := isOpen_interior.preimage
    (eS.symm.continuous.comp (Continuous.subtype_mk continuous_subtype_val _))
  have hincl_open : ∀ W : Set upstairs, IsOpen W → (∀ y ∈ W, y ∉ Fr) → IsOpen (incl '' W) := by
    intro W hW hWF
    obtain ⟨O, hO, hOW⟩ := isOpen_induced_iff.mp hW
    have himg : incl '' W = I ∩ {w | (⟨w.1, w.2⟩ : {x : P × E // G x=0 ∧ f1 x=η}) ∈ O} := by
      ext w
      constructor
      · rintro ⟨y, hyW, rfl⟩
        refine ⟨?_, ?_⟩
        · have hy_ext : eS.symm y.1 ∈ ext := by
            obtain ⟨a, ha, hae⟩ := y.2
            rw [← hae, eS.symm_apply_apply]
            exact ha
          change eS.symm y.1 ∈ interior ext
          rw [← self_sdiff_frontier]
          exact ⟨hy_ext, hWF y hyW⟩
        · change y.1 ∈ O
          rw [← hOW] at hyW
          exact hyW
      · rintro ⟨hwI, hwO⟩
        have hx : (⟨w.1, w.2⟩ : {x : P × E // G x=0 ∧ f1 x=η}) ∈ upstairs :=
          ⟨_, interior_subset hwI, eS.apply_symm_apply _⟩
        refine ⟨⟨_, hx⟩, ?_, rfl⟩
        rw [← hOW]
        exact hwO
    rw [himg]
    exact hI.inter (hO.preimage (Continuous.subtype_mk continuous_subtype_val _))
  let U := (OrbitPrincipalFiber.projection '' Fr)ᶜ
  let j : C(U, UniversalCircleQuotient4.orbitQuotient act') :=
    ⟨fun q => j₀ q.1, hj₀.comp continuous_subtype_val⟩
  have hj_open : IsOpenMap j := by
    intro V hV
    let W : Set upstairs := OrbitPrincipalFiber.projection ⁻¹' (Subtype.val '' V)
    have hW : IsOpen W :=
      (hU_open.isOpenMap_subtype_val V hV).preimage continuous_quot_mk
    have hWF : ∀ y ∈ W, y ∉ Fr := by
      rintro y ⟨v, _, hv⟩ hyF
      exact v.2 (hv ▸ ⟨y, hyF, rfl⟩)
    have himg : j '' V = qS '' (incl '' W) := by
      ext q
      constructor
      · rintro ⟨v, hv, rfl⟩
        obtain ⟨y, hy⟩ := Quotient.exists_rep v.1
        refine ⟨incl y, ⟨y, ⟨v, hv, hy.symm⟩, rfl⟩, ?_⟩
        change qS (incl y) = j₀ v.1
        rw [← hy]
        rfl
      · rintro ⟨_, ⟨y, ⟨v, hv, hvy⟩, rfl⟩, rfl⟩
        refine ⟨v, hv, ?_⟩
        change j₀ v.1 = qS (incl y)
        rw [hvy]
        rfl
    rw [himg]
    exact hqS_open _ (hincl_open W hW hWF)
  refine ⟨j, IsOpenEmbedding.of_continuous_injective_isOpenMap j.continuous
    (fun a b h => Subtype.ext (hj₀_inj h)) hj_open, ?_, fun y hy => rfl⟩
  rintro _ ⟨v, rfl⟩
  obtain ⟨y, hy⟩ := Quotient.exists_rep v.1
  change j₀ v.1 ∈ _
  rw [← hy]
  exact ⟨incl y, hspin_ne y, rfl⟩

end IndexTheory.Index.ActualRetainedInteriorEmbedding
#lint- only unusedArguments simpNF checkType synTaut
