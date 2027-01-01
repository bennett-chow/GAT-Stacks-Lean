import IndexTheory.Index.S06RegularityWitness
import IndexTheory.Index.S06RegularityLift
import IndexTheory.Index.LiteralShapeNonpositivityNear
import Mathlib.Tactic.Linter

/-!
# S06 glue, steps D and E in the literal SW variable context

The variable context is that of `LiteralShapeNonpositivityNear.index_nonpos_of_literal_shapes`:
`G x = D x.1 (u + x.2)` with `D p` complex linear, `f1 x = B (u + x.2) (u + x.2) - (c + L x.1)`
with `B` circle invariant, and `G` smooth. The action is Codex's physical action
`RegularFiberQuotientChart.physicalAction G f1 u η hs`, as in `OrientableAtlasNear`.
- `joint_surjective_of_witness` (D): for EVERY witness family `w` over the irreducible locus,
  every irreducible solution of the fibre has surjective `(fderiv G x).prod (fderiv f1 x)`.
  No regular-value hypothesis on `η` is used; the witnesses carry the regularity.
- `exists_regular_compact_lift` (D + E): a compact set `K` of the quotient locus is the image of
  a compact, circle-invariant set of irreducible solutions upstairs on which `d(G, f1)` is onto.
  These are exactly the premises of the upstairs kernel-orientation interface.
- `exists_open_image` (E): an open upstairs `O` containing that lift, with `O ∩ fibre` circle
  invariant, has an open image `U ⊇ K` in the locus, and every representative of a point of
  `U` lies in `O`.
-/
noncomputable section
set_option autoImplicit false
namespace IndexTheory.Index.S06Regularity
open Set Topology
open scoped ContDiff
open RegularFiberQuotientPatch

variable {P E F Z : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [CompleteSpace F] in
/-- The Dirac component is circle equivariant of weight one. -/
theorem dirac_shift_equivariant (G : P × E → F) (D : P → E →L[ℂ] F) (u : E)
    (hG : G=fun x => D x.1 (u+x.2)) :
    ∀ (z : Circle) y, G (UniversalCircle4.shiftCircle u z y) = (z : ℂ) • G y := by
  intro z y
  rw [hG]
  change D y.1 (u + ((z : ℂ) • (u + y.2) - u)) = (z : ℂ) • D y.1 (u + y.2)
  rw [show u + ((z : ℂ) • (u + y.2) - u) = (z : ℂ) • (u + y.2) by abel, map_smul]

omit [CompleteSpace P] [InnerProductSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] in
/-- The curvature component is real-differentiable. -/
theorem differentiable_curvature (f1 : P × E → Z) (L : P →L[ℝ] Z) (B : E →L[ℝ] E →L[ℝ] Z)
    (c : Z) (u : E) (hf1 : f1=fun x => B (u+x.2) (u+x.2)-(c+L x.1)) :
    Differentiable ℝ f1 := by
  rw [hf1]
  fun_prop

omit [CompleteSpace P] [CompleteSpace E] [CompleteSpace F] in
/-- **Step D in the literal context.** For every witness family over the irreducible locus of the
physical quotient at ANY value `η`, every irreducible solution in the fibre has surjective
`(fderiv G x).prod (fderiv f1 x)`. -/
theorem joint_surjective_of_witness
    (G : P × E → F) (f1 : P × E → Z) (D : P → E →L[ℂ] F)
    (L : P →L[ℝ] Z) (B : E →L[ℝ] E →L[ℝ] Z) (c : Z) (u : E)
    (hG : G=fun x => D x.1 (u+x.2))
    (hf1 : f1=fun x => B (u+x.2) (u+x.2)-(c+L x.1))
    (hg : ContDiff ℝ ∞ G)
    (hinv : ∀ (z : Circle) v, B ((z : ℂ) • v) ((z : ℂ) • v)=B v v)
    (η : Z) (hs : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ equationFiber G f1 η ↔
      x ∈ equationFiber G f1 η) (k : ℤ)
    (w : ∀ q : IrreducibleQuotientLocus.locus u (RegularFiberQuotientChart.physicalAction G f1 u η hs),
      IrreducibleQuotientManifold.Witness (RegularFiberQuotientChart.physicalAction G f1 u η hs) k q)
    {x : P × E} (hx : x ∈ equationFiber G f1 η) (hnz : u+x.2 ≠ 0) :
    Function.Surjective ((fderiv ℝ G x).prod (fderiv ℝ f1 x)) :=
  S06RegularityWitness.surjective_of_family (hg.differentiable (by simp))
    (differentiable_curvature f1 L B c u hf1) (dirac_shift_equivariant G D u hG)
    (LiteralShapeNonpositivityNear.curvature_shift_invariant f1 L B c u hf1 hinv)
    (fun _ _ => rfl) w hx hnz

omit [CompleteSpace P] [CompleteSpace E] [CompleteSpace F] in
/-- Step D at the quotient: every original representative of a point of the irreducible locus
has surjective `(fderiv G x).prod (fderiv f1 x)`, for every witness family. -/
theorem joint_surjective_of_representative
    (G : P × E → F) (f1 : P × E → Z) (D : P → E →L[ℂ] F)
    (L : P →L[ℝ] Z) (B : E →L[ℝ] E →L[ℝ] Z) (c : Z) (u : E)
    (hG : G=fun x => D x.1 (u+x.2))
    (hf1 : f1=fun x => B (u+x.2) (u+x.2)-(c+L x.1))
    (hg : ContDiff ℝ ∞ G)
    (hinv : ∀ (z : Circle) v, B ((z : ℂ) • v) ((z : ℂ) • v)=B v v)
    (η : Z) (hs : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ equationFiber G f1 η ↔
      x ∈ equationFiber G f1 η) (k : ℤ)
    (w : ∀ q : IrreducibleQuotientLocus.locus u (RegularFiberQuotientChart.physicalAction G f1 u η hs),
      IrreducibleQuotientManifold.Witness (RegularFiberQuotientChart.physicalAction G f1 u η hs) k q)
    (q : IrreducibleQuotientManifold.openLocus (u := u)
      (RegularFiberQuotientChart.physicalAction G f1 u η hs)
      (RegularFiberQuotientChart.physicalAction_continuous G f1 u η hs))
    (x : equationFiber G f1 η)
    (hx : @Quotient.mk (equationFiber G f1 η)
      (@MulAction.orbitRel Circle _ _ (RegularFiberQuotientChart.physicalAction G f1 u η hs))
      x = q.val) :
    Function.Surjective ((fderiv ℝ G x.val).prod (fderiv ℝ f1 x.val)) := by
  have hq := q.property
  rw [← hx] at hq
  exact joint_surjective_of_witness G f1 D L B c u hG hf1 hg hinv η hs k w x.property
    ((IrreducibleQuotientLocus.mk_mem_locus_iff _ (fun _ _ => rfl) x).1 hq)

omit [CompleteSpace P] [CompleteSpace E] [CompleteSpace F] in
/-- **Steps D and E in the literal context.** A compact set `K` of the irreducible quotient locus
is the image of a compact, circle-invariant set of irreducible solutions in the fibre on which
`(fderiv G x).prod (fderiv f1 x)` is onto. -/
theorem exists_regular_compact_lift
    (G : P × E → F) (f1 : P × E → Z) (D : P → E →L[ℂ] F)
    (L : P →L[ℝ] Z) (B : E →L[ℝ] E →L[ℝ] Z) (c : Z) (u : E)
    (hG : G=fun x => D x.1 (u+x.2))
    (hf1 : f1=fun x => B (u+x.2) (u+x.2)-(c+L x.1))
    (hg : ContDiff ℝ ∞ G)
    (hinv : ∀ (z : Circle) v, B ((z : ℂ) • v) ((z : ℂ) • v)=B v v)
    (η : Z) (hs : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ equationFiber G f1 η ↔
      x ∈ equationFiber G f1 η) (k : ℤ)
    (w : ∀ q : IrreducibleQuotientLocus.locus u (RegularFiberQuotientChart.physicalAction G f1 u η hs),
      IrreducibleQuotientManifold.Witness (RegularFiberQuotientChart.physicalAction G f1 u η hs) k q)
    (K : Set (IrreducibleQuotientManifold.openLocus (u := u)
      (RegularFiberQuotientChart.physicalAction G f1 u η hs)
      (RegularFiberQuotientChart.physicalAction_continuous G f1 u η hs)))
    (hK : IsCompact K) :
    ∃ Kup : Set (P × E), IsCompact Kup ∧ Kup ⊆ equationFiber G f1 η ∧
      (∀ x ∈ Kup, u+x.2 ≠ 0) ∧
      (∀ (z : Circle) x, x ∈ Kup → UniversalCircle4.shiftCircle u z x ∈ Kup) ∧
      (∀ x ∈ Kup, Function.Surjective ((fderiv ℝ G x).prod (fderiv ℝ f1 x))) ∧
      (∀ q ∈ K, ∃ x : equationFiber G f1 η, x.val ∈ Kup ∧
        @Quotient.mk (equationFiber G f1 η)
          (@MulAction.orbitRel Circle _ _ (RegularFiberQuotientChart.physicalAction G f1 u η hs))
          x = q.val) := by
  obtain ⟨Kup, hc, hsub, hnz, hinvK, hcov⟩ := S06RegularityLift.exists_compact_lift
    (RegularFiberQuotientChart.physicalAction G f1 u η hs)
    (RegularFiberQuotientChart.physicalAction_continuous G f1 u η hs) (fun _ _ => rfl) K hK
  exact ⟨Kup, hc, hsub, hnz, hinvK, fun x hx => joint_surjective_of_witness G f1 D L B c u hG hf1
    hg hinv η hs k w (hsub hx) (hnz x hx), hcov⟩

omit [NormedSpace ℝ P] [CompleteSpace P] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [CompleteSpace E] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
/-- **Step E in the literal context.** An open upstairs set `O` containing a lift `Kup` of `K`,
with `O ∩ fibre` circle invariant, has an open image `U ⊇ K` in the irreducible quotient locus;
every point of `U` has a representative in `O`, and every representative of a point of `U` lies
in `O`. -/
theorem exists_open_image (G : P × E → F) (f1 : P × E → Z) (u : E) (η : Z)
    (hs : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ equationFiber G f1 η ↔
      x ∈ equationFiber G f1 η)
    (K : Set (IrreducibleQuotientManifold.openLocus (u := u)
      (RegularFiberQuotientChart.physicalAction G f1 u η hs)
      (RegularFiberQuotientChart.physicalAction_continuous G f1 u η hs)))
    (Kup : Set (P × E))
    (hKup : ∀ q ∈ K, ∃ x : equationFiber G f1 η, x.val ∈ Kup ∧
      @Quotient.mk (equationFiber G f1 η)
        (@MulAction.orbitRel Circle _ _ (RegularFiberQuotientChart.physicalAction G f1 u η hs))
        x = q.val)
    {O : Set (P × E)} (hO : IsOpen O) (hKO : Kup ⊆ O)
    (hOinv : ∀ (z : Circle) x, x ∈ O ∩ equationFiber G f1 η →
      UniversalCircle4.shiftCircle u z x ∈ O) :
    ∃ U : TopologicalSpace.Opens (IrreducibleQuotientManifold.openLocus (u := u)
        (RegularFiberQuotientChart.physicalAction G f1 u η hs)
        (RegularFiberQuotientChart.physicalAction_continuous G f1 u η hs)),
      K ⊆ U ∧
      (∀ q ∈ U, ∃ x : equationFiber G f1 η, x.val ∈ O ∧
        @Quotient.mk (equationFiber G f1 η)
          (@MulAction.orbitRel Circle _ _ (RegularFiberQuotientChart.physicalAction G f1 u η hs))
          x = q.val) ∧
      ∀ q ∈ U, ∀ x : equationFiber G f1 η,
        @Quotient.mk (equationFiber G f1 η)
          (@MulAction.orbitRel Circle _ _ (RegularFiberQuotientChart.physicalAction G f1 u η hs))
          x = q.val → x.val ∈ O :=
  S06RegularityLift.exists_open_image (RegularFiberQuotientChart.physicalAction G f1 u η hs)
    (RegularFiberQuotientChart.physicalAction_continuous G f1 u η hs) (fun _ _ => rfl)
    K Kup hKup hO hKO hOinv

end IndexTheory.Index.S06Regularity

#lint- only unusedArguments simpNF checkType synTaut
