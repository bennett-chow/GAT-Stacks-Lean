import IndexTheory.Index.RadialGraphCollar
import IndexTheory.Index.ActualRetainedFramedSpace
import IndexTheory.Index.SpinorFramedBundle
import IndexTheory.Index.ReducibleProjectiveLink
import Mathlib.Tactic.Linter

/-!
# The actual proper collar of the retained Seiberg–Witten base

This works in the original Coulomb-slice SW model, at a regular parameter with onto Dirac
operator, finite-dimensional kernel `K = ker D_p` and compact solution fibre.

Codex's equivariant implicit-function graph `φ` (from
`EquivariantImplicitGraph.exists_equivariant_parametrization`) is defined over a kernel ball
and fills the zero set inside a ball of radius `δ`. Take the retained configuration set
built by Codex's excision construction, `eS '' exterior f π δ r`, with excision ball radius
exactly this `δ`. Its basic properties are proved here directly from Codex's generic lemmas:
- it is invariant (`zeroBall_invariant`);
- it is compact (`isCompact_exterior`);
- its physical spinor `u + ψ` never vanishes, because the only zero-spinor solution is the
  recentered reducible point, which lies in the excised ball.

On this set, for every small excision radius `r`, `φ` gives a radial graph structure:
- `par (s, v) = [φ (s • v)]` for `s ∈ [r, 2r)`;
- the radius is the kernel norm `‖π x‖`;
- the angle is the normalized kernel coordinate, normalized in the real derivative kernel
  and carried back by the kernel isometry.

So the retained orbit base has a proper collar `e : (0,1) × CircleQuotient K → U`
(`RadialGraphCollar`), where:
- `U` is the base minus the actual radius-`r` link;
- the quarter slice of `e` is the actual equivariant lift at kernel radius `5r/4`;
- the complement of `U` is the image of the actual equivariant lift at kernel radius
  exactly `r`;
- that image is exactly the orbit image of `eS '' frontier (exterior f π δ r)`, the whole
  frontier of the retained set in the recentered zero set. This uses Codex's
  `LocalGraphExcision.frontier_exterior`, valid because the excision ball is the graph ball.

Whether `U` is a smoothly oriented manifold is not addressed here.
-/
noncomputable section
set_option autoImplicit false
namespace IndexTheory.Index.ActualRetainedCollar
open Set Metric Topology Bundle OrbitPrincipalFiber
open OriginalProductCircleAction ReducibleBlockSplitting ReducibleEquationRecenter
open SplitSubmersionLevelSet EquivariantImplicitGraph EquivariantExcisionGraph ZeroSetCircleExcision
open RecenterSolutionQuotient
open IndexTheory.Donaldson
open ComplexProjectiveLink (UnitSphere CircleQuotient)
open IndexTheory.Index.ConeEndBoundary IndexTheory.Index.RadialGraphCollar
open scoped ContDiff


/-- The orbit base of `X` has a proper cone-end collar on `CircleQuotient K` at radius `r`
for the radius function `rad`, around the frontier set `Fr`. Concretely, there are an open
set `U`, a collar `e` and equivariant lifts `h` and `hl` such that:
- `e` is a proper cone end in `U` whose quarter slice is `h`;
- `h` has radius `5r/4` and `hl` has radius `r`;
- the complement of `U` is both the image of `hl` and the image of `Fr`. -/
def HasProperCollar (X : Type) [TopologicalSpace X] [MulAction Circle X]
    (K : Type) [NormedAddCommGroup K] [NormedSpace ℂ K] (rad : X → ℝ) (r : ℝ) (Fr : Set X) : Prop :=
  ∃ (U : Set (QuotientBase (X := X))) (e : C(Ioo (0 : ℝ) 1 × CircleQuotient K, U))
    (h hl : C(UnitSphere K, X)),
    IsOpen U ∧ IsOpenEmbedding e ∧ IsClosed (e '' {q | (q.1 : ℝ) ≤ 3 / 4}) ∧
    IsCompact (endSet e (1 / 2))ᶜ ∧ (∀ (z : Circle) v, h (z • v) = z • h v) ∧
    (∀ (z : Circle) v, hl (z • v) = z • hl v) ∧
    (∀ v, (e (collarQuarter, Quotient.mk _ v) : QuotientBase (X := X)) =
      OrbitPrincipalFiber.projection (h v)) ∧
    (∀ v, rad (h v) = r * (1 + 1 / 4)) ∧ (∀ v, rad (hl v) = r) ∧
    Uᶜ = range (fun v => OrbitPrincipalFiber.projection (hl v)) ∧
    Uᶜ = OrbitPrincipalFiber.projection '' Fr

variable {P E F Z : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- **The actual proper collar of the retained SW base.** -/
theorem actual_retained_collar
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
    (hfinite : FiniteDimensional ℂ (D p).ker)
    (hcompact : IsCompact {x | G x=0 ∧ f1 x=η})
    (m : ℕ) (hm : Module.finrank ℂ (D p).ker = m + 1) :
    let f := equation G f1 p u η
    let R := rightInverse (D p) hD T3
    ∃ hR : (fderiv ℝ f 0).comp R=ContinuousLinearMap.id ℝ (F × Z),
    ∃ hs : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ {x | G x=0 ∧ f1 x=η} ↔
      x ∈ {x | G x=0 ∧ f1 x=η},
    let := originalSolutionAction G f1 u η hs
    let eS := solutionHomeomorph G f1 p u η
    ∃ ε : ℝ, 0 < ε ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ r : ℝ, 0 < r → r < ε →
      let upstairs := eS '' LocalGraphExcision.exterior f
        (kernelProjection (fderiv ℝ f 0) R hR) δ r
      ∃ hup : ∀ (z : Circle) (x : {x : P × E // G x=0 ∧ f1 x=η}), z • x ∈ upstairs ↔ x ∈ upstairs,
      let := CompactCircleSolutionQuotient.invariantSetAction upstairs (fun z x => z • x)
        (fun x => one_smul Circle x) (fun z t x => mul_smul z t x) hup
      (ContinuousSMul Circle upstairs ∧ CompactSpace upstairs ∧ T2Space upstairs ∧
        ∃ s : C(upstairs, E), (∀ (z : Circle) (y : upstairs), s (z • y) = (z : ℂ) • s y) ∧
          ∀ y, s y ≠ 0) ∧
      HasProperCollar upstairs (D p).ker
        (fun y => ‖kernelProjection (fderiv ℝ f 0) R hR (eS.symm y.1).1‖) r
        {y | eS.symm y.1 ∈ frontier (LocalGraphExcision.exterior f
          (kernelProjection (fderiv ℝ f 0) R hR) δ r)} := by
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
  obtain ⟨ε₀, hε₀, δ₀, hδ₀, φ, hφsm, hφ0, -, hval, hrec, hequiv⟩ :=
    exists_equivariant_parametrization (s := Set.univ) isOpen_univ hsm.contDiffOn (Set.mem_univ _)
      hzero R hR (fixedFirst P E) (fixedSecond F Z) heq (rightInverse_circle (D p) hD T3)
  have hφc : ContinuousOn φ (ball 0 ε₀) := hφsm.continuousOn
  let eK : (D p).ker ≃ₗᵢ[ℝ] (fderiv ℝ f 0).ker :=
    (kernelEquiv (D p) L T3 hl).trans
      (LinearIsometryEquiv.ofEq (block (D p) L).ker (fderiv ℝ f 0).ker
        (congrArg (fun A : (P × E) →L[ℝ] F × Z => A.ker) hd.symm))
  have hnt : Nontrivial (D p).ker := Module.finrank_pos_iff.1 (by rw [hm]; omega)
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : (D p).ker)
  let v₀ : UnitSphere (D p).ker := ⟨‖w₀‖⁻¹ • w₀, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw₀)]⟩
  refine ⟨hR, hs, ?_⟩
  intro _ eS
  refine ⟨ε₀ / 2, by positivity, δ₀, hδ₀, fun r hr0 hrε => ?_⟩
  have h2r0 : 2 * r < ε₀ := by linarith
  intro upstairs
  let a0 := zeroAction f (fixedFirst P E) (fixedSecond F Z) heq
  have hball0 := zeroBall_invariant f (hsm.differentiable (by simp) 0)
    R hR (fixedFirst P E) (fixedSecond F Z) heq (rightInverse_circle (D p) hD T3) δ₀ r
  have hEq (z : Circle) (y : {x : P × E // f x = 0}) : eS (z • y) = z • eS y := by
    apply Subtype.ext
    exact recenter_circle p u z y.val
  have hmem (y : {x : P × E // f x = 0}) :
      eS y ∈ upstairs ↔ y ∈ LocalGraphExcision.exterior f (kernelProjection (fderiv ℝ f 0) R hR) δ₀ r := by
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
    (LocalGraphExcision.isCompact_exterior f _ (kernelProjection (fderiv ℝ f 0) R hR).continuous δ₀ r
      hzeroC).image eS.continuous
  have hcont : ContinuousSMul Circle upstairs :=
    ⟨Continuous.subtype_mk (Continuous.subtype_mk
      ((ActualRetainedFramedSpace.continuous_shiftCircle u).comp
        (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_subtype_val).comp continuous_snd))) _) _⟩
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
  have hspin_ne : ∀ y : upstairs, u + y.1.1.2 ≠ 0 := by
    rintro ⟨_, a, ha, rfl⟩ h0
    have ha2 : a.1.2 = 0 := by
      have hp : u + (a.1.2 - u) = a.1.2 := by abel
      rw [← hp]
      exact h0
    have h00 : a.1 = 0 := hred a.1 (congrArg Prod.snd a.2) ha2
    apply ha
    refine ⟨by rw [h00]; exact mem_ball_self hδ₀, ?_⟩
    rw [h00, map_zero, norm_zero]
    exact hr0
  refine ⟨⟨hcont, isCompact_iff_compactSpace.mp hcU, inferInstance,
    ⟨⟨fun y => u + y.1.1.2, continuous_const.add
      (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))⟩,
      fun z y => by
        change u + ((z : ℂ) • (u + y.1.1.2) - u) = (z : ℂ) • (u + y.1.1.2)
        abel,
      hspin_ne⟩⟩, ?_⟩
  have hcU' : CompactSpace upstairs := isCompact_iff_compactSpace.mp hcU
  let πk := kernelProjection (fderiv ℝ f 0) R hR
  have hnormv (s : ℝ) (v : UnitSphere (D p).ker) : ‖(s • eK v : (fderiv ℝ f 0).ker)‖ = |s| := by
    rw [norm_smul, LinearIsometryEquiv.norm_map, mem_sphere_zero_iff_norm.1 v.2, mul_one,
      Real.norm_eq_abs]
  have hball (q : Ico r (2 * r) × UnitSphere (D p).ker) :
      (q.1.1 • eK q.2 : (fderiv ℝ f 0).ker) ∈ ball 0 ε₀ := by
    rw [mem_ball_zero_iff, hnormv, abs_of_pos (hr0.trans_le q.1.2.1)]
    linarith [q.1.2.2]
  have hπφ (q : Ico r (2 * r) × UnitSphere (D p).ker) :
      ‖πk (φ (q.1.1 • eK q.2))‖ = q.1.1 := by
    rw [(hval _ (hball q)).2.2, hnormv, abs_of_pos (hr0.trans_le q.1.2.1)]
  have hext (q : Ico r (2 * r) × UnitSphere (D p).ker) :
      (⟨φ (q.1.1 • eK q.2), (hval _ (hball q)).2.1⟩ : {x : P × E // f x = 0}) ∈
        LocalGraphExcision.exterior f πk δ₀ r := by
    intro hmem
    have h2 : ‖πk (φ (q.1.1 • eK q.2))‖ < r := hmem.2
    rw [hπφ] at h2
    exact absurd q.1.2.1 (not_le.2 h2)
  let par : C(Ico r (2 * r) × UnitSphere (D p).ker, upstairs) :=
    ⟨fun q => ⟨eS ⟨φ (q.1.1 • eK q.2), (hval _ (hball q)).2.1⟩, ⟨_, hext q, rfl⟩⟩,
      (eS.continuous.comp (Continuous.subtype_mk (hφc.comp_continuous
        ((continuous_subtype_val.comp continuous_fst).smul
          (eK.continuous.comp (continuous_subtype_val.comp continuous_snd))) hball) _)).subtype_mk _⟩
  have hrec_par (q : Ico r (2 * r) × UnitSphere (D p).ker) :
      (eS.symm (par q).1).1 = φ (q.1.1 • eK q.2) := by
    change (eS.symm (eS ⟨φ (q.1.1 • eK q.2), _⟩)).1 = _
    rw [Homeomorph.symm_apply_apply]
  have hU (s : ℝ) (v : UnitSphere (D p).ker) (z : Circle) :
      ((s • eK (z • v) : (fderiv ℝ f 0).ker) : P × E) =
        fixedFirst P E z ((s • eK v : (fderiv ℝ f 0).ker) : P × E) := by
    rw [Submodule.coe_smul, Submodule.coe_smul, LinearIsometryEquiv.map_smul]
    rfl
  have hφeq (q : Ico r (2 * r) × UnitSphere (D p).ker) (z : Circle) :
      φ (q.1.1 • eK (z • q.2)) = fixedFirst P E z (φ (q.1.1 • eK q.2)) := by
    have h1 := hequiv z (q.1.1 • eK q.2) (hball q)
    rw [← hU, kernelProjection_apply_ker] at h1
    exact h1
  have par_smul : ∀ s (z : Circle) v, par (s, z • v) = z • par (s, v) := by
    intro s z v
    apply Subtype.ext
    apply Subtype.ext
    change recenter p u (φ (s.1 • eK (z • v))) =
      UniversalCircle4.shiftCircle u z (recenter p u (φ (s.1 • eK v)))
    rw [hφeq (s, v) z, recenter_circle]
  let Gs : Set upstairs := {y | (eS.symm y.1).1 ∈ ball 0 δ₀}
  have hx_cont : Continuous fun y : upstairs => (eS.symm y.1).1 :=
    continuous_subtype_val.comp (eS.symm.continuous.comp (continuous_subtype_val))
  let rad : upstairs → ℝ := fun y => ‖πk (eS.symm y.1).1‖
  have hrad_cont : Continuous rad := continuous_norm.comp (πk.continuous.comp hx_cont)
  have hunit (w : (fderiv ℝ f 0).ker) (hw : w ≠ 0) :
      eK.symm (‖w‖⁻¹ • w) ∈ sphere (0 : (D p).ker) 1 := by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
  let angK : (fderiv ℝ f 0).ker → UnitSphere (D p).ker := fun w =>
    open Classical in if hw : w = 0 then v₀ else ⟨eK.symm (‖w‖⁻¹ • w), hunit w hw⟩
  have hangK (w : (fderiv ℝ f 0).ker) (hw : w ≠ 0) : ((angK w : (D p).ker)) = eK.symm (‖w‖⁻¹ • w) := by
    dsimp only [angK]
    rw [dite_eq_right hw]
  have hangK_cont : ContinuousOn angK {w | w ≠ 0} := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h : ({w | w ≠ 0} : Set (fderiv ℝ f 0).ker).domRestrict angK =
        fun w : {w : (fderiv ℝ f 0).ker | w ≠ 0} =>
          (⟨eK.symm (‖(w : (fderiv ℝ f 0).ker)‖⁻¹ • (w : (fderiv ℝ f 0).ker)), hunit w w.2⟩ :
            UnitSphere (D p).ker) := by
      funext w
      apply Subtype.ext
      exact hangK w w.2
    rw [h]
    exact Continuous.subtype_mk (eK.symm.continuous.comp
      (((continuous_norm.comp continuous_subtype_val).inv₀
        (fun w => norm_ne_zero_iff.2 w.2)).smul continuous_subtype_val)) _
  let ang : upstairs → UnitSphere (D p).ker := fun y => angK (πk (eS.symm y.1).1)
  have hkey (y : upstairs) (hy : r ≤ rad y) : πk (eS.symm y.1).1 ≠ 0 := by
    intro h0
    have : rad y = 0 := by
      change ‖πk (eS.symm y.1).1‖ = 0
      rw [h0, norm_zero]
    linarith
  have hang : ContinuousOn ang (Gs ∩ {y | r < rad y}) := by
    refine hangK_cont.comp (πk.continuous.comp hx_cont).continuousOn ?_
    intro y hy
    exact hkey y hy.2.le
  have hle (y : upstairs) (hy : y ∈ Gs) : r ≤ rad y := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨a, ha, hya⟩ := y.2
    have hxa : eS.symm y.1 = a := by rw [← hya, Homeomorph.symm_apply_apply]
    apply ha
    rw [← hxa]
    exact ⟨hy, hlt⟩
  have hpar_rad_ang (y : upstairs) (hy : y ∈ Gs) (h2 : rad y < 2 * r) :
      par (⟨rad y, hle y hy, h2⟩, ang y) = y := by
    have hne := hkey y (hle y hy)
    have hw : ((rad y) • eK (ang y) : (fderiv ℝ f 0).ker) = πk (eS.symm y.1).1 := by
      change rad y • eK (angK (πk (eS.symm y.1).1) : (D p).ker) = _
      rw [hangK _ hne, LinearIsometryEquiv.apply_symm_apply, smul_smul]
      change (‖πk (eS.symm y.1).1‖ * ‖πk (eS.symm y.1).1‖⁻¹) • πk (eS.symm y.1).1 = _
      rw [mul_inv_cancel₀ (norm_ne_zero_iff.2 hne), one_smul]
    apply Subtype.ext
    change eS ⟨φ (rad y • eK (ang y)), _⟩ = y.1
    have hφx : φ (πk (eS.symm y.1).1) = (eS.symm y.1).1 := hrec _ hy (eS.symm y.1).2
    have hpt : (⟨φ (rad y • eK (ang y)), (hval _ (hball (⟨rad y, hle y hy, h2⟩, ang y))).2.1⟩ :
        {x : P × E // f x = 0}) = eS.symm y.1 := by
      apply Subtype.ext
      change φ (rad y • eK (ang y)) = _
      rw [hw, hφx]
    rw [hpt, Homeomorph.apply_symm_apply]
  let S : RadialGraph upstairs (D p).ker r :=
    { par := par
      par_smul := par_smul
      G := Gs
      isOpen_G := isOpen_ball.preimage hx_cont
      rad := rad
      continuousOn_rad := hrad_cont.continuousOn
      ang := ang
      continuousOn_ang := hang
      par_mem := fun q => by
        change (eS.symm (par q).1).1 ∈ ball 0 δ₀
        rw [hrec_par]
        exact (hval _ (hball q)).1
      rad_par := fun q => by
        change ‖πk (eS.symm (par q).1).1‖ = q.1
        rw [hrec_par, hπφ]
      ang_par := fun q => by
        change angK (πk (eS.symm (par q).1).1) = q.2
        rw [hrec_par, (hval _ (hball q)).2.2]
        have hpos : 0 < (q.1 : ℝ) := hr0.trans_le q.1.2.1
        have hne : (q.1.1 • eK q.2 : (fderiv ℝ f 0).ker) ≠ 0 := by
          intro h0
          have := congrArg norm h0
          rw [hnormv, norm_zero, abs_of_pos hpos] at this
          linarith
        apply Subtype.ext
        rw [hangK _ hne, hnormv, abs_of_pos hpos, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul,
          LinearIsometryEquiv.symm_apply_apply]
      le_rad := hle
      par_rad_ang := hpar_rad_ang }
  obtain ⟨hcB, htB⟩ := SpinorFramedBundle.compact_t2_base (X := upstairs)
  have := hfinite
  have hpD : ProperSpace (D p).ker := FiniteDimensional.proper ℂ _
  have hpK : ProperSpace (fderiv ℝ f 0).ker := ⟨fun x R => by
    have h := eK.toIsometryEquiv.image_closedBall (eK.symm x) R
    have hx : eK.toIsometryEquiv (eK.symm x) = x := eK.apply_symm_apply x
    rw [hx] at h
    rw [← h]
    exact (isCompact_closedBall _ _).image eK.continuous⟩
  have hfront := LocalGraphExcision.frontier_exterior f πk πk.continuous hr0 (by linarith : r < ε₀)
    φ hφc hval hrec (δ := δ₀)
  let hl := parAt S (radiusAt r le_rfl (r_lt_two_r hr0))
  have hFr : {y : upstairs | eS.symm y.1 ∈ frontier (LocalGraphExcision.exterior f πk δ₀ r)} =
      range hl := by
    ext y
    rw [mem_ofPred_eq, hfront]
    constructor
    · rintro ⟨hy, hyr⟩
      have h2 : rad y < 2 * r := by
        change ‖πk (eS.symm y.1).1‖ < 2 * r
        rw [hyr]
        linarith
      refine ⟨ang y, ?_⟩
      have hp := hpar_rad_ang y hy h2
      have hs : (⟨rad y, hle y hy, h2⟩ : Ico r (2 * r)) = radiusAt r le_rfl (r_lt_two_r hr0) :=
        Subtype.ext hyr
      rw [hs] at hp
      exact hp
    · rintro ⟨v, rfl⟩
      exact ⟨S.par_mem _, S.rad_par _⟩
  exact ⟨interiorSet hr0 S, collar hr0 S, quarterLift hr0 S, hl,
    (isCompact_frontierSet hr0 S).isClosed.isOpen_compl, isOpenEmbedding_collar hr0 S,
    isClosed_collar_image hr0 S, isCompact_collar_complement hr0 S, quarterLift_smul hr0 S,
    fun z v => S.par_smul _ z v, collar_quarter hr0 S, fun v => S.rad_par _, fun v => S.rad_par _,
    compl_compl _, (compl_compl _).trans ((range_comp _ _).trans
      (congrArg (fun A => OrbitPrincipalFiber.projection '' A) hFr).symm)⟩

end IndexTheory.Index.ActualRetainedCollar
#lint- only unusedArguments simpNF checkType synTaut
