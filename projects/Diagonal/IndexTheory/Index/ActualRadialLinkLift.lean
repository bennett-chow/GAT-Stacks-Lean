import IndexTheory.Index.ActualRetainedFramedSpace
import IndexTheory.Index.ReducibleProjectiveLink
import Mathlib.Tactic.Linter

/-!
# The actual radial link lifts the Dirac-kernel sphere equivariantly

In the original Coulomb-slice SW model, at a regular parameter with onto Dirac operator,
Codex's equivariant implicit-function parametrization (`exists_weightOne_radialLink`)
gives, for every small radius `r`, a weight-one equivariant homeomorphism from the unit
sphere of the actual Dirac kernel `ker D_p` onto the actual radial link of the recentered
equation.

Hence the unit sphere of `ker D_p` maps equivariantly into the actual recentered zero set,
onto points of kernel radius exactly `r` (the link homeomorphism itself is not exported).

`actual_retained_lift` composes this with the actual recentering homeomorphism. Take an
excision radius `r` and a strictly larger lift radius `r'`, both below the link and
free-excision thresholds. The lift at radius `r'` then maps equivariantly into Codex's
actual retained configuration set at radius `r`, at points of kernel radius `r' > r`.
These points avoid the radius-`r` frontier of the retained set.

This is the equivariant lift that the framed whole-boundary obstruction asks for.
Constructing the collar `e` through it is not done here.
-/
noncomputable section
set_option autoImplicit false
namespace IndexTheory.Index.ActualRadialLinkLift
open Set Metric Topology
open OriginalProductCircleAction ReducibleBlockSplitting ReducibleEquationRecenter
open SplitSubmersionLevelSet EquivariantRadialLink EquivariantExcisionGraph ZeroSetCircleExcision
open RecenterSolutionQuotient
open IndexTheory.Donaldson
open scoped ContDiff

variable {P E F Z : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The unit sphere of the actual Dirac kernel maps equivariantly onto the actual radial
link of the recentered SW equation at every small radius. -/
theorem exists_actual_radial_lift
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
    (p : P) (η : Z) (hη : -(c+L p)=η) (hD : Function.Surjective (D p)) :
    let f := equation G f1 p u η
    let R := rightInverse (D p) hD T3
    ∃ hR : (fderiv ℝ f 0).comp R=ContinuousLinearMap.id ℝ (F × Z),
    ∃ ε : ℝ, 0 < ε ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ r : ℝ, 0 < r → r < ε →
      ∃ ψ : C(ComplexProjectiveLink.UnitSphere (D p).ker, P × E),
        (∀ v, f (ψ v) = 0 ∧ ψ v ∈ ball 0 δ ∧ ‖kernelProjection (fderiv ℝ f 0) R hR (ψ v)‖ = r) ∧
        (∀ (z : Circle) v, ψ (z • v) = fixedFirst P E z (ψ v)) := by
  intro f R
  obtain ⟨hsm, hzero, hd, heq⟩ := equation_analysis G f1 D L B c u hG hf1 hg hB hinv p η hη
  have hR : (fderiv ℝ f 0).comp R=ContinuousLinearMap.id ℝ (F × Z) := by
    change (fderiv ℝ (equation G f1 p u η) 0).comp R=_
    rw [hd]
    exact comp_rightInverse (D p) hD L T3 hr
  let eK : (D p).ker ≃ₗᵢ[ℝ] (fderiv ℝ f 0).ker :=
    (kernelEquiv (D p) L T3 hl).trans
      (LinearIsometryEquiv.ofEq (block (D p) L).ker (fderiv ℝ f 0).ker
        (congrArg (fun A : (P × E) →L[ℝ] F × Z => A.ker) hd.symm))
  obtain ⟨ε, hε, δ, hδ, hlink⟩ := exists_weightOne_radialLink (s := Set.univ) isOpen_univ
    hsm.contDiffOn (Set.mem_univ _) hzero R hR (fixedFirst P E) (fixedSecond F Z) heq
    (rightInverse_circle (D p) hD T3) eK (fun z v => rfl)
  refine ⟨hR, ε, hε, δ, hδ, fun r hr0 hrε => ?_⟩
  obtain ⟨e, -, hequiv⟩ := hlink r hr0 hrε
  refine ⟨⟨fun v => (e v : P × E), continuous_subtype_val.comp e.continuous⟩, fun v => ?_,
    fun z v => hequiv z v⟩
  have hm := (e v).2
  exact ⟨hm.2.1, hm.1, hm.2.2⟩

/-- **The actual equivariant lift into the retained set.** For an excision radius `r` and
a strictly larger lift radius `r'` below both thresholds, the unit sphere of the actual
Dirac kernel maps equivariantly into Codex's actual retained configuration set at radius
`r`. Its image consists of actual radial-link points of kernel radius `r' > r`, away from
the radius-`r` frontier. The retained set is at the same time a compact Hausdorff framed
circle space with nowhere-vanishing physical spinor (`ActualRetainedFramedSpace`). -/
theorem actual_retained_lift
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
    (hcompact : IsCompact {x | G x=0 ∧ f1 x=η}) :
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
      ∀ r' : ℝ, r < r' → r' < ε →
      ∃ h : C(ComplexProjectiveLink.UnitSphere (D p).ker, upstairs),
        (∀ (z : Circle) v, h (z • v) = z • h v) ∧
        ∀ v, ‖kernelProjection (fderiv ℝ f 0) R hR (eS.symm (h v).1).1‖ = r' := by
  intro f R
  obtain ⟨hR, hs, ε₁, hε₁, δ₁, hδ₁, hdata⟩ := ActualRetainedFramedSpace.actual_retained_framed_space
    G f1 D L B c u hG hf1 hg hB hinv T3 hr hl p η hη hD hfinite hcompact
  obtain ⟨hR', ε₂, hε₂, δ₂, hδ₂, hlift⟩ := exists_actual_radial_lift
    G f1 D L B c u hG hf1 hg hB hinv T3 hr hl p η hη hD
  refine ⟨hR, hs, ?_⟩
  intro _ eS
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, δ₁, hδ₁, fun r hr0 hrε => ?_⟩
  intro upstairs
  obtain ⟨hup, hframed⟩ := hdata r hr0 (lt_of_lt_of_le hrε (min_le_left _ _))
  refine ⟨hup, ?_⟩
  intro _
  refine ⟨hframed, fun r' hrr' hr'ε => ?_⟩
  obtain ⟨ψ, hψ, hψeq⟩ := hlift r' (hr0.trans hrr') (lt_of_lt_of_le hr'ε (min_le_right _ _))
  have hnorm (v : ComplexProjectiveLink.UnitSphere (D p).ker) :
      ‖kernelProjection (fderiv ℝ f 0) R hR (ψ v)‖ = r' := (hψ v).2.2
  have hext (v : ComplexProjectiveLink.UnitSphere (D p).ker) :
      (⟨ψ v, (hψ v).1⟩ : {x : P × E // f x = 0}) ∈
        LocalGraphExcision.exterior f (kernelProjection (fderiv ℝ f 0) R hR) δ₁ r := by
    intro hmem
    have h2 : ‖kernelProjection (fderiv ℝ f 0) R hR (ψ v)‖ < r := hmem.2
    rw [hnorm v] at h2
    exact lt_asymm h2 hrr'
  refine ⟨⟨fun v => ⟨eS ⟨ψ v, (hψ v).1⟩, ⟨_, hext v, rfl⟩⟩,
    Continuous.subtype_mk (eS.continuous.comp (Continuous.subtype_mk ψ.continuous _)) _⟩,
    fun z v => ?_, fun v => ?_⟩
  · apply Subtype.ext
    apply Subtype.ext
    change recenter p u (ψ (z • v)) = UniversalCircle4.shiftCircle u z (recenter p u (ψ v))
    rw [hψeq, recenter_circle]
  · change ‖kernelProjection (fderiv ℝ f 0) R hR (eS.symm (eS ⟨ψ v, (hψ v).1⟩)).1‖ = r'
    rw [Homeomorph.symm_apply_apply]
    exact hnorm v

end IndexTheory.Index.ActualRadialLinkLift
#lint- only unusedArguments simpNF checkType synTaut
