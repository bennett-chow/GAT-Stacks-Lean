import IndexTheory.Index.EquivariantExcisionGraph
import IndexTheory.Index.ReducibleRadialCharts
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.SameGraphRadiusExcision
open Set Metric Topology
open SplitSubmersionLevelSet EquivariantImplicitGraph EquivariantRadialRegularity
open EquivariantRadiusPhaseChart EquivariantExcisionGraph EquivariantRadialLink
open scoped ContDiff

variable {A E F W : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedSpace ℝ W]
  [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W]

/-- ONE actual equivariant IFT graph simultaneously determines the entire
excision frontier, its projective radial link and the smooth equation/phase/radius
charts. No independent radial graph or nearby split premise is introduced. -/
theorem exists_same_graph_radius_excision
    {f : A × E → F} {s : Set (A × E)} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    (h0 : (0 : A × E) ∈ s) (hf0 : f 0=0)
    (R : F →L[ℝ] A × E)
    (hR : (fderiv ℝ f 0).comp R=ContinuousLinearMap.id ℝ F)
    (U : Circle →* (A × E) ≃ₗᵢ[ℝ] (A × E)) (V : Circle →* F ≃ₗᵢ[ℝ] F)
    (hU : ∀ (z : Circle) x, U z x=(x.1,(z : ℂ) • x.2))
    (heq : ∀ z x, f (U z x)=V z (f x))
    (hReq : ∀ z y, R (V z y)=U z (R y))
    (eK : W ≃ₗᵢ[ℝ] (fderiv ℝ f 0).ker)
    (hweight : ∀ (z : Circle) (v : W), (eK (z • v) : A × E)=U z (eK v)) :
    let D0 := fderiv ℝ f 0
    let P := kernelProjection D0 R hR
    ∃ ε : ℝ, 0<ε ∧ ∃ δ : ℝ, 0<δ ∧ ∃ φ : D0.ker → A × E,
      ContDiffOn ℝ ∞ φ (ball 0 ε) ∧ φ 0=0 ∧
      (∀ v ∈ ball 0 ε, φ v ∈ s ∧ φ v ∈ ball 0 δ ∧ f (φ v)=0 ∧ P (φ v)=v) ∧
      (∀ x ∈ ball 0 δ, f x=0 → φ (P x)=x) ∧
      (∀ r : ℝ, 0<r → r<ε →
        IsOpen (LocalGraphExcision.zeroBall f P δ r) ∧
        frontier (LocalGraphExcision.exterior f P δ r)=
          {x : {x : A × E // f x=0} | x.val ∈ ball 0 δ ∧ ‖P x.val‖=r} ∧
        (IsCompact {x | f x=0} → IsCompact (LocalGraphExcision.exterior f P δ r)) ∧
        Nonempty (Quotient (ambientOrbitSetoid U (radialLink f P δ r)) ≃ₜ
          Projectivization ℂ W)) ∧
      (∀ v ∈ ball 0 ε, v≠0 → ∀ ℓ : E →L[ℂ] ℂ, 0<(ℓ (φ v).2).re →
        let J := radiusPhaseEquation f ℓ P (‖v‖^2)
        let D := fderiv ℝ J (φ v)
        ∃ S : ((F × ℝ) × ℝ) →L[ℝ] A × E,
        ∃ hS : D.comp S=ContinuousLinearMap.id ℝ ((F × ℝ) × ℝ),
        ∃ e : OpenPartialHomeomorph (A × E) (D.ker × ((F × ℝ) × ℝ)),
          (e : (A × E) → D.ker × ((F × ℝ) × ℝ))=coordinateMap D S hS J ∧
          φ v ∈ e.source ∧ e.source ⊆ {x | x ∈ s ∧ 0<(ℓ x.2).re} ∧
          ContDiffOn ℝ ∞ e.symm e.target) := by
  dsimp only
  let D0 := fderiv ℝ f 0
  let P := kernelProjection D0 R hR
  let : FiniteDimensional ℝ W := FiniteDimensional.trans ℝ ℂ W
  let : FiniteDimensional ℝ D0.ker :=
    FiniteDimensional.of_injective eK.symm.toLinearMap eK.symm.injective
  let : ProperSpace D0.ker := inferInstance
  let : InnerProductSpace ℝ W := ReducibleRadialCharts.compatibleRealInner W
  obtain ⟨e0,he0,h0e,he0s,hei0⟩ := exists_smooth_coordinateChart hs hf h0 R hR
  obtain ⟨ε,hε,δ,hδ,φ,hsm,hφ0,_,hval,hrec,hequiv,hreg⟩ :=
    exists_regular_equivariant_parametrization eK.symm e0.open_source
      (hf.mono he0s) h0e hf0 R hR U V heq hReq
  have hD0 := fderiv_equivariant_at_zero
    ((hf.contDiffAt (hs.mem_nhds h0)).differentiableAt (by simp)) U V heq
  have hinv : ∀ (z : Circle) x, radiusSq P (x.1,(z : ℂ) • x.2)=radiusSq P x := by
    intro z x
    unfold radiusSq
    rw [← hU z x,kernelProjection_equivariant D0 R hR U V hD0 hReq,
      LinearIsometry.norm_map]
  have hEq : ∀ (z : Circle) x, f (x.1,(z : ℂ) • x.2)=V z (f x) := by
    intro z x
    rw [← hU z x]
    exact heq z x
  refine ⟨ε,hε,δ,hδ,φ,hsm,hφ0,
    (fun v hv => ⟨he0s (hval v hv).1,(hval v hv).2⟩),hrec,?_,?_⟩
  · intro r hr hrε
    obtain ⟨link,hlink⟩ := weightOne_link_of_graph f D0 R hR U eK hweight
      hr hrε φ hsm.continuousOn (fun v hv => (hval v hv).2) hrec hequiv
    exact ⟨LocalGraphExcision.isOpen_zeroBall f P P.continuous δ r,
      LocalGraphExcision.frontier_exterior f P P.continuous hr hrε φ hsm.continuousOn
        (fun v hv => (hval v hv).2) hrec,
      LocalGraphExcision.isCompact_exterior f P P.continuous δ r,
      ⟨weightOneQuotientHomeomorph U _ link hlink⟩⟩
  · intro v hv hn ℓ hpos
    have hfd : DifferentiableAt ℝ f (φ v) :=
      (hf.contDiffAt (hs.mem_nhds (he0s (hval v hv).1))).differentiableAt (by simp)
    have hright := chartEquationRightInverse_spec e0 he0 hei0 (hval v hv).1 hfd
    let w := fderiv ℝ φ v v
    have hw : fderiv ℝ f (φ v) w=0 :=
      congrArg (fun T : D0.ker →L[ℝ] F => T v) (hreg v hv).1
    have hwr : fderiv ℝ (radiusSq P) (φ v) w≠0 := by
      rw [(hreg v hv).2.2.1]
      exact mul_ne_zero (by norm_num) (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))
    obtain ⟨hB,e,he,hxe,hes,hei⟩ := exists_radius_phase_chart hs hf ℓ P eK.symm (‖v‖^2)
      (he0s (hval v hv).1) (hval v hv).2.2.1 hpos
      (chartEquationRightInverse e0 (φ v)) hright V hEq hinv w hw hwr
    exact ⟨_,hB,e,he,hxe,hes,hei⟩

end IndexTheory.Index.SameGraphRadiusExcision
#lint- only unusedArguments simpNF synTaut
