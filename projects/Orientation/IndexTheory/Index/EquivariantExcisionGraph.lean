import IndexTheory.Index.LocalGraphExcision
import IndexTheory.Index.EquivariantRadialLink
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.EquivariantExcisionGraph
open Set Metric Topology
open SplitSubmersionLevelSet EquivariantImplicitGraph EquivariantRadialLink
open scoped ContDiff
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The actual graph constructed by IFT supplies the weight-one radial link
at the SAME radii used for the full-frontier calculation. No second unrelated
IFT neighborhood is chosen. -/
theorem weightOne_link_of_graph
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
    (f : E → F) (D : E →L[ℝ] F) (R : F →L[ℝ] E)
    (hR : D.comp R=ContinuousLinearMap.id ℝ F)
    (U : Circle →* E ≃ₗᵢ[ℝ] E) (eK : W ≃ₗᵢ[ℝ] D.ker)
    (hweight : ∀ (z : Circle) (v : W), (eK (z • v) : E)=U z (eK v))
    {ε δ r : ℝ} (hr : 0 < r) (hrε : r < ε) (φ : D.ker → E)
    (hφ : ContinuousOn φ (ball 0 ε))
    (hval : ∀ v ∈ ball 0 ε, φ v ∈ ball 0 δ ∧ f (φ v)=0 ∧
      kernelProjection D R hR (φ v)=v)
    (hrec : ∀ x ∈ ball 0 δ, f x=0 → φ (kernelProjection D R hR x)=x)
    (hequiv : ∀ z (v : D.ker), v ∈ ball 0 ε →
      φ (kernelProjection D R hR (U z v))=U z (φ v)) :
    ∃ e : sphere (0 : W) 1 ≃ₜ radialLink f (kernelProjection D R hR) δ r,
      ∀ (z : Circle) (v : sphere (0 : W) 1), (e (z • v) : E)=U z (e v) := by
  let P := kernelProjection D R hR
  let eS := kernelSphereCoordinates eK hr
  let e := eS.trans (parametrizedLinkHomeomorph f P hrε φ hφ hval hrec)
  have hsmall (v : sphere (0 : W) 1) : r • eK v ∈ ball 0 ε := by
    rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos hr,
      eK.norm_map,mem_sphere_zero_iff_norm.mp v.property,mul_one]
    exact hrε
  refine ⟨e,?_⟩
  intro z v
  change φ (r • eK (z • (v : W)))=U z (φ (r • eK v))
  have hp : P (U z ((r • eK v : D.ker) : E))=r • eK (z • (v : W)) := by
    have hh : U z ((r • eK v : D.ker) : E)=((r • eK (z • (v : W)) : D.ker) : E) := by
      change U z (r • (eK v : E))=r • (eK (z • (v : W)) : E)
      rw [map_smul,hweight]
    rw [hh,kernelProjection_apply_ker]
  have hh := hequiv z (r • eK v) (hsmall v)
  change φ (P (U z ((r • eK v : D.ker) : E)))=_ at hh
  rw [hp] at hh
  exact hh

/-- Explicit outputs of genuine finite-kernel IFT excision. The entire
zero-set frontier and projective radial link refer to the SAME constructed
kernel projection and SAME radius. The compactness implication retains the
actual full-zero-set compactness premise until its geometric producer is used. -/
def ExcisionGraphData
    (f : E → F) (R : F →L[ℝ] E)
    (hR : (fderiv ℝ f 0).comp R=ContinuousLinearMap.id ℝ F)
    (U : Circle →* E ≃ₗᵢ[ℝ] E)
    (W : Type*) [NormedAddCommGroup W] [NormedSpace ℂ W] : Prop :=
    let P := kernelProjection (fderiv ℝ f 0) R hR
    ∃ ε : ℝ, 0 < ε ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ r : ℝ, 0 < r → r < ε →
      IsOpen (LocalGraphExcision.zeroBall f P δ r) ∧
      frontier (LocalGraphExcision.exterior f P δ r)=
        {x : {x : E // f x=0} | x.val ∈ ball 0 δ ∧ ‖P x.val‖=r} ∧
      (IsCompact {x : E | f x=0} → IsCompact (LocalGraphExcision.exterior f P δ r)) ∧
      Nonempty (Quotient (ambientOrbitSetoid U (radialLink f P δ r)) ≃ₜ
        Projectivization ℂ W)

/-- Construct finite-kernel excision frontier and projective link from ONE
actual equivariant IFT graph. No graph, compactification or boundary model is
assumed. This is the complete topological frontier calculation upstairs;
smooth boundary charts and orientation are separate conclusions. -/
theorem exists_excision_graph [CompleteSpace E]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W]
    {f : E → F} {s : Set E} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    (h0 : (0 : E) ∈ s) (hf0 : f 0=0)
    (R : F →L[ℝ] E)
    (hR : (fderiv ℝ f 0).comp R=ContinuousLinearMap.id ℝ F)
    (U : Circle →* E ≃ₗᵢ[ℝ] E) (V : Circle →* F ≃ₗᵢ[ℝ] F)
    (heq : ∀ z x, f (U z x)=V z (f x))
    (hReq : ∀ z y, R (V z y)=U z (R y))
    (eK : W ≃ₗᵢ[ℝ] (fderiv ℝ f 0).ker)
    (hweight : ∀ (z : Circle) (v : W), (eK (z • v) : E)=U z (eK v)) :
    ExcisionGraphData f R hR U W := by
  let : FiniteDimensional ℝ W := FiniteDimensional.trans ℝ ℂ W
  let : FiniteDimensional ℝ (fderiv ℝ f 0).ker :=
    FiniteDimensional.of_injective eK.symm.toLinearMap eK.symm.injective
  let : ProperSpace (fderiv ℝ f 0).ker := inferInstance
  obtain ⟨ε,hε,δ,hδ,φ,hφ,_,_,hval,hrec,hequiv⟩ :=
    exists_equivariant_parametrization hs hf h0 hf0 R hR U V heq hReq
  let P := kernelProjection (fderiv ℝ f 0) R hR
  refine ⟨ε,hε,δ,hδ,?_⟩
  intro r hr hrε
  obtain ⟨e,he⟩ := weightOne_link_of_graph f (fderiv ℝ f 0) R hR U eK hweight
    hr hrε φ hφ.continuousOn hval hrec hequiv
  exact ⟨LocalGraphExcision.isOpen_zeroBall f P P.continuous δ r,
    LocalGraphExcision.frontier_exterior f P P.continuous hr hrε φ hφ.continuousOn hval hrec,
    LocalGraphExcision.isCompact_exterior f P P.continuous δ r,
    ⟨weightOneQuotientHomeomorph U _ e he⟩⟩
end IndexTheory.Index.EquivariantExcisionGraph
#lint- only unusedArguments simpNF synTaut
