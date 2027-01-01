import IndexTheory.Index.PhysicalAmbientProjectionFormula
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace IndexTheory.Index.PhysicalAmbientProjectionSmooth
open Set Topology Filter RegularPhaseSlice PhysicalOpenPhaseDomain OrbitPrincipalFiber
open PhysicalAmbientQuotientManifold
open scoped ContDiff Manifold
variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  (S : Set (P × E)) (u : E)
  (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ S ↔ x ∈ S)
  [a : MulAction Circle S] (hc : ContinuousSMul Circle S)
  (ha : ∀ (z : Circle) (x : S), (z • x).val=UniversalCircle4.shiftCircle u z x.val)
  (hopen : IsOpen S) (l₀ : E →L[ℂ] ℂ) (h₀ : Nonempty S → l₀≠0)
  (w : ∀ q : UniversalCircleQuotient4.orbitQuotient a, Witness S u hS hc ha hopen q)
  {V H X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {J : ModelWithCorners ℝ V H}

/-- A genuinely smooth family of original representatives projects smoothly
to the actual ambient quotient atlas. The representative is required only on
the source family; no global quotient section or regularity theorem is assumed. -/
theorem projection_contMDiffAt (f : X → S) (x : X)
    (hf : ContMDiffAt J 𝓘(ℝ,P × E) ∞ (fun y => (f y).val) x) :
    let := chartedSpace S u hS hc ha hopen l₀ h₀ w
    ContMDiffAt J 𝓘(ℝ,(phaseFunctional (A := P) l₀).ker) ∞
      (fun y => projection (f y)) x := by
  dsimp only
  let := chartedSpace S u hS hc ha hopen l₀ h₀ w
  let q : UniversalCircleQuotient4.orbitQuotient a := projection (f x)
  let := (w q).domainNonempty
  let c := PhysicalOpenPhaseChart.chart S u hS a hc ha (w q).functional hopen
  let d := PhysicalPhaseCommonModel.coordinates (P := P) (w q).functional l₀
    (w q).nonzero (h₀ ⟨q.out⟩)
  have hn : (w q).functional (u+(f x).val.2)≠0 :=
    (PhysicalOpenPhaseTransition.projection_mem_source S u hS hc ha hopen
      (w q).functional (f x)).mp (w q).covers
  have hcont : ContinuousAt f x := IsInducing.subtypeVal.continuousAt_iff.mpr hf.continuousAt
  have hproj : ContinuousAt (fun y => projection (f y)) x :=
    continuous_quot_mk.continuousAt.comp hcont
  apply contMDiffAt_iff_target.mpr
  refine ⟨hproj,?_⟩
  let g : X → (phaseFunctional (A := P) l₀).ker := fun y =>
    d (PhysicalPhaseNormalization.normalize (w q).functional (w q).nonzero
      ((f y).val.1,u+(f y).val.2))
  have hshift : ContMDiffAt J 𝓘(ℝ,P × E) ∞
      (fun y => ((f y).val.1,u+(f y).val.2)) x :=
    ((contDiff_fst.prodMk (contDiff_const.add contDiff_snd) :
      ContDiff ℝ ∞ (fun v : P × E => (v.1,u+v.2))).contDiffAt.contMDiffAt).comp x hf
  have hnormalize : ContMDiffAt J 𝓘(ℝ,(phaseFunctional (A := P) (w q).functional).ker) ∞
      (fun y => PhysicalPhaseNormalization.normalize (w q).functional (w q).nonzero
        ((f y).val.1,u+(f y).val.2)) x :=
    ContMDiffAt.comp
      (f := fun y => ((f y).val.1,u+(f y).val.2))
      (g := PhysicalPhaseNormalization.normalize (P := P) (w q).functional (w q).nonzero)
      x (PhysicalPhaseNormalization.normalize_contDiffAt (w q).functional (w q).nonzero
        ((f x).val.1,u+(f x).val.2) hn).contMDiffAt hshift
  have hg : ContMDiffAt J 𝓘(ℝ,(phaseFunctional (A := P) l₀).ker) ∞ g x :=
    d.contDiff.contDiffAt.contMDiffAt.comp x hnormalize
  apply hg.congr_of_eventuallyEq
  have hevent : ∀ᶠ y in 𝓝 x, (w q).functional (u+(f y).val.2)≠0 :=
    (((w q).functional.continuous.continuousAt.comp
      (continuousAt_const.add hf.continuousAt.snd)).preimage_mem_nhds
        (isOpen_ne.mem_nhds hn))
  filter_upwards [hevent] with y hy
  change d (c (projection (f y)))=g y
  exact congrArg d (PhysicalAmbientProjectionFormula.chart_projection S u hS hc ha hopen
    (w q).functional (w q).nonzero (f y) hy)

end IndexTheory.Index.PhysicalAmbientProjectionSmooth
set_option pp.universes true
set_option pp.fullNames true
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
#check @IndexTheory.Index.PhysicalAmbientProjectionSmooth.projection_contMDiffAt
#print axioms IndexTheory.Index.PhysicalAmbientProjectionSmooth.projection_contMDiffAt
#lint- only unusedArguments simpNF synTaut
