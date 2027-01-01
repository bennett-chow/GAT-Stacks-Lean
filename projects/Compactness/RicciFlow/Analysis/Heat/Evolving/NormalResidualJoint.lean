/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalOperatorJoint
import RicciFlow.Geometry.Operator.Laplacian.FamilyRegularity

/-!
# Joint positive-gap regularity of the actual residual action

The actual parametrix is jointly smooth in both times and the output point.
Its genuine later-time derivative minus its actual spatial generator is the
original residual integral. This proves joint residual regularity for every
finite parametrix order without requiring a smooth input.
-/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold MeasureTheory Filter ChartedSpace
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
/-- The original residual integral is jointly smooth in both times and the
output point on the strict time triangle. The fixed input is only continuous. -/
theorem NormalParametrixAtlas.contMDiffOn_residualOperator_joint
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ} (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    {J : Set ℝ} (hJ : IsOpen J) (hJJ₀ : J ⊆ J₀)
    (d : NormalParametrixAtlas b g Q J₀ J) (N : ℕ) (φ : M → ℝ) (hφ : Continuous φ) :
    ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : (ℝ × ℝ) × M => normalResidualOperator g Q d.coefficients
        d.domain d.radius N p.1.1 p.1.2 φ p.2)
      ({p : ℝ × ℝ | p.1 ∈ J ∧ p.2 ∈ J ∧ p.1 < p.2} ×ˢ univ) := by
  let T := {p : ℝ × ℝ | p.1 ∈ J ∧ p.2 ∈ J ∧ p.1 < p.2}
  have hT : IsOpen T := (hJ.preimage continuous_fst).inter
    ((hJ.preimage continuous_snd).inter (isOpen_lt continuous_fst continuous_snd))
  let U (p : ℝ × ℝ) := normalParametrixOperator g d.coefficients d.domain d.radius N p.1 p.2 φ
  have hu : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry U) (T ×ˢ univ) :=
    d.contMDiffOn_operator_joint b g hJ₀ hg Q hJ hJJ₀ N φ hφ
  have hd : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : (ℝ × ℝ) × M => fderiv ℝ (fun q => U q p.2) p.1 (0, 1)) (T ×ˢ univ) := by
    intro p hp
    exact (((hu.contMDiffAt ((hT.prod isOpen_univ).mem_nhds hp)).fderiv_fst
      (m := ∞) (by simp)).clm_apply (contMDiffAt_const (c := ((0, 1) : ℝ × ℝ)))).contMDiffWithinAt
  have hlap := contMDiffOn_laplacian_metricFamily g hJ₀ hg hT Prod.snd contDiffOn_snd
    (fun p hp => hJJ₀ hp.2.1) hu
  have hqp : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : (ℝ × ℝ) × M => Q p.1.2 p.2) (T ×ˢ univ) :=
    hQ.comp (((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn)
      (fun p hp => ⟨hJJ₀ hp.1.2.1, mem_univ _⟩)
  have hres := hd.sub (hlap.sub (hqp.mul hu))
  apply hres.congr
  intro p hp
  have hdiff : DifferentiableAt ℝ (fun q => U q p.2) p.1 :=
    (((hu.contMDiffAt ((hT.prod isOpen_univ).mem_nhds hp)).comp p.1
      (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt).differentiableAt (by simp)
  have hpair : HasDerivAt (fun t : ℝ => (p.1.1, t)) (0, 1) p.1.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have hdu : HasDerivAt (fun t => U (p.1.1, t) p.2)
      (fderiv ℝ (fun q => U q p.2) p.1 (0, 1)) p.1.2 :=
    HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)
      (l := fun q => U q p.2) (l' := fderiv ℝ (fun q => U q p.2) p.1)
      (f := fun t : ℝ => (p.1.1, t)) p.1.2 hdiff.hasFDerivAt hpair
  have hpde := d.hasDerivAt_operator_generator b g Q hJ N p.1.1 φ hφ hp.1.2.1 hp.1.2.2 p.2
  have he := hdu.unique hpde
  change normalResidualOperator g Q d.coefficients d.domain d.radius N p.1.1 p.1.2 φ p.2 =
    fderiv ℝ (fun q => U q p.2) p.1 (0, 1) -
      (laplacian (LeviCivita (g p.1.2)) (g p.1.2) (U p.1) p.2 - Q p.1.2 p.2 * U p.1 p.2)
  dsimp only [U] at he ⊢
  linarith

end HeatParametrix
