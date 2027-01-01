/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalOperatorJetDerivative
import RicciFlow.Analysis.Integration.Measure.VolumeDensityFamily
import RicciFlow.Analysis.Manifold.ChartJetParameter

/-!
# Joint regularity of the actual parametrix action at positive gap

Both times and the output point vary. The earlier-time measure is rewritten
against one fixed Riemannian volume with its actual intrinsic density. The
sample input is only continuous and is not differentiated.
-/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold MeasureTheory Filter ChartedSpace
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

omit [I.Boundaryless] in
private theorem smooth_volume_density_fixed
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => riemannianVolumeDensity q (g p.1) p.2) (J ×ˢ univ) := by
  have hq : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, q.inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) :=
    q.contMDiff.comp contMDiff_snd
  intro p hp
  have hgp := hg.contMDiffAt ((hJ.prod isOpen_univ).mem_nhds hp)
  have hqp := hq.contMDiffAt (x := p)
  have hd := contMDiffAt_riemannianVolumeDensity_family
    (IP := 𝓘(ℝ, ℝ).prod I) (fun _ : ℝ × M => q) (fun p : ℝ × M => g p.1)
    (fun p : ℝ × M => p.2) p hqp hgp
  exact hd.contMDiffWithinAt

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
private theorem NormalParametrixAtlas.smooth_kernel_joint
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {J₀ J : Set ℝ} (d : NormalParametrixAtlas b g Q J₀ J) (N : ℕ) :
    ContMDiffOn ((𝓘(ℝ, ℝ × ℝ).prod I).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ((ℝ × ℝ) × M) × M => normalParametrix g d.coefficients
        d.domain d.radius N z.1.1.1 (z.1.1.2, z.2, z.1.2))
      (({p : ℝ × ℝ | p.1 ∈ J ∧ p.2 ∈ J ∧ p.1 < p.2} ×ˢ univ) ×ˢ univ) := by
  have h := contMDiffOn_normalParametrix g d.coefficients d.isOpen_domain d.base d.radius N
    d.smooth_phase (fun j _ => d.smooth_coefficients j) d.cutoff_zero
  have hs : ContMDiff ((𝓘(ℝ, ℝ × ℝ).prod I).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ((ℝ × ℝ) × M) × M => z.1.1.1) :=
    (contDiff_fst.contMDiff.comp contMDiff_fst).comp contMDiff_fst
  have ht : ContMDiff ((𝓘(ℝ, ℝ × ℝ).prod I).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ((ℝ × ℝ) × M) × M => z.1.1.2) :=
    (contDiff_snd.contMDiff.comp contMDiff_fst).comp contMDiff_fst
  exact h.comp (hs.prodMk (ht.prodMk
    (contMDiff_snd.prodMk contMDiff_fst.snd))).contMDiffOn
    (fun z hz => ⟨hz.1.1.2.2, d.full_base _ hz.1.1.2.1 _⟩)

/-- The actual parametrix integral is jointly smooth in both times and output
at positive gap. The earlier-time volume varies through its actual density. -/
theorem NormalParametrixAtlas.contMDiffOn_operator_joint
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ} (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ) {J : Set ℝ} (hJ : IsOpen J) (hJJ₀ : J ⊆ J₀)
    (d : NormalParametrixAtlas b g Q J₀ J) (N : ℕ) (φ : M → ℝ) (hφ : Continuous φ) :
    ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : (ℝ × ℝ) × M => normalParametrixOperator g d.coefficients
        d.domain d.radius N p.1.1 p.1.2 φ p.2)
      ({p : ℝ × ℝ | p.1 ∈ J ∧ p.2 ∈ J ∧ p.1 < p.2} ×ˢ univ) := by
  let : SecondCountableTopology M := by
    let := I.secondCountableTopology
    exact ChartedSpace.secondCountable_of_sigmaCompact H M
  let T := {p : ℝ × ℝ | p.1 ∈ J ∧ p.2 ∈ J ∧ p.1 < p.2}
  have hT : IsOpen T := (hJ.preimage continuous_fst).inter
    ((hJ.preimage continuous_snd).inter (isOpen_lt continuous_fst continuous_snd))
  let W := (T ×ˢ (univ : Set M)) ×ˢ (univ : Set M)
  have hρ := smooth_volume_density_fixed (g 0) g hJ₀ hg
  have hs : ContMDiff ((𝓘(ℝ, ℝ × ℝ).prod I).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ((ℝ × ℝ) × M) × M => z.1.1.1) :=
    (contDiff_fst.contMDiff.comp contMDiff_fst).comp contMDiff_fst
  have hρ' : ContMDiffOn ((𝓘(ℝ, ℝ × ℝ).prod I).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ((ℝ × ℝ) × M) × M => riemannianVolumeDensity (g 0) (g z.1.1.1) z.2) W :=
    hρ.comp (hs.prodMk contMDiff_snd).contMDiffOn
      (fun _ hz => ⟨hJJ₀ hz.1.1.1, mem_univ _⟩)
  have hk := hρ'.mul (d.smooth_kernel_joint b g Q N)
  have hi := hk.integral_smul_continuous (hT.prod isOpen_univ)
    (riemannianVolumeMeasure (I := I) (M := M) (g 0)) _ φ hφ
  apply hi.congr
  intro p _
  change (∫ y, normalParametrix g d.coefficients d.domain d.radius N
    p.1.1 (p.1.2, y, p.2) * φ y ∂riemannianVolumeMeasure (I := I) (M := M) (g p.1.1)) = _
  rw [integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul (g 0)]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by simp only [smul_eq_mul, Pi.mul_apply]; ring

/-- The actual retained chart action is jointly continuous in both times at
positive gap, for any continuous fixed input and every finite output order. -/
theorem NormalParametrixAtlas.continuousOn_operator_chartJet_joint
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ} (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ) {J : Set ℝ} (hJ : IsOpen J) (hJJ₀ : J ⊆ J₀)
    (d : NormalParametrixAtlas b g Q J₀ J) (N m : ℕ) (φ : M → ℝ) (hφ : Continuous φ) :
    ContinuousOn (fun p : ℝ × ℝ =>
      d.operatorChartJetCurve b g Q hJ N m p.1 φ hφ p.2)
      {p : ℝ × ℝ | p.1 ∈ J ∧ p.2 ∈ J ∧ p.1 < p.2} := by
  let T := {p : ℝ × ℝ | p.1 ∈ J ∧ p.2 ∈ J ∧ p.1 < p.2}
  let F (p : ℝ × ℝ) := normalParametrixOperator g d.coefficients d.domain d.radius N
    p.1 p.2 φ
  have hj : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) m
      (Function.uncurry F) (T ×ˢ univ) :=
    (d.contMDiffOn_operator_joint b g hJ₀ hg Q hJ hJJ₀ N φ hφ).of_le (by simp)
  have hf (p : ℝ × ℝ) (hp : p ∈ T) : ContMDiff I 𝓘(ℝ, ℝ) m (F p) :=
    contMDiff_parameter_slice hj hp
  apply (continuousOn_finiteChartJetFamily_of_contMDiff d.cores m T F hf hj).congr
  intro p hp
  rw [finiteChartJetFamily_eq d.cores m T F hf hp (hf p hp)]
  exact d.operatorChartJetCurve_eq b g Q hJ N m p.1 φ hφ hp.2.1 hp.2.2 (hf p hp)

end HeatParametrix
