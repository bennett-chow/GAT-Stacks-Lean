/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalResidualKernel
import RicciFlow.Analysis.IntegralKernel.ContinuousIterates

/-!
# The convergent actual geometric residual correction

The canonical alternating series uses the original causal differential residual
and the actual changing-volume spacetime measure. A bounded measurable truncation
is used only in the estimates; localization identifies every original iterate
and the original scalar sum on the full closed endpoint slab.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

/-- The actual Volterra correction, defined from the original geometric residual. -/
def normalResidualResolvent
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (Q : ℝ → M → ℝ) (ψ : ℕ → ℝ × (M × M) → ℝ)
    (D : Set (ℝ × (M × M))) (ρ : ℝ) (N : ℕ) (a z : ℝ) (p q : ℝ × M) : ℝ :=
  leftKernelResolvent (riemannianSpacetimeMeasure q₀ g a z)
    (normalResidualKernel g Q ψ D ρ N) p q

omit [I.Boundaryless] in
/-- The original scalar correction is causal, including its zero diagonal value. -/
theorem normalResidualResolvent_causal
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (Q : ℝ → M → ℝ) (ψ : ℕ → ℝ × (M × M) → ℝ)
    (D : Set (ℝ × (M × M))) (ρ : ℝ) (N : ℕ) (a z : ℝ) (p q : ℝ × M) (hpq : p.1 ≤ q.1) :
    normalResidualResolvent q₀ g Q ψ D ρ N a z p q = 0 :=
  leftKernelResolvent_causal _ Prod.fst _
    (normalResidualKernel_causal g Q ψ D ρ N) p q hpq

omit [I.Boundaryless] in
/-- Every original iterate agrees with its measurable truncation on the original slab. -/
theorem normalResidualIterate_eq_truncated
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (Q : ℝ → M → ℝ) (ψ : ℕ → ℝ × (M × M) → ℝ)
    (D : Set (ℝ × (M × M))) (ρ : ℝ) (N : ℕ) (a z : ℝ) (n : ℕ) (p q : ℝ × M)
    (hp : p.1 ∈ Icc a z) (hq : q.1 ∈ Icc a z) :
    leftKernelIterate (riemannianSpacetimeMeasure q₀ g a z)
        (normalResidualKernel g Q ψ D ρ N) n p q =
      leftKernelIterate (riemannianSpacetimeMeasure q₀ g a z)
        (normalResidualKernelOnSlab g Q ψ D ρ N a z) n p q := by
  apply leftKernelIterate_congr_on _ (Icc a z ×ˢ univ) _ _ _ _ n p q
    ⟨hp, mem_univ _⟩ ⟨hq, mem_univ _⟩
  · filter_upwards [spacetimeMeasure_ae_time_mem
      (riemannianVolumeMeasure (I := I) (M := M) q₀) a z
      (riemannianSpacetimeDensity q₀ g a z)] with r hr
    exact ⟨hr, mem_univ _⟩
  · intro w hw
    exact (normalResidualKernelOnSlab_eq g Q ψ D ρ N w.1 w.2 hw.1.1 hw.2.1).symm

omit [I.Boundaryless] in
/-- The original scalar sum agrees with the bounded measurable truncation on the slab. -/
theorem normalResidualResolvent_eq_truncated
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (Q : ℝ → M → ℝ) (ψ : ℕ → ℝ × (M × M) → ℝ)
    (D : Set (ℝ × (M × M))) (ρ : ℝ) (N : ℕ) (a z : ℝ) (p q : ℝ × M)
    (hp : p.1 ∈ Icc a z) (hq : q.1 ∈ Icc a z) :
    normalResidualResolvent q₀ g Q ψ D ρ N a z p q =
      leftKernelResolvent (riemannianSpacetimeMeasure q₀ g a z)
        (normalResidualKernelOnSlab g Q ψ D ρ N a z) p q := by
  apply tsum_congr
  intro n
  rw [normalResidualIterate_eq_truncated q₀ g Q ψ D ρ N a z n p q hp hq]

/-- The actual geometric iterates are absolutely summable at every pair of
endpoints in the original closed slab. -/
theorem NormalParametrixAtlas.residualIterate_summable_norm
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) {N : ℕ}
    (hN : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    (p q : ℝ × M) (hp : p.1 ∈ Icc a z) (hq : q.1 ∈ Icc a z) :
    Summable (fun n : ℕ => ‖leftKernelIterate (riemannianSpacetimeMeasure q₀ g a z)
      (normalResidualKernel g Q d.coefficients d.domain d.radius N) n p q‖) := by
  obtain ⟨V, hV, hmass⟩ := exists_riemannianSpacetimeDensity_mass_bound q₀ g hJ₀ hg
    (hKJ.trans hJJ₀)
  obtain ⟨hm, C, hC, hb⟩ := d.residualKernelOnSlab_measurable_bound
    b g hJ₀ hJ hg Q hQ hN hKJ
  have hs := leftKernelIterate_summable_norm
    (riemannianVolumeMeasure (I := I) (M := M) q₀) a z V hV
    (riemannianSpacetimeDensity q₀ g a z)
    (measurable_riemannianSpacetimeDensity q₀ g hJ₀ hg (hKJ.trans hJJ₀)) hmass
    (normalResidualKernelOnSlab g Q d.coefficients d.domain d.radius N a z) hm C hC hb
    (normalResidualKernelOnSlab_causal g Q d.coefficients d.domain d.radius N a z) p q
  change Summable (fun n : ℕ => ‖leftKernelIterate (riemannianSpacetimeMeasure q₀ g a z)
    (normalResidualKernelOnSlab g Q d.coefficients d.domain d.radius N a z) n p q‖) at hs
  exact hs.congr (fun n => congrArg norm
    (normalResidualIterate_eq_truncated q₀ g Q d.coefficients d.domain d.radius
      N a z n p q hp hq).symm)

/-- The actual alternating residual iterates converge uniformly on the whole
original closed endpoint slab, including the causal diagonal. -/
theorem NormalParametrixAtlas.residualResolvent_tendstoUniformlyOn
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) {N : ℕ}
    (hN : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀) :
    TendstoUniformlyOn (fun k => fun w : (ℝ × M) × (ℝ × M) =>
      ∑ n ∈ Finset.range k, (-1 : ℝ) ^ (n + 1) *
        leftKernelIterate (riemannianSpacetimeMeasure q₀ g a z)
          (normalResidualKernel g Q d.coefficients d.domain d.radius N) n w.1 w.2)
      (Function.uncurry (normalResidualResolvent q₀ g Q d.coefficients d.domain d.radius N a z))
      atTop ((Icc a z ×ˢ univ) ×ˢ (Icc a z ×ˢ univ)) := by
  obtain ⟨V, hV, hmass⟩ := exists_riemannianSpacetimeDensity_mass_bound q₀ g hJ₀ hg
    (hKJ.trans hJJ₀)
  obtain ⟨hm, C, hC, hb⟩ := d.residualKernelOnSlab_measurable_bound
    b g hJ₀ hJ hg Q hQ hN hKJ
  have hu := leftKernelResolvent_tendstoUniformlyOn
    (riemannianVolumeMeasure (I := I) (M := M) q₀) a z V hV
    (riemannianSpacetimeDensity q₀ g a z)
    (measurable_riemannianSpacetimeDensity q₀ g hJ₀ hg (hKJ.trans hJJ₀)) hmass
    (normalResidualKernelOnSlab g Q d.coefficients d.domain d.radius N a z) hm C hC hb
    (normalResidualKernelOnSlab_causal g Q d.coefficients d.domain d.radius N a z)
    (max 0 (z - a)) (le_max_left _ _)
  have hu' := hu.mono (show (Icc a z ×ˢ (univ : Set M)) ×ˢ (Icc a z ×ˢ univ) ⊆
      {w : (ℝ × M) × (ℝ × M) | w.1.1 - w.2.1 ≤ max 0 (z - a)} from by
    intro w hw
    exact (sub_le_sub hw.1.1.2 hw.2.1.1).trans (le_max_right _ _))
  apply (hu'.congr ?_).congr_right
  · intro w hw
    exact (normalResidualResolvent_eq_truncated q₀ g Q d.coefficients d.domain d.radius
      N a z w.1 w.2 hw.1.1 hw.2.1).symm
  · filter_upwards [] with k w hw
    apply Finset.sum_congr rfl
    intro n _
    rw [normalResidualIterate_eq_truncated q₀ g Q d.coefficients d.domain d.radius
      N a z n w.1 w.2 hw.1.1 hw.2.1]
    rfl

/-- The original correction satisfies the genuine left resolvent equation;
its convolution is proved integrable against the actual changing-volume measure. -/
theorem NormalParametrixAtlas.residualResolvent_identity
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) {N : ℕ}
    (hN : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    (p q : ℝ × M) (hp : p.1 ∈ Icc a z) (hq : q.1 ∈ Icc a z) :
    Integrable (fun r => normalResidualKernel g Q d.coefficients d.domain d.radius N p r *
      normalResidualResolvent q₀ g Q d.coefficients d.domain d.radius N a z r q)
      (riemannianSpacetimeMeasure q₀ g a z) ∧
    normalResidualKernel g Q d.coefficients d.domain d.radius N p q +
      normalResidualResolvent q₀ g Q d.coefficients d.domain d.radius N a z p q +
      (∫ r, normalResidualKernel g Q d.coefficients d.domain d.radius N p r *
        normalResidualResolvent q₀ g Q d.coefficients d.domain d.radius N a z r q
        ∂riemannianSpacetimeMeasure q₀ g a z) = 0 := by
  obtain ⟨V, hV, hmass⟩ := exists_riemannianSpacetimeDensity_mass_bound q₀ g hJ₀ hg
    (hKJ.trans hJJ₀)
  obtain ⟨hm, C, hC, hb⟩ := d.residualKernelOnSlab_measurable_bound
    b g hJ₀ hJ hg Q hQ hN hKJ
  let μ := riemannianVolumeMeasure (I := I) (M := M) q₀
  let ρ := riemannianSpacetimeDensity q₀ g a z
  let R := normalResidualKernelOnSlab g Q d.coefficients d.domain d.radius N a z
  have hρ := measurable_riemannianSpacetimeDensity q₀ g hJ₀ hg (hKJ.trans hJJ₀)
  have hRc := normalResidualKernelOnSlab_causal g Q d.coefficients d.domain d.radius N a z
  have hi := integrable_mul_leftKernelResolvent μ a z V hV ρ hρ hmass R hm C hC hb hRc p q
  have he := leftKernelResolvent_identity μ a z V hV ρ hρ hmass R hm C hC hb hRc p q
  have hae : (fun r => R p r * leftKernelResolvent (spacetimeMeasure μ a z ρ) R r q) =ᵐ[
      riemannianSpacetimeMeasure q₀ g a z]
      (fun r => normalResidualKernel g Q d.coefficients d.domain d.radius N p r *
        normalResidualResolvent q₀ g Q d.coefficients d.domain d.radius N a z r q) := by
    filter_upwards [spacetimeMeasure_ae_time_mem μ a z ρ] with r hr
    rw [normalResidualResolvent_eq_truncated q₀ g Q d.coefficients d.domain d.radius
      N a z r q hr hq]
    rw [show R p r = normalResidualKernel g Q d.coefficients d.domain d.radius N p r from
      normalResidualKernelOnSlab_eq g Q d.coefficients d.domain d.radius N p r hp hr]
    rfl
  refine ⟨hi.congr hae, ?_⟩
  rw [normalResidualResolvent_eq_truncated q₀ g Q d.coefficients d.domain d.radius
    N a z p q hp hq, ← integral_congr_ae hae]
  rw [show normalResidualKernel g Q d.coefficients d.domain d.radius N p q = R p q from
    (normalResidualKernelOnSlab_eq g Q d.coefficients d.domain d.radius N p q hp hq).symm]
  exact he

end HeatParametrix
