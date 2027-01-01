/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalResidualKernel
import RicciFlow.Analysis.Integration.Measure.RiemannianSpacetimeIntegral
import RicciFlow.Analysis.Heat.Evolving.NormalResidualPotential

/-!
# Actual causal residual convolutions as time potentials

The genuine spacetime resolvent equation is expressed through the original
residual time potential. Causality restricts the original measure to the
ordered endpoint interval; only null endpoint values are changed.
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

omit [I.Boundaryless] in
/-- An integrable actual residual convolution of a causal forcing is exactly
its original changing-volume time potential. No differentiability or decay
hypothesis is added to the forcing. -/
theorem NormalParametrixAtlas.residualConvolution_eq_potential
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (d : NormalParametrixAtlas b g Q J₀ J) (N : ℕ)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    {s t : ℝ} (hs : s ∈ Icc a z) (ht : t ∈ Icc a z) (hst : s ≤ t)
    (f : ℝ → M → ℝ) (hf : ∀ r ≤ s, f r = 0) (x : M)
    (hi : Integrable (fun r => normalResidualKernel g Q d.coefficients d.domain d.radius N
      (t, x) r * f r.1 r.2) (riemannianSpacetimeMeasure q₀ g a z)) :
    (∫ r, normalResidualKernel g Q d.coefficients d.domain d.radius N (t, x) r * f r.1 r.2
      ∂riemannianSpacetimeMeasure q₀ g a z) = d.residualPotential b g Q N s t f x := by
  let R := normalResidualKernel g Q d.coefficients d.domain d.radius N
  have hv := integral_riemannianSpacetimeMeasure q₀ g hJ₀ hg (hKJ.trans hJJ₀)
    (fun r => R (t, x) r * f r.1 r.2) hi
  let v : ℝ → ℝ := fun r => ∫ u, R (t, x) (r, u) * f r u
    ∂riemannianVolumeMeasure (I := I) (M := M) (g r)
  have hsupp : (∫ r in Icc a z, v r) = ∫ r in Icc s t, v r := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
      (Icc_subset_Icc hs.1 ht.2)
    intro r hr
    have hzero : ∀ u : M, R (t, x) (r, u) * f r u = 0 := by
      intro u
      by_cases hrs : r < s
      · simp only [hf r hrs.le, Pi.zero_apply, mul_zero]
      · have htr : t < r := lt_of_not_ge (fun h => hr.2 ⟨le_of_not_gt hrs, h⟩)
        rw [show R (t, x) (r, u) = 0 from
          normalResidualKernel_causal g Q d.coefficients d.domain d.radius N
            (t, x) (r, u) htr.le, zero_mul]
    simp only [v, hzero, integral_zero]
  have hp : (∫ r in Icc s t, v r) =
      d.residualPotential b g Q N s t f x := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hst]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne t] with r hrt hr
    rw [uIoc_of_le hst] at hr
    have hrt' : r < t := lt_of_le_of_ne hr.2 hrt
    change (∫ u, R (t, x) (r, u) * f r u
      ∂riemannianVolumeMeasure (I := I) (M := M) (g r)) = _
    simp only [R, normalResidualKernel, normalCausalResidual, ite_eq_left hrt']
    rfl
  exact hv.trans (hsupp.trans hp)

end HeatParametrix
