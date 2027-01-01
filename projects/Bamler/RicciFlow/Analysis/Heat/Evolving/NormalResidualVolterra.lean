/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalResidualResolvent
import RicciFlow.Analysis.Heat.Evolving.NormalResidualPotential

/-!
# The actual Volterra equation in the heat-potential interface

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

/-- The genuine original correction cancels the differential residual through
exactly the residual potential appearing in the classical Duhamel theorem. -/
theorem NormalParametrixAtlas.residualResolvent_volterra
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
    {s t : ℝ} (hs : s ∈ Icc a z) (ht : t ∈ Icc a z) (hst : s ≤ t) (y x : M) :
    normalResidualKernel g Q d.coefficients d.domain d.radius N (t, x) (s, y) +
      normalResidualResolvent q₀ g Q d.coefficients d.domain d.radius N a z (t, x) (s, y) +
      d.residualPotential b g Q N s t
        (fun r v => normalResidualResolvent q₀ g Q d.coefficients d.domain d.radius N a z
          (r, v) (s, y)) x = 0 := by
  let R := normalResidualKernel g Q d.coefficients d.domain d.radius N
  let F := normalResidualResolvent q₀ g Q d.coefficients d.domain d.radius N a z
  obtain ⟨hi, he⟩ := d.residualResolvent_identity b q₀ g hJ₀ hJ hg Q hQ hN hKJ hJJ₀
    (t, x) (s, y) ht hs
  have hv := integral_riemannianSpacetimeMeasure q₀ g hJ₀ hg (hKJ.trans hJJ₀)
    (fun r => R (t, x) r * F r (s, y)) hi
  let v : ℝ → ℝ := fun r => ∫ u, R (t, x) (r, u) * F (r, u) (s, y)
    ∂riemannianVolumeMeasure (I := I) (M := M) (g r)
  have hsupp : (∫ r in Icc a z, v r) = ∫ r in Icc s t, v r := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
      (Icc_subset_Icc hs.1 ht.2)
    intro r hr
    have hzero : ∀ u : M, R (t, x) (r, u) * F (r, u) (s, y) = 0 := by
      intro u
      by_cases hrs : r < s
      · rw [show F (r, u) (s, y) = 0 from
          normalResidualResolvent_causal q₀ g Q d.coefficients d.domain d.radius N a z
            (r, u) (s, y) hrs.le, mul_zero]
      · have htr : t < r := lt_of_not_ge (fun h => hr.2 ⟨le_of_not_gt hrs, h⟩)
        rw [show R (t, x) (r, u) = 0 from
          normalResidualKernel_causal g Q d.coefficients d.domain d.radius N
            (t, x) (r, u) htr.le, zero_mul]
    simp only [v, hzero, integral_zero]
  have hp : (∫ r in Icc s t, v r) =
      d.residualPotential b g Q N s t (fun r u => F (r, u) (s, y)) x := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hst]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne t] with r hrt hr
    rw [uIoc_of_le hst] at hr
    have hrt' : r < t := lt_of_le_of_ne hr.2 hrt
    change (∫ u, R (t, x) (r, u) * F (r, u) (s, y)
      ∂riemannianVolumeMeasure (I := I) (M := M) (g r)) = _
    simp only [R, normalResidualKernel, normalCausalResidual, ite_eq_left hrt']
    rfl
  have hint : (∫ r, R (t, x) r * F r (s, y) ∂riemannianSpacetimeMeasure q₀ g a z) =
      d.residualPotential b g Q N s t (fun r u => F (r, u) (s, y)) x :=
    hv.trans (hsupp.trans hp)
  change R (t, x) (s, y) + F (t, x) (s, y) + _ = 0 at he ⊢
  rw [← hint]
  exact he

end HeatParametrix
