/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelWeakLater
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelRegularity
import RicciFlow.Analysis.Parabolic.LocalPositivity.SmoothMetric

/-!
# Strict positivity of the original constructed kernel

The genuine later-volume diagonal limit rules out an identically zero kernel
column at a sufficiently early positive time. The finite-regularity strong
maximum principle then spreads positivity on the connected manifold through
the original terminal time.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open ChartedSpace MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
namespace RicciFlow.Analysis.Heat.Evolving
open HeatParametrix DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator RicciFlow.Analysis.Parabolic
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable [CompactSpace M]
variable [NeZero (Module.finrank ℝ E)] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every original classical core is strictly positive on its genuine
positive-gap domain on a connected manifold. The exact original local metric
hypothesis supplies the coefficient continuity used by the maximum principle. -/
theorem IsClassicalPotentialKernelCore.positive_innerProduct
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a z : ℝ} {K : KernelFunction M}
    (hK : IsClassicalPotentialKernelCore g Q a z K) (hg : MetricFamilyLocallySmoothOn g a z)
    (hQ : PotentialLocallySmoothOn (I := I) Q a z)
    (s t : ℝ) (has : a ≤ s) (hst : s < t) (htz : t ≤ z) (x y : M) : 0 < K x t y s := by
  have hsz : s < z := hst.trans_le htz
  let : NeBot (𝓝[Ioc s z] s) := left_nhdsWithin_Ioc_neBot hsz
  have hlim := hK.weakLater_innerProduct hg hQ (show s ∈ Ico a z from ⟨has, hsz⟩) y
    (fun _ => 1) continuous_const
  have hpos : ∀ᶠ r in 𝓝[Ioc s z] s, 0 < ∫ v, K v r y s ∂sliceVolume g r := by
    simpa only [mul_one] using hlim.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hrange : ∀ᶠ r in 𝓝[Ioc s z] s, r ∈ Ioc s z := self_mem_nhdsWithin
  obtain ⟨r, hr, hrpos, hrt⟩ :=
    (hrange.and (hpos.and
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hst)))).exists
  have hc : ∃ c : M, 0 < K c r y s := by
    by_contra hn
    push Not at hn
    have hz : (∫ v, K v r y s ∂sliceVolume g r) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards with v
      exact le_antisymm (hn v) (hK.nonnegative s r has hr.1 hr.2 v y)
    linarith
  obtain ⟨c, hc⟩ := hc
  let G : MetricConnectionFamily (I := I) (M := M) ℝ :=
    ⟨g, fun q => LeviCivita (g q), fun q => LeviCivita_isMetricCompatible (g q)⟩
  let u := fun q v => K v q y s
  have hsub : Icc r t ×ˢ (univ : Set M) ⊆ Icc a z ×ˢ univ :=
    Set.prod_mono (Icc_subset_Icc (has.trans hr.1.le) htz) Subset.rfl
  have hmetric := (show RicciFlow.Geometry.Metric.Family.LocallySmoothOn g (Icc a z) from hg)
    |>.contMDiffOn.mono hsub
  have hgradcont : ∀ ρ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ →
      ContinuousOn (fun p : ℝ × M => (G.metric p.1).inner p.2
        (gradientFun (G.metric p.1) ρ p.2) (gradientFun (G.metric p.1) ρ p.2))
        (Icc r t ×ˢ univ) := by
    intro ρ hρ
    have hfixed : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry (fun _ : ℝ => ρ)) (Icc r t ×ˢ univ) :=
      (hρ.comp contMDiff_snd).contMDiffOn
    exact (contMDiffOn_gradient_energy_of_joint_metric_within g hmetric hfixed).continuousOn
  have hheatcont : ∀ ρ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ →
      ContinuousOn (fun p : ℝ × M => heatOperatorWithDrift G p.1 (fun _ => 0) ρ p.2)
        (Icc r t ×ˢ univ) := by
    intro ρ hρ
    simp only [heatOperatorWithDrift_zero_drift, heatOperator_eq_laplacianAt]
    have hfixed : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry (fun _ : ℝ => ρ)) (Icc r t ×ˢ univ) :=
      (hρ.comp contMDiff_snd).contMDiffOn
    exact (contMDiffOn_laplacian_of_joint_metric_within g hmetric hfixed).continuousOn
  have hu : ContinuousOn (Function.uncurry u) (Icc r t ×ˢ univ) :=
    ((hK.kernelSmoothOn hg hQ).contMDiffOn_fixed_earlier_pole has y).continuousOn.mono
      (Set.prod_mono (fun q hq => ⟨hr.1.trans_le hq.1, hq.2.trans htz⟩) Subset.rfl)
  have hn : ∀ q ∈ Icc r t, ∀ v, 0 ≤ u q v :=
    fun q hq v => hK.nonnegative s q has (hr.1.trans_le hq.1) (hq.2.trans htz) v y
  have hd (q : ℝ) (hq : q ∈ Icc r t) (v : M) :
      HasDerivWithinAt (fun l => u l v) (laplacianSubPotential (g q) (Q q) (u q) v) (Icc r t) q :=
    (hK.forward s q has (hr.1.trans_le hq.1) (hq.2.trans htz) v y).mono
      (Icc_subset_Icc hr.1.le htz)
  have hsm (q : ℝ) (hq : q ∈ Icc r t) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u q) :=
    hK.spatialSmooth s q has (hr.1.trans_le hq.1) (hq.2.trans htz) y
  have hsuper : ∀ q ∈ Icc r t, r < q → ∀ v,
      -Q q v * u q v ≤ derivWithin (fun l => u l v) (Icc r t) q -
        heatOperatorWithDrift G q (fun _ => 0) (u q) v := by
    intro q hq _ v
    rw [(hd q hq v).derivWithin (uniqueDiffOn_Icc hrt q hq)]
    simp only [heatOperatorWithDrift_zero_drift, heatOperator_eq_laplacianAt,
      laplacianSubPotential]
    dsimp only [G, laplacianAt]
    ring_nf
    exact le_rfl
  obtain ⟨A, hA⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (PotentialLocallySmoothOn.continuousOn hQ)
  have hbound : ∀ q ∈ Icc r t, ∀ v, -A ≤ -Q q v := by
    intro q hq v
    have hh := hA (q, v) ⟨⟨has.trans (hr.1.le.trans hq.1), hq.2.trans htz⟩, mem_univ v⟩
    exact neg_le_neg ((le_abs_self (Q q v)).trans hh)
  exact positive_on_later_slices G (fun _ _ => 0) hgradcont hheatcont u hu hn
    (fun q hq _ v => (hd q hq v).differentiableWithinAt)
    (fun q hq _ => (hsm q hq).mdifferentiable (by simp))
    (fun q hq _ v => gradientFun_mdiffAt (g q) (hsm q hq) v)
    (fun q v => -Q q v) (-A) hbound hsuper le_rfl hrt le_rfl hc x

end RicciFlow.Analysis.Heat.Evolving
