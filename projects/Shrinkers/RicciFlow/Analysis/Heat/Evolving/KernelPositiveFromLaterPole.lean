/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelContract
import RicciFlow.Geometry.Metric.Family.EndpointRegularity
import RicciFlow.Analysis.Parabolic.LocalPositivity.SmoothMetric
import DifferentialGeometry.Analysis.Calculus.Cutoff.Compact
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-! # Strict positivity from the actual later-volume pole law -/
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open RicciFlow.Geometry.Metric.Family RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual later-volume compact-test pole law supplies a positive seed for
the forward strong maximum principle. Positivity propagates through the original
final time on a connected manifold; no total-volume normalization, reversed-time
potential, completeness or global solution bound is used in this argument. -/
theorem kernel_positive_of_forward_and_later_pole
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} (hg : LocallySmoothOn g (Icc a b))
    (K : KernelFunction M)
    (hK : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) ∞
      (kernelUncurry K) (kernelDomain M a b))
    (hnonneg : ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x y, 0 ≤ K x t y s)
    (hforward : ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x y,
      HasDerivWithinAt (fun r => K x r y s)
        (laplacian (LeviCivita (g t)) (g t) (fun z => K z t y s) x) (Icc s b) t)
    (hpole : ∀ s ∈ Ico a b, ∀ y, ∀ f : M → ℝ,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      Tendsto (fun t => ∫ x, K x t y s * f x ∂riemannianVolumeMeasure I M (g t))
        (𝓝[Ioc s b] s) (𝓝 (f y))) :
    ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x y, 0 < K x t y s := by
  intro s t has hst htb x y
  have hsb : s < b := hst.trans_le htb
  let : NeBot (𝓝[Ioc s b] s) := left_nhdsWithin_Ioc_neBot hsb
  obtain ⟨f, hf, hc, hone, _, _⟩ := DifferentialGeometry.Analysis.exists_mfd_bump
    (I := I) (isCompact_singleton (x := y)) isOpen_univ (subset_univ {y})
  have hfy : f y = 1 := by
    rw [nhdsSet_singleton] at hone
    exact hone.eq_of_nhds
  have hlim := hpole s ⟨has, hsb⟩ y f hf hc
  rw [hfy] at hlim
  have hpositive : ∀ᶠ r in 𝓝[Ioc s b] s,
      0 < ∫ z, K z r y s * f z ∂riemannianVolumeMeasure I M (g r) :=
    hlim.eventually (lt_mem_nhds zero_lt_one)
  have hrange : ∀ᶠ r in 𝓝[Ioc s b] s, r ∈ Ioc s b := self_mem_nhdsWithin
  obtain ⟨r, hr, hrpos, hrt⟩ := (hrange.and (hpositive.and
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hst)))).exists
  have hseed : ∃ c, 0 < K c r y s := by
    by_contra hn
    push Not at hn
    have hz : (∫ z, K z r y s * f z ∂riemannianVolumeMeasure I M (g r)) = 0 := by
      apply integral_eq_zero_of_ae
      exact Eventually.of_forall fun z => by
        change K z r y s * f z = 0
        rw [le_antisymm (hn z) (hnonneg s r has hr.1 hr.2 z y), zero_mul]
    linarith
  obtain ⟨c, hcpos⟩ := hseed
  let u : ℝ → M → ℝ := fun q z => K z q y s
  have hmetric := hg.contMDiffOn.mono
    (Set.prod_mono (Icc_subset_Icc (has.trans hr.1.le) htb) (Subset.refl (univ : Set M)))
  have hsm : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Icc r t ×ˢ univ) := by
    have hmap : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
        ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) ∞
        (fun p : ℝ × M => (p, (s, y))) (Icc r t ×ˢ univ) :=
      contMDiffOn_id.prodMk contMDiffOn_const
    exact hK.comp hmap (fun p hp => ⟨has, hr.1.trans_le hp.1.1, hp.1.2.trans htb⟩)
  have hX : ContinuousOn (fun p : ℝ × M =>
      (⟨p.2, (0 : TangentSpace I p.2)⟩ : TangentBundle I M)) (Icc r t ×ˢ univ) :=
    ((continuous_zeroSection ℝ (F := E) (E := TangentSpace I)).comp continuous_snd).continuousOn
  have hsuper : ∀ q ∈ Ioc r t, ∀ z,
      (0 : ℝ) * u q z ≤ derivWithin (fun l => u l z) (Icc r t) q -
        (laplacian (LeviCivita (g q)) (g q) (u q) z +
          (g q).inner z (0 : TangentSpace I z) (gradientFun (g q) (u q) z)) := by
    intro q hq z
    have hd := (hforward s q has (hr.1.trans hq.1) (hq.2.trans htb) z y).mono
      (Icc_subset_Icc hr.1.le htb)
    rw [hd.derivWithin (uniqueDiffOn_Icc hrt q ⟨hq.1.le, hq.2⟩)]
    simp only [u, map_zero, zero_apply, add_zero, sub_self, zero_mul, le_refl]
  have hsmp := strong_maximum_principle_of_smooth_metric g hrt hmetric
    (fun _ _ => 0) hX u hsm.continuousOn
    (hsm.mono (Set.prod_mono Ioc_subset_Icc_self Subset.rfl))
    (fun q hq z => hnonneg s q has (hr.1.trans_le hq.1) (hq.2.trans htb) z y)
    (fun _ _ => 0) 0 (fun _ _ _ => le_rfl) hsuper
  exact hsmp.2.1 r t le_rfl hrt le_rfl c hcpos x

end RicciFlow.Analysis.Heat.Evolving
