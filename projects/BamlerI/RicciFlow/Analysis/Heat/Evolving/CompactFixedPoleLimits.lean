/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelSmoothConsumer
import RicciFlow.Analysis.Heat.Evolving.PseudolocalityContracts
import RicciFlow.Analysis.Integration.Measure.SignedCompactMovingTest
import DifferentialGeometry.Analysis.Calculus.Cutoff.Compact

/-!
# Both endpoint limits for one fixed signed pole

The earlier endpoint uses the signed approximate identity and its absolute
mass bound. The later endpoint uses the original heat kernel's mass and weak
earlier law. Joint continuity of the moving tests is derived from the exact
original kernel smoothness contract in the general normed model.
The candidate is only a later time/space function; no other poles are inputs.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Integration.Measure
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
/-- The moving compact smooth candidate pairs with the same original complete
kernel up to its terminal time, using only the actual compact-test weak pole law
and mass at most one. No finite ambient volume or compact manifold is required. -/
theorem compact_fixedPole_pairing_tendsto_terminal
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {u : ℝ → M → ℝ} {a b s t : ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ioc s b ×ˢ univ))
    {Q : Set M} (hQ : IsCompact Q) (hzero : ∀ q ∈ Ioc s b, ∀ z ∉ Q, u q z = 0)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x : M)
    (hmass : ∀ r ∈ Ioo s t, Integrable (fun z => K x t z r)
      (riemannianVolumeMeasure I M (g r)) ∧
      (∫ z, |K x t z r| ∂riemannianVolumeMeasure I M (g r)) ≤ 1)
    (hweak : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      Tendsto (fun r => ∫ z, K x t z r * f z ∂riemannianVolumeMeasure I M (g r))
        (𝓝[Ico a t] t) (𝓝 (f x))) :
    Tendsto (fun r => ∫ z, K x t z r * u r z ∂riemannianVolumeMeasure I M (g r))
      (𝓝[Ioo s t] t) (𝓝 (u t x)) := by
  have hsmooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) := by
    rw [← contMDiffOn_univ]
    exact hu.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun z _ => ⟨⟨hst, htb⟩, mem_univ z⟩)
  have hsupport : HasCompactSupport (u t) :=
    HasCompactSupport.intro hQ (fun z hz => hzero t ⟨hst, htb⟩ z hz)
  apply tendsto_integral_signed_density_mul_of_common_compact_test
    (show t ∈ Ioc s b from ⟨hst, htb⟩)
    (nhdsWithin_mono t (show Ioo s t ⊆ Ioc s b from fun r hr => ⟨hr.1, hr.2.le.trans htb⟩))
    hQ (fun r => riemannianVolumeMeasure I M (g r))
    (fun r z => K x t z r) u hu.continuousOn hzero (by norm_num : (0 : ℝ) ≤ 1)
  · exact Filter.Eventually.mono self_mem_nhdsWithin (fun r hr => hmass r hr)
  · exact (hweak (u t) hsmooth hsupport).mono_left
      (nhdsWithin_mono t (fun r hr => ⟨has.trans hr.1.le, hr.2⟩))


omit [I.Boundaryless] in
/-- A compactly supported signed approximate identity at one earlier pole
pairs with the actual complete kernel to its value at that pole. Only smooth
compact weak tests are needed; the kernel need not be globally bounded. -/
theorem compact_fixedPole_pairing_tendsto_initial
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {u : ℝ → M → ℝ} {y : M} {a b s t B : ℝ}
    (hK : KernelSmoothOn (I := I) K a b)
    {Q : Set M} (hQ : IsCompact Q) (hzero : ∀ r ∈ Ioc s b, ∀ z ∉ Q, u r z = 0)
    (hB : 0 ≤ B)
    (hmass : ∀ᶠ r in 𝓝[Ioc s b] s, Integrable (u r) (riemannianVolumeMeasure I M (g r)) ∧
      (∫ z, |u r z| ∂riemannianVolumeMeasure I M (g r)) ≤ B)
    (hweak : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      Tendsto (fun r => ∫ z, u r z * f z ∂riemannianVolumeMeasure I M (g r))
        (𝓝[Ioc s b] s) (𝓝 (f y)))
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x : M) :
    Tendsto (fun r => ∫ z, K x t z r * u r z ∂riemannianVolumeMeasure I M (g r))
      (𝓝[Ioo s t] s) (𝓝 (K x t y s)) := by
  obtain ⟨χ, hχ, hcχ, hone, _, _⟩ := DifferentialGeometry.Analysis.exists_mfd_bump
    (I := I) (hQ.union (isCompact_singleton (x := y))) isOpen_univ (subset_univ _)
  have hχeq (z : M) (hz : z ∈ Q ∪ {y}) : χ z = 1 :=
    (hone.filter_mono (nhds_le_nhdsSet hz)).eq_of_nhds
  let h : ℝ → M → ℝ := fun r z => χ z * K x t z r
  have htest : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry h) (Ico a t ×ˢ univ) :=
    (hχ.comp contMDiff_snd).contMDiffOn.mul
      (hK.contMDiffOn_fixed_pole htb x)
  have hfixed : ContMDiff I 𝓘(ℝ, ℝ) ∞ (h s) := by
    rw [← contMDiffOn_univ]
    exact htest.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun z _ => ⟨⟨has, hst⟩, mem_univ z⟩)
  have hfixedsupport : HasCompactSupport (h s) := hcχ.mul_right
  have hsmall : 𝓝[Ioo s t] s ≤ 𝓝[Ioc s b] s :=
    nhdsWithin_mono _ (fun r hr => ⟨hr.1, hr.2.le.trans htb⟩)
  have hl := tendsto_integral_signed_density_mul_of_common_compact_test
    (show s ∈ Ico a t from ⟨has, hst⟩)
    (nhdsWithin_mono s (show Ioo s t ⊆ Ico a t from fun r hr => ⟨has.trans hr.1.le, hr.2⟩))
    hcχ (fun r => riemannianVolumeMeasure I M (g r)) u h htest.continuousOn
    (fun r _ z hz => by dsimp only [h]; rw [image_eq_zero_of_notMem_tsupport hz, zero_mul])
    hB (hmass.filter_mono hsmall)
    ((hweak (h s) hfixed hfixedsupport).mono_left hsmall)
  have hvalue : h s y = K x t y s := by
    dsimp only [h]
    rw [hχeq y (Or.inr (mem_singleton y)), one_mul]
  rw [hvalue] at hl
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  apply integral_congr_ae
  filter_upwards with z
  dsimp only [h]
  by_cases hz : z ∈ Q
  · rw [hχeq z (Or.inl hz), one_mul, mul_comm]
  · rw [hzero r ⟨hr.1, hr.2.le.trans htb⟩ z hz, zero_mul, mul_zero]

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
