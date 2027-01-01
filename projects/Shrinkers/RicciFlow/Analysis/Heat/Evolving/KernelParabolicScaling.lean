/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelScalingVolumeRate
import RicciFlow.Analysis.Heat.Evolving.KernelScalingRegularity
import RicciFlow.Analysis.Heat.Evolving.KernelSmoothConsumer
import RicciFlow.Analysis.Heat.Evolving.HeatSolutionUnscaling

/-!
# The same full heat kernel under physical parabolic scaling

All fifteen fields are proved for the explicit inverse-volume multiple of the
supplied density. This includes the finite-C2 uniqueness class, both weak pole
laws and the exact closed-face forward and adjoint equations.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory DifferentialGeometry
open RicciFlow.Analysis.Calculus
open scoped ContDiff Topology Manifold ENNReal
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The exact explicit rescaled density satisfies every original full-kernel
field on the exact rescaled slab. No connectedness assumption is added. -/
theorem isEvolvingHeatKernel_parabolic_rescale
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hab : a < b)
    (hg : MetricFamilyLocallySmoothOn g a b) (c : ℝ) (hc : 0 < c) (t₀ : ℝ) :
    IsEvolvingHeatKernel (rescaledMetricFamily g c hc t₀)
      (c * (a - t₀)) (c * (b - t₀))
      (rescaledKernel (Module.finrank ℝ E) K c t₀) := by
  let e := parabolicTime c hc t₀
  let q := c ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hslt (s t : ℝ) (has : e a ≤ s) (hst : s < t) (htb : t ≤ e b) :
      a ≤ e.symm s ∧ e.symm s < e.symm t ∧ e.symm t ≤ b :=
    ⟨e.le_symm_apply.mpr has, e.symm.strictMono hst, e.symm_apply_le.mpr htb⟩
  have hico {s : ℝ} (hs : s ∈ Ico (e a) (e b)) : e.symm s ∈ Ico a b :=
    ⟨e.le_symm_apply.mpr hs.1, e.symm_apply_lt.mpr hs.2⟩
  have hioc {t : ℝ} (ht : t ∈ Ioc (e a) (e b)) : e.symm t ∈ Ioc a b :=
    ⟨e.lt_symm_apply.mpr ht.1, e.symm_apply_le.mpr ht.2⟩
  have hsp (s t : ℝ) (h : a ≤ s ∧ s < t ∧ t ≤ b) (y : M) :
      ContMDiff I 𝓘(ℝ, ℝ) 2 (fun x => K x t y s) := by
    have hh := (hK.smooth.contMDiffOn_fixed_earlier_pole h.1 y).comp (s := univ)
      (contMDiffOn_const.prodMk contMDiffOn_id) (fun x _ => ⟨⟨h.2.1, h.2.2⟩, mem_univ x⟩)
    exact (contMDiffOn_univ.mp hh).of_le (by simp)
  have hear (s t : ℝ) (h : a ≤ s ∧ s < t ∧ t ≤ b) (x : M) :
      ContMDiff I 𝓘(ℝ, ℝ) 2 (fun y => K x t y s) := by
    have hh := (hK.smooth.contMDiffOn_fixed_pole h.2.2 x).comp (s := univ)
      (contMDiffOn_const.prodMk contMDiffOn_id) (fun y _ => ⟨⟨h.1, h.2.1⟩, mem_univ y⟩)
    exact (contMDiffOn_univ.mp hh).of_le (by simp)
  have hev (s t : ℝ) (φ : M → ℝ) (x : M) :
      kernelEvolution (rescaledMetricFamily g c hc t₀)
        (rescaledKernel (Module.finrank ℝ E) K c t₀) s φ t x =
          kernelEvolution g K (e.symm s) φ (e.symm t) x :=
    kernelEvolution_rescaled g K c hc t₀ s t φ x
  have hevfun (s : ℝ) (φ : M → ℝ) :
      kernelEvolution (rescaledMetricFamily g c hc t₀)
        (rescaledKernel (Module.finrank ℝ E) K c t₀) s φ =
          (fun t x => kernelEvolution g K (e.symm s) φ (e.symm t) x) := by
    funext t x
    exact hev s t φ x
  refine ⟨hK.smooth.rescaled hc _ t₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t has hst htb x y
    have h := hslt s t has hst htb
    exact mul_pos (Real.rpow_pos_of_pos hc _) (hK.positive _ _ h.1 h.2.1 h.2.2 x y)
  · intro s t has hst htb x y
    have h := hslt s t has hst htb
    have hm : MapsTo e.symm (Icc s (e b)) (Icc (e.symm s) b) :=
      fun r hr => ⟨e.symm.monotone hr.1, e.symm_apply_le.mpr hr.2⟩
    have hd := HasDerivWithinAt.const_mul q ((hK.forward _ _ h.1 h.2.1 h.2.2 x y).comp t
      (parabolicTime_symm_hasDerivAt c hc t₀ t).hasDerivWithinAt hm)
    change HasDerivWithinAt (fun r => q * K x (e.symm r) y (e.symm s))
      (sliceLaplacian (rescaledMetricFamily g c hc t₀) t
        (fun z => q * K z (e.symm t) y (e.symm s)) x) (Icc s (e b)) t
    erw [sliceLaplacian_rescaledMetricFamily g c hc t₀ t
      (contMDiffAt_const.mul (hsp _ _ h y).contMDiffAt),
      sliceLaplacian_const_mul g (e.symm t) q (hsp _ _ h y).contMDiffAt]
    dsimp only [e, parabolicTime_symm_apply] at hd ⊢
    convert! hd using 1
    ring
  · intro s t has hst htb x y
    have h := hslt s t has hst htb
    have hm : MapsTo e.symm (Icc (e a) t) (Icc a (e.symm t)) :=
      fun r hr => ⟨e.le_symm_apply.mpr hr.1, e.symm.monotone hr.2⟩
    have hd := HasDerivWithinAt.const_mul q ((hK.adjoint _ _ h.1 h.2.1 h.2.2 x y).comp s
      (parabolicTime_symm_hasDerivAt c hc t₀ s).hasDerivWithinAt hm)
    change HasDerivWithinAt (fun r => q * K x (e.symm t) y (e.symm r))
      (-sliceLaplacian (rescaledMetricFamily g c hc t₀) s
        (fun z => q * K x (e.symm t) z (e.symm s)) y -
        volumeRateWithin (rescaledMetricFamily g c hc t₀) (e a) (e b) s y *
          (q * K x (e.symm t) y (e.symm s))) (Icc (e a) t) s
    erw [sliceLaplacian_rescaledMetricFamily g c hc t₀ s
      (contMDiffAt_const.mul (hear _ _ h x).contMDiffAt),
      sliceLaplacian_const_mul g (e.symm s) q (hear _ _ h x).contMDiffAt,
      volumeRateWithin_rescaledMetricFamily hab hg c hc t₀ s ⟨has, hst.le.trans htb⟩ y]
    dsimp only [e, parabolicTime_symm_apply] at hd ⊢
    convert! hd using 1
    ring
  · intro s t has hst htb x φ hφ
    have h := hslt s t has hst htb
    simpa only [rescaledKernel, mul_assoc, e, parabolicTime_symm_apply] using!
      integrable_inverseVolume_rescaled g c hc t₀ s
        (hK.integrableEarlier _ _ h.1 h.2.1 h.2.2 x φ hφ)
  · intro s t has hst htb y φ hφ
    have h := hslt s t has hst htb
    simpa only [rescaledKernel, mul_assoc, e, parabolicTime_symm_apply] using!
      integrable_inverseVolume_rescaled g c hc t₀ t
        (hK.integrableLater _ _ h.1 h.2.1 h.2.2 y φ hφ)
  · intro s t has hst htb x
    have h := hslt s t has hst htb
    rw [show (∫ y, rescaledKernel (Module.finrank ℝ E) K c t₀ x t y s
      ∂sliceVolume (rescaledMetricFamily g c hc t₀) s) =
        ∫ y, K x (e.symm t) y (e.symm s) ∂sliceVolume g (e.symm s) from
          integral_inverseVolume_rescaled g c hc t₀ s _]
    exact hK.mass _ _ h.1 h.2.1 h.2.2 x
  · intro s r t has hsr hrt htb x y
    have h := hslt s t has (hsr.trans hrt) htb
    have heq (z : M) : rescaledKernel (Module.finrank ℝ E) K c t₀ x t z r *
        rescaledKernel (Module.finrank ℝ E) K c t₀ z r y s =
      q * (q * (K x (e.symm t) z (e.symm r) * K z (e.symm r) y (e.symm s))) := by
      dsimp only [rescaledKernel, q, e, parabolicTime_symm_apply]
      ring
    simp_rw [heq]
    erw [integral_inverseVolume_rescaled g c hc t₀ r]
    rw [integral_const_mul]
    exact congrArg (fun v : ℝ => q * v)
      (hK.composition _ _ _ h.1 (e.symm.strictMono hsr) (e.symm.strictMono hrt) h.2.2 x y)
  · intro s hs φ hφ
    have hh := (hK.solvesContinuousData _ (hico hs) φ hφ).rescaled hc t₀
    change IsHeatSolution (rescaledMetricFamily g c hc t₀) (e (e.symm s)) (e b) φ
      (fun t x => kernelEvolution g K (e.symm s) φ (e.symm t) x) at hh
    rw [e.apply_symm_apply] at hh
    rw [hevfun]
    exact hh
  · intro s hs φ hφ u hu t ht x
    have hu' : IsHeatSolution (rescaledMetricFamily g c hc t₀)
        (e (e.symm s)) (e b) φ u := by
      simpa only [e.apply_symm_apply, e, parabolicTime_apply] using! hu
    have hh := hK.uniqueContinuousData _ (hico hs) φ hφ
      (fun r z => u (e r) z) (hu'.unscaled hc t₀) (e.symm t)
      ⟨e.symm.monotone ht.1, e.symm_apply_le.mpr ht.2⟩ x
    rw [e.apply_symm_apply] at hh
    rw [hev]
    exact hh
  · intro s hs φ hφ
    have hm : MapsTo (fun q : ℝ × M => (e.symm q.1, q.2))
        (Ioc s (e b) ×ˢ univ) (Ioc (e.symm s) b ×ˢ univ) :=
      fun q hq => ⟨⟨e.symm.strictMono hq.1.1, e.symm_apply_le.mpr hq.1.2⟩, hq.2⟩
    have hh := (hK.smoothPositiveTimeData _ (hico hs) φ hφ).comp
      (((parabolicTime_symm_contDiff c hc t₀).contMDiff.comp
        contMDiff_fst).prodMk contMDiff_snd).contMDiffOn hm
    rw [hevfun]
    simpa only [Function.comp_def, Function.uncurry, e, parabolicTime_apply] using! hh
  · intro s hs φ hφ
    have htend : Tendsto e.symm (𝓝[Ioc s (e b)] s) (𝓝[Ioc (e.symm s) b] e.symm s) := by
      simpa only [e, OrderIso.image_Ioc, OrderIso.apply_symm_apply] using!
        parabolicTime_symm_tendsto c hc t₀ s (Ioc (e.symm s) b)
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hh := (Metric.tendstoUniformly_iff.mp (hK.uniformInitial _ (hico hs) φ hφ)) ε hε
    filter_upwards [htend.eventually hh] with t ht x
    rw [hev]
    exact ht x
  · intro s hs φ hφ
    have hm : MapsTo (fun q : ℝ × M => (e.symm q.1, q.2))
        (Icc s (e b) ×ˢ univ) (Icc (e.symm s) b ×ˢ univ) :=
      fun q hq => ⟨⟨e.symm.monotone hq.1.1, e.symm_apply_le.mpr hq.1.2⟩, hq.2⟩
    have hh := (hK.smoothInitial _ (hico hs) φ hφ).comp
      (((parabolicTime_symm_contDiff c hc t₀).contMDiff.comp
        contMDiff_fst).prodMk contMDiff_snd).contMDiffOn hm
    rw [hevfun]
    simpa only [Function.comp_def, Function.uncurry, e, parabolicTime_apply] using! hh
  · intro t ht x φ hφ
    have htend : Tendsto e.symm (𝓝[Ico (e a) t] t) (𝓝[Ico a (e.symm t)] e.symm t) := by
      simpa only [e, OrderIso.image_Ico, OrderIso.apply_symm_apply] using!
        parabolicTime_symm_tendsto c hc t₀ t (Ico a (e.symm t))
    have hh := (hK.weakEarlier _ (hioc ht) x φ hφ).comp htend
    simpa only [Function.comp_apply, rescaledKernel, mul_assoc,
      integral_inverseVolume_rescaled] using! hh
  · intro s hs y φ hφ
    have htend : Tendsto e.symm (𝓝[Ioc s (e b)] s) (𝓝[Ioc (e.symm s) b] e.symm s) := by
      simpa only [e, OrderIso.image_Ioc, OrderIso.apply_symm_apply] using!
        parabolicTime_symm_tendsto c hc t₀ s (Ioc (e.symm s) b)
    have hh := (hK.weakLater _ (hico hs) y φ hφ).comp htend
    simpa only [Function.comp_apply, rescaledKernel, mul_assoc,
      integral_inverseVolume_rescaled] using! hh

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
