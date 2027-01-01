/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelScalingGeometry
import RicciFlow.Analysis.Heat.Evolving.KernelSmoothConsumer

/-!
# Exact regularity and the C2 uniqueness class under parabolic scaling

Both directions use the actual Laplacian and the original finite regularity
solution class. Smooth kernel extensions are pulled back on neighborhoods of
the two outer slab faces, without asserting regularity on the time diagonal.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open RicciFlow.Analysis.Calculus
open scoped ContDiff Topology Manifold
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The inverse physical time map acts smoothly on the actual space-time manifold. -/
theorem parabolicTime_spaceTime_contMDiff (c : ℝ) (hc : 0 < c) (t₀ : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun q : ℝ × M => ((parabolicTime c hc t₀).symm q.1, q.2)) :=
  ((parabolicTime_symm_contDiff c hc t₀).contMDiff.comp contMDiff_fst).prodMk
    contMDiff_snd

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Pullback of actual local extensions gives the exact rescaled smoothness
field, including both original outer endpoint faces. -/
theorem kernelSmoothOn_parabolic_rescale {K : KernelFunction M} {a b : ℝ}
    (hK : KernelSmoothOn (I := I) K a b) (n : ℕ)
    (c : ℝ) (hc : 0 < c) (t₀ : ℝ) :
    KernelSmoothOn (I := I) (rescaledKernel n K c t₀)
      (c * (a - t₀)) (c * (b - t₀)) := by
  let e := parabolicTime c hc t₀
  let Ψ : (ℝ × M) × (ℝ × M) → (ℝ × M) × (ℝ × M) :=
    fun q => ((e.symm q.1.1, q.1.2), (e.symm q.2.1, q.2.2))
  have hΨ : ContMDiff ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I))
      ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) ∞ Ψ :=
    ((parabolicTime_spaceTime_contMDiff (I := I) c hc t₀).comp contMDiff_fst).prodMk
      ((parabolicTime_spaceTime_contMDiff (I := I) c hc t₀).comp contMDiff_snd)
  have hm : MapsTo Ψ (kernelDomain M (e a) (e b)) (kernelDomain M a b) := by
    intro q hq
    exact ⟨e.le_symm_apply.mpr hq.1, e.symm.strictMono hq.2.1,
      e.symm_apply_le.mpr hq.2.2⟩
  intro q hq
  obtain ⟨U, hU, f, hf, he⟩ := hK (Ψ q) (hm hq)
  refine ⟨Ψ ⁻¹' U, hΨ.continuous.continuousAt.preimage_mem_nhds hU,
    fun z => c ^ (-(n : ℝ) / 2) * f (Ψ z),
    contMDiffOn_const.mul (hf.comp hΨ.contMDiffOn (mapsTo_preimage Ψ U)), ?_⟩
  intro z hz
  change c ^ (-(n : ℝ) / 2) * f (Ψ z) =
    c ^ (-(n : ℝ) / 2) * kernelUncurry K (Ψ z)
  rw [he ⟨hz.1, hm hz.2⟩]

/-- Forward transport of the original C2 heat-solution class. -/
theorem isHeatSolution_parabolic_rescale
    {g : ℝ → SmoothRiemannianMetric I M} {s b : ℝ} {φ : M → ℝ} {u : ℝ → M → ℝ}
    (h : IsHeatSolution g s b φ u) (c : ℝ) (hc : 0 < c) (t₀ : ℝ) :
    IsHeatSolution (rescaledMetricFamily g c hc t₀)
      (c * (s - t₀)) (c * (b - t₀)) φ (fun t x => u (t₀ + t / c) x) := by
  let e := parabolicTime c hc t₀
  have hm : MapsTo e.symm (Icc (e s) (e b)) (Icc s b) := by
    simpa only [OrderIso.symm_apply_apply] using
      e.symm.monotone.mapsTo_Icc (a := e s) (b := e b)
  have ho : MapsTo e.symm (Ioo (e s) (e b)) (Ioo s b) := by
    simpa only [OrderIso.symm_apply_apply] using
      e.symm.strictMono.mapsTo_Ioo (a := e s) (b := e b)
  refine ⟨h.continuous.comp
    (parabolicTime_spaceTime_contMDiff (I := I) c hc t₀).continuous.continuousOn
    (fun q hq => ⟨hm hq.1, hq.2⟩), fun t ht => h.spatialC2 _ (ho ht), ?_, ?_⟩
  · intro t ht x
    erw [sliceLaplacian_rescaledMetricFamily g c hc t₀ t
      (h.spatialC2 _ (ho ht)).contMDiffAt]
    simpa only [Function.comp_apply, parabolicTime_symm_apply, one_div, mul_comm] using!
      (h.equation _ (ho ht) x).comp t (parabolicTime_symm_hasDerivAt c hc t₀ t)
  · intro x
    exact (congrArg (fun r => u r x) (e.symm_apply_apply s)).trans (h.initial x)

/-- Pulling a rescaled C2 solution back along forward physical time gives an
original C2 solution; uniqueness therefore transports without extra smoothness. -/
theorem isHeatSolution_parabolic_unscale
    {g : ℝ → SmoothRiemannianMetric I M} {s b : ℝ} {φ : M → ℝ} {u : ℝ → M → ℝ}
    (c : ℝ) (hc : 0 < c) (t₀ : ℝ)
    (h : IsHeatSolution (rescaledMetricFamily g c hc t₀)
      (c * (s - t₀)) (c * (b - t₀)) φ u) :
    IsHeatSolution g s b φ (fun t x => u (c * (t - t₀)) x) := by
  let e := parabolicTime c hc t₀
  have hm : MapsTo e (Icc s b) (Icc (e s) (e b)) := e.monotone.mapsTo_Icc
  have ho : MapsTo e (Ioo s b) (Ioo (e s) (e b)) := e.strictMono.mapsTo_Ioo
  have hΨ : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun q : ℝ × M => (e q.1, q.2)) :=
    ((parabolicTime_contDiff c hc t₀).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  refine ⟨h.continuous.comp hΨ.continuous.continuousOn
    (fun q hq => ⟨hm hq.1, hq.2⟩), fun t ht => h.spatialC2 _ (ho ht), ?_, h.initial⟩
  intro t ht x
  have hd := (h.equation _ (ho ht) x).comp t (parabolicTime_hasDerivAt c hc t₀ t)
  rw [sliceLaplacian_rescaledMetricFamily g c hc t₀ (e t)
    (h.spatialC2 _ (ho ht)).contMDiffAt] at hd
  have he : t₀ + e t / c = t := e.symm_apply_apply t
  rw [he] at hd
  have hcancel (d : ℝ) : c⁻¹ * d * c = d := by field_simp
  simpa only [Function.comp_apply, e, parabolicTime_apply, hcancel] using! hd

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
