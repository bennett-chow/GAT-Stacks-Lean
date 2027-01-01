/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ConservativeAdjointKernel
import RicciFlow.Analysis.Heat.Evolving.KernelScalingRegularity
import RicciFlow.Analysis.Heat.Evolving.KernelScalingGeometry
import RicciFlow.Analysis.Heat.Evolving.KernelSmoothConsumer
import RicciFlow.Analysis.Heat.Evolving.KernelRestriction

/-! # Restriction and exact physical scaling of conservative adjoint kernels -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Calculus RicciFlow.Geometry.Integration
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Analysis.Heat.Evolving
open Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Restrict the same conservative adjoint kernel to a smaller slab. -/
theorem IsConservativeAdjointKernel.restrict
    {g : ℝ → SmoothRiemannianMetric I M} {a b c d : ℝ} {K : KernelFunction M}
    (hK : IsConservativeAdjointKernel g a b K) (hac : a ≤ c) (hdb : d ≤ b) :
    IsConservativeAdjointKernel g c d K := by
  refine ⟨hK.smooth.mono hac hdb,
    fun s t hcs hst htd => hK.positive s t (hac.trans hcs) hst (htd.trans hdb),
    fun s t hcs hst htd => hK.adjoint s t (hac.trans_lt hcs) hst (htd.trans hdb),
    fun s t hcs hst htd => hK.integrableEarlier s t (hac.trans hcs) hst (htd.trans hdb),
    fun s t hcs hst htd => hK.mass s t (hac.trans hcs) hst (htd.trans hdb), ?_⟩
  intro t ht x φ hφ hc
  exact (hK.weakEarlier t ⟨hac.trans_lt ht.1, ht.2.trans hdb⟩ x φ hφ hc).mono_left
    (nhdsWithin_mono _ (Ico_subset_Ico hac le_rfl))

/-- The same explicitly rescaled density retains all conservative adjoint laws.
This is valid on noncompact manifolds and preserves the original weak pole. -/
theorem IsConservativeAdjointKernel.parabolic_rescale
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsConservativeAdjointKernel g a b K) (c : ℝ) (hc : 0 < c) (t₀ : ℝ) :
    IsConservativeAdjointKernel (rescaledMetricFamily g c hc t₀)
      (c * (a - t₀)) (c * (b - t₀))
      (rescaledKernel (Module.finrank ℝ E) K c t₀) := by
  let e := parabolicTime c hc t₀
  let q := c ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hslt (s t : ℝ) (has : e a ≤ s) (hst : s < t) (htb : t ≤ e b) :
      a ≤ e.symm s ∧ e.symm s < e.symm t ∧ e.symm t ≤ b :=
    ⟨e.le_symm_apply.mpr has, e.symm.strictMono hst, e.symm_apply_le.mpr htb⟩
  have hear (s t : ℝ) (hs : a ≤ s) (hst : s < t) (htb : t ≤ b) (x : M) :
      ContMDiff I 𝓘(ℝ, ℝ) 2 (fun y => K x t y s) := by
    have hh := (hK.smooth.contMDiffOn_fixed_pole htb x).comp (s := univ)
      (contMDiffOn_const.prodMk contMDiffOn_id) (fun y _ => ⟨⟨hs, hst⟩, mem_univ y⟩)
    exact (contMDiffOn_univ.mp hh).of_le (by simp)
  have hint (s : ℝ) (v : M → ℝ) :
      (∫ x, q * v x ∂riemannianVolumeMeasure I M (rescaledMetricFamily g c hc t₀ s)) =
        ∫ x, v x ∂riemannianVolumeMeasure I M (g (e.symm s)) := by
    change (∫ x, c ^ (-(Module.finrank ℝ E : ℝ) / 2) * v x
      ∂riemannianVolumeMeasure I M (scaleMetric c hc (g (e.symm s)))) = _
    simpa only [Measure.restrict_univ] using
      setIntegral_inverse_volume_scaled_density (g (e.symm s)) hc v univ
  refine ⟨hK.smooth.rescaled hc _ t₀, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t has hst htb x y
    have h := hslt s t has hst htb
    exact mul_pos (Real.rpow_pos_of_pos hc _) (hK.positive _ _ h.1 h.2.1 h.2.2 x y)
  · intro s t has hst htb x y
    have h := hslt s t has.le hst htb
    have has' : a < e.symm s := e.lt_symm_apply.mpr has
    have hd := HasDerivAt.const_mul q ((hK.adjoint _ _ has' h.2.1 h.2.2 x y).comp s
      (parabolicTime_symm_hasDerivAt c hc t₀ s))
    change HasDerivAt (fun r => q * K x (e.symm t) y (e.symm r))
      (-sliceLaplacian (rescaledMetricFamily g c hc t₀) s
        (fun z => q * K x (e.symm t) z (e.symm s)) y +
        metricScalarAt (rescaledMetricFamily g c hc t₀ s) y *
          (q * K x (e.symm t) y (e.symm s))) s
    have hmul : ContMDiffAt I 𝓘(ℝ, ℝ) 2
        (fun z => q * K x (e.symm t) z (e.symm s)) y :=
      contMDiffAt_const.mul (hear _ _ h.1 h.2.1 h.2.2 x).contMDiffAt
    erw [sliceLaplacian_rescaledMetricFamily g c hc t₀ s hmul,
      sliceLaplacian_const_mul g (e.symm s) q (hear _ _ h.1 h.2.1 h.2.2 x).contMDiffAt]
    simp only [rescaledMetricFamily, metricScalarAt_scaleMetric]
    dsimp only [e, parabolicTime_symm_apply, sliceLaplacian] at hd ⊢
    convert hd using 1
    · rfl
    · ring
  · intro s t has hst htb x
    have h := hslt s t has hst htb
    have hi := (hK.integrableEarlier _ _ h.1 h.2.1 h.2.2 x).const_mul q
    change Integrable (fun y => q * K x (e.symm t) y (e.symm s))
      (riemannianVolumeMeasure I M (scaleMetric c hc (g (e.symm s))))
    rw [volume_scaleMetric]
    exact hi.smul_measure (ENNReal.pow_ne_top (by simp))
  · intro s t has hst htb x
    have h := hslt s t has hst htb
    rw [show (∫ y, rescaledKernel (Module.finrank ℝ E) K c t₀ x t y s
      ∂riemannianVolumeMeasure I M (rescaledMetricFamily g c hc t₀ s)) =
        ∫ y, K x (e.symm t) y (e.symm s) ∂riemannianVolumeMeasure I M (g (e.symm s)) from
          hint s _]
    exact hK.mass _ _ h.1 h.2.1 h.2.2 x
  · intro t ht x φ hφ hφc
    have ht' : e.symm t ∈ Ioc a b := ⟨e.lt_symm_apply.mpr ht.1, e.symm_apply_le.mpr ht.2⟩
    have htend : Tendsto e.symm (𝓝[Ico (e a) t] t) (𝓝[Ico a (e.symm t)] e.symm t) := by
      simpa only [e, OrderIso.image_Ico, OrderIso.apply_symm_apply] using
        parabolicTime_symm_tendsto c hc t₀ t (Ico a (e.symm t))
    have hh := (hK.weakEarlier _ ht' x φ hφ hφc).comp htend
    apply hh.congr'
    filter_upwards with s
    change (∫ y, K x (e.symm t) y (e.symm s) * φ y
      ∂riemannianVolumeMeasure I M (g (e.symm s))) = _
    rw [show (fun y => rescaledKernel (Module.finrank ℝ E) K c t₀ x t y s * φ y) =
      (fun y => q * (K x (e.symm t) y (e.symm s) * φ y)) by
        funext y; exact mul_assoc _ _ _]
    exact (hint s _).symm

end RicciFlow.Analysis.Heat.Evolving
