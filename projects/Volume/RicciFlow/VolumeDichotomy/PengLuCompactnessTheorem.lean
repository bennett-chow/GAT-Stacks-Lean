/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.PengLuLocalDensityLimit
import RicciFlow.VolumeDichotomy.PengLuGlobalInterior
import RicciFlow.VolumeDichotomy.PengLuLimitTrace
import RicciFlow.VolumeDichotomy.PengLuPoleTrace
import RicciFlow.VolumeDichotomy.PengLuSliceMass
import RicciFlow.VolumeDichotomy.PengLuLimitPositivity

/-! # Peng Lu compactness for closed conjugate heat kernels -/

noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.VolumeDichotomy

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (M N : Type*) [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- The specialization of Peng Lu's Theorem 2.1 to actual closed Ricci-flow kernels.
The subsequence and limiting fundamental density work simultaneously on every compact
interior cylinder in the given comparison maps. -/
theorem pengLu_conjugate_kernel_compactness : PengLuConjugateKernelCompactness E M N := by
  intro _ _ l h hl G g Φ K hG hg hK hcmp p σ hσ
  obtain ⟨H⟩ := hcmp
  let f (n : ℕ) (z : ℝ × M) := K (σ n) (Φ (σ n) p) h (Φ (σ n) z.2) z.1
  obtain ⟨τ, hτ, k, hsm, hnn, hpde, hconv⟩ :=
    exists_global_conjugate_heat_limit_of_local_limits G l h p f (by
      intro U hU hC r hr
      let : Nonempty U := hU
      obtain ⟨a, w, ha, hs, hc, hd, hn⟩ :=
        H.exists_local_density_limit hl hG hg hK p (σ ∘ r) (hσ.comp hr) U hC
      exact ⟨a, ha, w, hs, fun C hC' hsub => hc C hsub hC', hd, hn⟩)
  let θ := σ ∘ τ
  have hθ := (hσ.comp hτ).tendsto_atTop
  have hus (s : ℝ) (hs : s ∈ Ioo l h) (C : Set M) (hC : IsCompact C) :
      TendstoUniformlyOn (fun i x => K (θ i) (Φ (θ i) p) h (Φ (θ i) x) s) (k s) atTop C := by
    have hc := hconv ({s} ×ˢ C) (isCompact_singleton.prod hC)
      (prod_mono (singleton_subset_iff.mpr hs) (subset_univ C))
    rw [Metric.tendstoUniformlyOn_iff] at hc ⊢
    intro ε hε
    exact (hc ε hε).mono fun i hi x hx => hi (s,x) ⟨mem_singleton s, hx⟩
  have hkcont (s : ℝ) (hs : s ∈ Ioo l h) : Continuous (k s) :=
    continuousOn_univ.mp <| hsm.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun y _ => ⟨hs, mem_univ y⟩)
  have hm (s : ℝ) (hs : s ∈ Ioo l h) :
      ∫⁻ x, ENNReal.ofReal (k s x) ∂riemannianVolumeMeasure _ M (G s) ≤ 1 := by
    refine lintegral_le_of_comparison_limit (G s) H.reference (fun i => H.extensionMetric (θ i) s)
      (fun i => g (θ i) s) (fun i => Φ (θ i)) ?_ ?_
      (fun i y => K (θ i) (Φ (θ i) p) h y s) ?_ (k s) ?_ ?_
    · intro C hC
      filter_upwards [hθ.eventually (H.agrees C hC)] with i hi
      obtain ⟨U, ho, hCU, hU, he⟩ := hi
      exact ⟨⟨U, ho⟩, hCU, hU, he s (Ioo_subset_Icc_self hs)⟩
    · intro x
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [hθ.eventually (H.jets {x} isCompact_singleton 0 ε hε)] with i hi
      have hb := derivNorm_le_sup (isCompact_singleton (x := x)) (le_refl 0)
        (H.extensionMetric (θ i) s) (G s) H.reference (mem_singleton x)
      have h0 : 0 ≤ metricDerivNorm 0 (H.extensionMetric (θ i) s) (G s) H.reference x :=
        Real.sqrt_nonneg _
      rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
      exact hb.trans_lt (hi s (Ioo_subset_Icc_self hs))
    · intro i
      exact ((hK (θ i) s hs).smooth.contMDiff_spatial le_rfl hs.2 le_rfl).continuous.comp
        (continuous_const.prodMk continuous_id)
    · intro x
      exact (hus s hs {x} isCompact_singleton).tendsto_at (mem_singleton x)
    · intro i
      exact ((actual_closed_kernel_interior (hg (θ i)) (hK (θ i)) (Φ (θ i) p)).2.2.2 s hs).le
  have htrace := fun ψ hψ hsupport =>
    H.tendsto_smooth_compact_test_at_pole hl hG hg K hK p θ hθ hkcont hus (ψ := ψ) hψ hsupport
  refine ⟨τ, hτ, k, ⟨hsm, conjugateHeat_pos_of_smooth_terminal_trace hG hsm hnn hpde htrace,
    hpde, ?_⟩, hm, ?_⟩
  · intro ψ hψ hsupport
    apply tendsto_compact_test_of_subprobability_smooth_pole (I := 𝓘(ℝ, E))
      (fun s => riemannianVolumeMeasure _ M (G s)) k p _ htrace hψ hsupport
    filter_upwards [Ioo_mem_nhdsLT hl] with s hs
    exact ⟨(hkcont s hs).aestronglyMeasurable, Eventually.of_forall (hnn s hs), hm s hs⟩
  · intro C hC a b hwin η hη
    have hc := hconv (Icc a b ×ˢ C) (isCompact_Icc.prod hC) (prod_mono hwin (subset_univ C))
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hc η hη] with i hi
    intro s hs y hy
    simpa only [Real.dist_eq, abs_sub_comm, Function.uncurry_apply_pair, f] using
      hi (s, y) ⟨hs, hy⟩

end RicciFlow.VolumeDichotomy
