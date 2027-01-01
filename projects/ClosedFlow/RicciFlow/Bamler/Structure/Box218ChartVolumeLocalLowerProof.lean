/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218ChartDefectUpgradeProof
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityContinuity
import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness
import RicciFlow.Geometry.Metric.Family.EndpointRegularity

/-! # Box 2.18, child (Ae-2b): chart volumes of open sets are locally bounded below in time

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 2.18 (l.746–772), proof via
Theorem 15.69 (l.5581), second paragraph (l.5607–5614).

`box218ChartVolumeLocalLower` proves `Box218ChartVolumeLocalLowerStatement`
(`Box218ChartDefectUpgradeProof.lean:89`, frozen).

*Proof.* The limit times `(-T_∞, 0)` are open, so the chart times `φ.times` form a
neighbourhood of `s`; pick `[a, b] ∋ s` in them, a neighbourhood of `s`. The chart flow is
locally smooth on `[a, b] × M'` (`IsRicciFlowOn.locallySmooth`), so the volume density
`ρ_t = dvol_{g_t} / dvol_{g_s}` is jointly continuous near `{s} × M'`
(`riemannianVolumeDensity_family_continuousOn`) and equals `1` at `t = s`. For a compact
neighbourhood `K ⊆ U` of a point of `U`, compactness gives `ρ_t > 1/2` on `K` for `t` near `s`,
so `vol_{g_t}(U) ≥ vol_{g_t}(K) = ∫_K ρ_t dvol_{g_s} ≥ (1/2) vol_{g_s}(K) > 0`
(`riemannianVolumeMeasure_eq_withDensity`, `riemannianVolumeMeasure_isOpenPosMeasure`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff NNReal ENNReal

attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

namespace RicciFlow.Bamler.Structure

/-- **(Ae-2b) `Box218ChartVolumeLocalLowerStatement`**: for a regular chart `φ`, a chart time
`s` and a nonempty open set `U` of the chart manifold, `vol_{g_t}(U)` is bounded below by some
`δ > 0` for all `t` near `s`. Here `δ = (1/2) vol_{g_s}(K)` for a compact neighbourhood
`K ⊆ U` of a point of `U`. -/
theorem box218ChartVolumeLocalLower : Box218ChartVolumeLocalLowerStatement := by
  intro n _ Y₀ τ₀ Tinf L φ hφ s U hUo hUne
  have := RicciFlow.Analysis.Heat.SmoothKernel.borelSpace_borelOf φ.Carrier
  have : LocallyCompactSpace φ.Carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin φ.dim)) φ.Carrier
  -- the chart times are a neighbourhood of `s`
  have hlim : IsOpen L.limit.times := by
    rw [L.times_eq]
    exact box218_isOpen_limitTimes_ae2 Tinf
  have htimes : φ.times ∈ 𝓝 (s : ℝ) := by
    have h := φ.times_mem_nhdsWithin _ s.2
    rwa [nhdsWithin_eq_nhds.2 (hlim.mem_nhds (φ.times_subset s.2))] at h
  obtain ⟨a, b, hsab, habN, habT⟩ := exists_Icc_mem_subset_of_mem_nhds htimes
  have hab : a ≤ b := hsab.1.trans hsab.2
  -- joint continuity of the volume density against `g_s`
  have hgs : RicciFlow.Geometry.Metric.Family.LocallySmoothOn φ.metric (Icc a b) :=
    φ.isRicciFlowOn.locallySmooth a (habT ⟨le_rfl, hab⟩) b (habT ⟨hab, le_rfl⟩) hab
  have hρc := riemannianVolumeDensity_family_continuousOn (φ.metric (s : ℝ)) φ.metric
    fun α i j =>
      (chartGramMatrix_joint_contMDiffOn φ.metric (Icc a b) hgs.contMDiffOn α i j).continuousOn
  -- a compact neighbourhood `K ⊆ U` of positive `g_s`-volume
  obtain ⟨p, hpU⟩ := hUne
  obtain ⟨K, hK, hpK, hKU⟩ := exists_compact_subset hUo hpU
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have : (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric (s : ℝ))).IsOpenPosMeasure :=
    riemannianVolumeMeasure_isOpenPosMeasure (φ.metric (s : ℝ))
  have hμK : riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric (s : ℝ)) K ≠ 0 :=
    (Measure.measure_pos_of_nonempty_interior _ ⟨p, hpK⟩).ne'
  -- the density exceeds `1/2` on `K` for `t` near `s`
  have hev : ∀ᶠ t in 𝓝 (s : ℝ), ∀ z ∈ K,
      (1 / 2 : ℝ) < riemannianVolumeDensity (φ.metric (s : ℝ)) (φ.metric t) z := by
    refine hK.eventually_forall_of_forall_eventually fun z _ => ?_
    have hc : ContinuousAt (fun x : ℝ × φ.Carrier =>
        riemannianVolumeDensity (φ.metric (s : ℝ)) (φ.metric x.1) x.2) ((s : ℝ), z) :=
      hρc.continuousAt (prod_mem_nhds habN univ_mem)
    have hm : Ioi (1 / 2 : ℝ) ∈
        𝓝 (riemannianVolumeDensity (φ.metric (s : ℝ)) (φ.metric (s : ℝ)) z) := by
      rw [riemannianVolumeDensity_self]
      exact Ioi_mem_nhds (by norm_num)
    exact hc.eventually hm
  refine ⟨ENNReal.ofReal (1 / 2) *
      riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric (s : ℝ)) K,
    mul_ne_zero (by simp) hμK, ?_⟩
  filter_upwards [hev] with t ht
  calc ENNReal.ofReal (1 / 2) * riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric (s : ℝ)) K
      = ∫⁻ _ in K, ENNReal.ofReal (1 / 2)
          ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric (s : ℝ)) :=
        (setLIntegral_const K _).symm
    _ ≤ ∫⁻ z in K, ENNReal.ofReal (riemannianVolumeDensity (φ.metric (s : ℝ)) (φ.metric t) z)
          ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric (s : ℝ)) :=
        setLIntegral_mono' hKm fun z hz => ENNReal.ofReal_le_ofReal (ht z hz).le
    _ = riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t) K := by
        rw [riemannianVolumeMeasure_eq_withDensity (φ.metric (s : ℝ)) (φ.metric t),
          withDensity_apply _ hKm]
    _ ≤ riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t) U := measure_mono hKU

end RicciFlow.Bamler.Structure
