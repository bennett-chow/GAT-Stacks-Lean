/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalChartOverlap
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Image

/-! # Uniform reverse coverage of compact chart cores by a marked sheet -/
noncomputable section
open Set Filter Topology Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.MetricFlowPair
open scoped Manifold Topology ContDiff NNReal
namespace BryantBlueprint.PhysicalSourceSlabs
universe u v
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} (B : PhysicalSourceSlabs R)
  {ρ : ℕ → ℕ} {A J : Set ℝ}
  {C : Correspondence.{u, v} (fun o => (B.subsequencePairs ρ o).flow) A}

/-- Every compact core of any regular convergence chart above the open band
is contained in the actual image of the global marked embedding on late stages.
The hypotheses only describe its local parametrization at individual limit points. -/
theorem eventually_chart_core_in_sheet
    {r : ℕ → ℝ} {t : ℝ} (hr : Tendsto r atTop (𝓝 t))
    {W : Set (Euc 4)} {s : ℕ → Euc 4 → S.Space}
    (K : ConvergenceChart (B.subsequencePairs ρ) C J) (hK : t ∈ interior K.lim.times)
    {L : Set K.lim.Carrier} (hL : IsCompact L)
    (hloc : ∀ p ∈ L, ∃ (D : ConvergenceChart (B.subsequencePairs ρ) C J)
      (hD : t ∈ interior D.lim.times)
      (d : PartialDiffeomorph (𝓡 4) (𝓡 D.lim.dim) (Euc 4) D.lim.Carrier ∞)
      (z : Euc 4) (V : Set (Euc 4)) (b : ℕ → Euc 4 → Euc 4),
      z ∈ d.source ∧ K.lim.toSpaceTime (p, ⟨t, interior_subset hK⟩) =
        D.lim.toSpaceTime (d z, ⟨t, interior_subset hD⟩) ∧ IsOpen V ∧ z ∈ V ∧ V ⊆ W ∧
        MapCInfConvergenceOnCompacts V b id ∧ (∀ n, ContDiffOn ℝ ∞ (b n) V) ∧
        ∀ᶠ n in atTop, ∀ x ∈ V, B.chartPointAt D n (r n) (d (b n x)) = s n x) :
    ∀ᶠ n in atTop, B.chartPointAt K n (r n) '' L ⊆ s n '' W := by
  classical
  let : SecondCountableTopology K.lim.Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (Euc K.lim.dim) K.lim.Carrier
  by_contra! hbad
  obtain ⟨σ, hσ, hh⟩ := extraction_of_frequently_atTop hbad
  have hb (n : ℕ) : ∃ p ∈ L, B.chartPointAt K (σ n) (r (σ n)) p ∉ s (σ n) '' W := by
    obtain ⟨_, ⟨p, hp, rfl⟩, hn⟩ := not_subset.mp (hh n)
    exact ⟨p, hp, hn⟩
  choose ps hps hfail using hb
  obtain ⟨p, hp, κ, hκ, hps'⟩ := hL.isSeqCompact hps
  obtain ⟨D, hD, d, z, V, b, hzd, heq, hV, hzV, hVW, hconv, hsmooth, hsheet⟩ := hloc p hp
  obtain ⟨qs, hqs, hsync⟩ := B.exists_physical_chart_overlap K D hr hK hD (hσ.comp hκ) heq hps'
  have htarget := d.map_source hzd
  have hdq := (d.contMDiffOn_invFun.continuousOn.continuousAt
    (d.open_target.mem_nhds htarget)).tendsto.comp hqs
  change Tendsto (d.symm ∘ qs) atTop (𝓝 (d.symm (d z))) at hdq
  have hdq₀ : d.symm (d z) = z := d.left_inv hzd
  rw [hdq₀] at hdq
  obtain ⟨T, hT, hzT, hTV⟩ := exists_compact_subset hV hzV
  obtain ⟨Z, _, _, hZV, hRange⟩ := hconv.exists_compact_eventually_subset_image hV
    (fun _ _ hLV => Eventually.of_forall fun n => (hsmooth n).mono hLV) hT hTV
  have htar := hqs.eventually (d.open_target.mem_nhds htarget)
  have hsmall := hdq.eventually (isOpen_interior.mem_nhds hzT)
  obtain ⟨n, hn, hrt, hs, hZ, hsh⟩ := (hsync.and (htar.and (hsmall.and
    (((hσ.comp hκ).tendsto_atTop.eventually hRange).and
      ((hσ.comp hκ).tendsto_atTop.eventually hsheet))))).exists
  obtain ⟨x, hx, he⟩ := hZ (interior_subset hs)
  apply hfail (κ n)
  refine ⟨x, hVW (hZV hx), ?_⟩
  change B.chartPointAt D (σ (κ n)) (r (σ (κ n))) (qs n) = _ at hn
  have hdx : d (b (σ (κ n)) x) = qs n := (congrArg d he).trans (d.right_inv hrt)
  exact (hsh x (hZV hx)).symm.trans ((congrArg (B.chartPointAt D _ _) hdx).trans hn)

end BryantBlueprint.PhysicalSourceSlabs
