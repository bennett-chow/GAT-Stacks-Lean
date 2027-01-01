/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowEvolvedCompactness
import RicciFlow.Bamler.MetricFlow.Lemma923ChartExport
import RicciFlow.Bamler.MetricFlow.ConvergenceChartConjugateShift

/-! # Full smooth convergence from identified values of the closed heat evolutions -/
noncomputable section
open Set Filter TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal

universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- If the original bounded seed evolutions have a prescribed pointwise limit on
an interior window, all spacetime jets converge to that limit along the entire
chosen row sequence. Different seeds can therefore be compared on these rows. -/
theorem original_window_evolved_seed_jets_of_values {a b : ℝ} (hbh : b ≤ h)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex (Option.map σ)) ∅)
    (W : Opens K.lim.Carrier) [Nonempty W] [SigmaCompactSpace W]
    {l₀ r₀ l r : ℝ} (hl : l ∈ Ioo l₀ r₀) (hr : r ∈ Ioo l₀ r₀) (hlr : l < r)
    (hwide : Ioo l₀ r₀ ⊆ K.lim.times)
    {s : ℝ} (hsl : s ≤ l₀) (hrh : r₀ < h) (ψ : ℕ → N → ℝ) (C : ℝ)
    (hψ : ∀ᶠ i in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (ψ i) ∧ ∀ x, |ψ i x| ≤ C) :
    let H (i : ℕ) := heatKernelOverOfLocallySmooth (P.metric (σ i)) ordConnected_Icc
      (P.ricciFlow (σ i)).locallySmooth
    let f i := kernelEvolution (P.metric (σ i)) (H i) s (ψ i)
    let F i := pullFun (K.chart i) (K.toCarrier i) (fun z => f i z.time z.point.val)
    let D := Ioo l r ×ˢ (W : Set K.lim.Carrier)
    ∀ v : ℝ × K.lim.Carrier → ℝ, (∀ z ∈ D, Tendsto (fun i => F i z) atTop (𝓝 (v z))) →
      CInfLocConvergesOn (n := K.lim.dim) D F v := by
  intro H f F D v hval
  have hopen : IsOpen D := isOpen_Ioo.prod W.isOpen
  let : LocallyCompactSpace K.lim.Carrier :=
    Manifold.locallyCompact_of_finiteDimensional (𝓡 K.lim.dim)
  apply CInfLocConvergesOn.of_forall_subseq hopen
  intro ρ hρ
  let A := (K.comp hρ).ofMapMap
  let U : Opens A.lim.Carrier := W
  let : Nonempty U := inferInstanceAs (Nonempty W)
  let : SigmaCompactSpace U := inferInstanceAs (SigmaCompactSpace W)
  obtain ⟨κ, u, hκ, _, hloc, hjets, _⟩ :=
    P.exists_smooth_evolved_seed_on_original_window hbh htimes (σ ∘ ρ) (hσ.comp hρ) A U
      hl hr hlr hwide hsl hrh (ψ ∘ ρ) C (hρ.tendsto_atTop.eventually hψ)
  have hfull : CInfLocConvergesOn (n := K.lim.dim) D (fun i => F (ρ (κ i))) u :=
    cInfLocConvergesOn_of_finrank hloc hjets
  refine ⟨κ, hκ, CInfLocConvergesOn.congr_eventually hopen hfull
    (fun _ h _ => ⟨D, hopen, h, Eventually.of_forall (fun _ _ _ => rfl)⟩) ?_⟩
  intro z hz
  exact tendsto_nhds_unique ((hval z hz).comp (hρ.comp hκ).tendsto_atTop)
    (hfull.1.tendsto_at hz)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
