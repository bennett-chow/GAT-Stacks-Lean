/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientSignedLimit
import RicciFlow.VolumeDichotomy.ClosedSignedHeatAtlasValues
import RicciFlow.VolumeDichotomy.ClosedSignedHeatAtlasOverlap
import RicciFlow.Bamler.MetricFlow.Lemma923ChartExport

/-! # One compatible caloric limit on the original ancient atlas -/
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

/-- Extract once on a countable family of bands of the original ancient
atlas. Each limit solves the physical heat equation and the limits agree at
every shared spacetime point. Bounds for the kernel-weighted square may
depend on the band. -/
theorem original_strict_past_common_caloric_field (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ) {ι : Type*} [Countable ι]
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (W : ∀ k, Opens (K k).lim.Carrier) [∀ k, Nonempty (W k)] [∀ k, SigmaCompactSpace (W k)]
    (l₀ r₀ l r : ι → ℝ) (hl : ∀ k, l k ∈ Ioo (l₀ k) (r₀ k))
    (hr : ∀ k, r k ∈ Ioo (l₀ k) (r₀ k)) (hlr : ∀ k, l k < r k)
    (hwide : ∀ k, Ioo (l₀ k) (r₀ k) ⊆ (K k).lim.times) (f : ℕ → ℝ → N → ℝ)
    (hf : ∀ k, ∀ᶠ i in atTop,
      IsHeatOn (RealTimeInterval.closed (l₀ k) (r₀ k) ((hl k).1.trans (hl k).2).le)
        (leviCivitaFamily (P.metric (σ i))) (f i))
    (B : ι → ℝ) (hB : ∀ k, 0 ≤ B k) (hmass : ∀ k, ∀ᶠ i in atTop, ∀ t ∈ Icc (l k) (r k),
      (∫⁻ x, ENNReal.ofReal (f i t x ^ 2 * P.sliceKernelDensity t (σ i) x)
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) N (P.metric (σ i) t)) ≤ ENNReal.ofReal (B k)) :
    let F k i := pullFun ((K k).chart i) ((K k).toCarrier i) (fun z => f i z.time z.point.val)
    let D k := Ioo (l k) (r k) ×ˢ (W k : Set (K k).lim.Carrier)
    let V k := EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (K k).lim.dim))))
    ∃ (τ : ℕ → ℕ) (v : ∀ k, ℝ × (K k).lim.Carrier → ℝ), StrictMono τ ∧
      (∀ k, ContMDiffOn (𝓘(ℝ).prod (𝓡 (K k).lim.dim)) 𝓘(ℝ) ∞ (v k) (D k) ∧
        TendstoLocallyUniformlyOn (fun n => F k (τ n)) (v k) atTop (D k) ∧
        (∀ c : OpenPartialHomeomorph (ℝ × (K k).lim.Carrier) (ℝ × V k),
          ContMDiffOn 𝓘(ℝ, ℝ × V k) (𝓘(ℝ).prod (𝓡 (K k).lim.dim)) ∞ c.symm c.target →
          MapCInfConvergenceOnCompacts (c.target ∩ c.symm ⁻¹' D k)
            (fun i z => F k (τ i) (c.symm z)) (fun z => v k (c.symm z))) ∧
        ∀ t ∈ Ioo (l k) (r k), ∀ x : W k, let g := ((K k).lim.metric t).restrictOpen (W k)
          HasDerivAt (fun s => v k (s, x.val)) (laplacian (LeviCivita g) g (fun y : W k =>
            v k (t, y.val)) x) t) ∧
      ∀ i j t (x : W i) (z : W j), t ∈ Ioo (l i) (r i) → t ∈ Ioo (l j) (r j) →
        ∀ (hi : t ∈ (K i).lim.times) (hj : t ∈ (K j).lim.times),
          (K i).lim.toSpaceTime (x.val, ⟨t, hi⟩) = (K j).lim.toSpaceTime (z.val, ⟨t, hj⟩) →
            v i (t, x.val) = v j (t, z.val) := by
  classical
  intro F D V
  let C (k : ι) := {c : OpenPartialHomeomorph (ℝ × (K k).lim.Carrier) (ℝ × V k) //
    ContMDiffOn 𝓘(ℝ, ℝ × V k) (𝓘(ℝ).prod (𝓡 (K k).lim.dim)) ∞ c.symm c.target}
  let U (k : ι) (c : C k) := c.val.target ∩ c.val.symm ⁻¹' D k
  let e (k : ι) (c : C k) := (c.val.symm : (ℝ × V k) → (ℝ × (K k).lim.Carrier))
  let caloric (k : ι) (v : ℝ × (K k).lim.Carrier → ℝ) :=
    ContMDiffOn (𝓘(ℝ).prod (𝓡 (K k).lim.dim)) 𝓘(ℝ) ∞ v (D k) ∧
      ∀ t ∈ Ioo (l k) (r k), ∀ x : W k, let g := ((K k).lim.metric t).restrictOpen (W k)
        HasDerivAt (fun s => v (s, x.val)) (laplacian (LeviCivita g) g (fun y : W k =>
          v (t, y.val)) x) t
  obtain ⟨τ, hτ, hlocal⟩ := closedLine_common_signed_values_and_jets D U e F caloric (by
    intro k ρ hρ
    let A := ((K k).comp hρ).ofMapMap
    let W₁ : Opens A.lim.Carrier := W k
    let : Nonempty W₁ := inferInstanceAs (Nonempty (W k))
    let : SigmaCompactSpace W₁ := inferInstanceAs (SigmaCompactSpace (W k))
    obtain ⟨θ, v, hθ, hv, hval, hjet, heat⟩ := P.exists_original_strict_past_signed_heat_limit
      full hH (σ ∘ ρ) (hσ.comp hρ) A W₁ (hl k) (hr k) (hlr k) (hwide k) (f ∘ ρ)
      (hρ.tendsto_atTop.eventually (hf k)) (hB k) (hρ.tendsto_atTop.eventually (hmass k))
    exact ⟨θ, hθ, v, ⟨hv, heat⟩, hval, fun c => hjet c.val c.property⟩)
  choose v hreg hval hjet using hlocal
  refine ⟨τ, v, hτ, (fun k => ⟨(hreg k).1, hval k, fun c hc => hjet k ⟨c, hc⟩, (hreg k).2⟩), ?_⟩
  intro i j t x z hti htj hKi hKj heq
  have hx : (t, x.val) ∈ D i := ⟨hti, x.property⟩
  have hz : (t, z.val) ∈ D j := ⟨htj, z.property⟩
  exact closedLine_signed_limits_eq_on_chart_overlap (K i) (K j)
    (fun n z => f n z.time z.point.val) hτ x.val z.val t hKi hKj heq
    (isOpen_Ioo.prod (W j).isOpen) hz (v i (t, x.val)) (v j) ((hreg j).1.continuousOn _ hz)
    ((hval i).tendsto_at hx) (hval j)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
