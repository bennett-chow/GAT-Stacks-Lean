/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalChartOverlap
import RicciFlow.Bamler.MetricFlow.ConvergenceChartLocalIdentificationGeneric

/-! # Exact isometries on buffered overlap domains of physical charts -/
noncomputable section
open Set Filter MeasureTheory Topology Manifold DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.MetricFlowPair
open scoped Manifold Topology ContDiff
namespace BryantBlueprint.PhysicalSourceSlabs
universe u v
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} (B : PhysicalSourceSlabs R)
  {ρ : ℕ → ℕ} {A J : Set ℝ}
  {C : Correspondence.{u, v} (fun o => (B.subsequencePairs ρ o).flow) A}
  (K L : ConvergenceChart (B.subsequencePairs ρ) C J) [Nonempty L.lim.Carrier]

/-- Physical inverse coordinates in a second chart, defined wherever a stage
point lies in both chart images. Outside the overlap the value is arbitrary. -/
def physicalTransition (n : ℕ) (r : ℝ) (p : K.lim.Carrier) : L.lim.Carrier :=
  Function.invFun (B.chartPointAt L n r) (B.chartPointAt K n r p)

/-- Inverse coordinates of a convergent sequence in the overlap converge at
moving times, and the inverse is an exact inverse along that sequence eventually. -/
theorem tendsto_physicalTransition {r : ℕ → ℝ} {t : ℝ} (hr : Tendsto r atTop (𝓝 t))
    (hK : t ∈ interior K.lim.times) (hL : t ∈ interior L.lim.times)
    {κ : ℕ → ℕ} (hκ : StrictMono κ) {p : K.lim.Carrier} {q : L.lim.Carrier}
    (hpq : K.lim.toSpaceTime (p, ⟨t, interior_subset hK⟩) =
      L.lim.toSpaceTime (q, ⟨t, interior_subset hL⟩))
    {ps : ℕ → K.lim.Carrier} (hps : Tendsto ps atTop (𝓝 p)) :
    Tendsto (fun n => B.physicalTransition K L (κ n) (r (κ n)) (ps n)) atTop (𝓝 q) := by
  obtain ⟨qs, hqs, he⟩ := B.exists_physical_chart_overlap K L hr hK hL hκ hpq hps
  apply hqs.congr'
  filter_upwards [he, hκ.tendsto_atTop.eventually (B.eventually_chartPointAt_pullMetric L hL hr q)]
    with n hn hi
  apply hi.1
  exact hn.trans (Function.invFun_eq ⟨qs n, hn⟩).symm

/-- On a fixed buffered compact overlap, the genuine finite-stage transition is
eventually a smooth isometry between the two varying pulled-back metrics. Its
image lies in any open set containing the limiting image of the buffer. -/
theorem eventually_physicalTransition_isometry {r : ℕ → ℝ} {t : ℝ}
    (hr : Tendsto r atTop (𝓝 t)) (hK : t ∈ interior K.lim.times)
    (hL : t ∈ interior L.lim.times) {T U : Set K.lim.Carrier}
    (hT : IsCompact T) (hU : IsOpen U) (hUT : U ⊆ T)
    (τ : K.lim.Carrier → L.lim.Carrier)
    (hτ : ∀ p ∈ T, K.lim.toSpaceTime (p, ⟨t, interior_subset hK⟩) =
      L.lim.toSpaceTime (τ p, ⟨t, interior_subset hL⟩))
    {V : Set L.lim.Carrier} (hV : IsOpen V) (hmap : MapsTo τ T V) :
    ∀ᶠ n in atTop, let φ := B.physicalTransition K L n (r n)
      MapsTo φ T V ∧ IsLocalDiffeomorphOn (𝓡 K.lim.dim) (𝓡 L.lim.dim) ∞ φ U ∧
        ∀ p ∈ U, ∀ v w : TangentSpace (𝓡 K.lim.dim) p,
          (L.pulledMetricAt n (r n)).inner (φ p) (mfderiv _ _ φ p v) (mfderiv _ _ φ p w) =
            (K.pulledMetricAt n (r n)).inner p v w := by
  classical
  let q := Classical.arbitrary L.lim.Carrier
  have hg := B.eventually_physical_chart_overlap_on_compact K L hr hK hL hT τ hτ
    (W := univ ×ˢ V) (isOpen_univ.prod hV) (fun p hp => ⟨mem_univ _, hmap hp⟩)
  filter_upwards [hg, K.eventually_embedding, L.eventually_embedding,
    B.eventually_chartPointAt_pullMetric L hL hr q,
    hr.eventually (isOpen_interior.mem_nhds hK),
    hr.eventually (isOpen_interior.mem_nhds hL)] with n hn hke hle hi htk htl
  let φ := B.physicalTransition K L n (r n)
  have hv (p : K.lim.Carrier) (hp : p ∈ T) :
      φ p ∈ V ∧ B.chartPointAt L n (r n) (φ p) = B.chartPointAt K n (r n) p := by
    obtain ⟨b, hb, he⟩ := hn p hp
    have hf : B.chartPointAt L n (r n) (φ p) = B.chartPointAt K n (r n) p :=
      Function.invFun_eq ⟨b, he⟩
    exact ⟨hi.1 (hf.trans he.symm) ▸ hb.2, hf⟩
  have hk := hke.1 (interior_subset htk)
  have hl := hle.1 (interior_subset htl)
  have heq (p : K.lim.Carrier) (hp : p ∈ U) := (hv p (hUT hp)).2.symm
  have hh := (K.chart n).transition_isometry (L.chart n) hke.2.2 hle.2.2 hle.2.1 hk hl
    (h := φ) hU (fun p hp => by
      have hd := heq p hp
      rw [B.chartPointAt_of_mem K _ hk, B.chartPointAt_of_mem L _ hl] at hd
      exact congrArg (fun o => Bamler.MetricFlow.SpaceTime.mk _ o) (Subtype.ext hd))
  refine ⟨fun p hp => (hv p hp).1, hh.1, ?_⟩
  intro p hp v w
  simpa only [ConvergenceChart.pulledMetricAt, dite_eq_left hle.2.2, dite_eq_left hke.2.2,
    localPullMetric_inner] using hh.2 p hp v w

end BryantBlueprint.PhysicalSourceSlabs
