/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularComparisonProbes
import RicciFlow.VolumeDichotomy.KernelBufferTime
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # Capture of a moving center from its retained kernel mass -/
noncomputable section
open Set Filter Function MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] {d : ℕ} {D : Type*} [TopologicalSpace D]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) D] [IsManifold (𝓡 d) ∞ D] [T2Space D]
private local instance : MeasurableSpace D := borel D
private local instance : BorelSpace D := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

omit [T2Space D] in
/-- A probability measure on a connected Riemannian manifold gives more
than half its mass to some finite ball about any chosen point. -/
theorem exists_half_mass_closed_ball [ConnectedSpace D] (g : SmoothRiemannianMetric (𝓡 d) D)
    (p : D) (μ : Measure D) [IsProbabilityMeasure μ] :
    ∃ A : ℝ, 0 < A ∧ 1/2 < μ.real (riemannianClosedBallOf g p A) := by
  let B := fun n : ℕ => riemannianClosedBallOf g p ((n : ℝ)+1)
  have hmono : Monotone B := fun n k hnk _ hx =>
    hx.trans (ENNReal.ofReal_le_ofReal (add_le_add_left (Nat.cast_le.mpr hnk) 1))
  have hfull : ⋃ n, B n = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨n,hn⟩ := exists_nat_gt (riemannianEDistOf g p y).toReal
    apply mem_iUnion.mpr
    refine ⟨n,?_⟩
    change riemannianEDistOf g p y ≤ ENNReal.ofReal ((n : ℝ)+1)
    rw [← ENNReal.ofReal_toReal (riemannianEDistOf_ne_top g p y)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [hfull,measure_univ] at h
  have ht : Tendsto (fun n => μ.real (B n)) atTop (𝓝 1) := by
    simpa only [Measure.real,ENNReal.toReal_one,comp_def] using
      (ENNReal.tendsto_toReal (by simp : (1 : ℝ≥0∞) ≠ ⊤)).comp h
  obtain ⟨n,hn⟩ := (ht.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2<1))).exists
  exact ⟨(n:ℝ)+1,by positivity,hn⟩

/-- The physical centers have convergent representatives in this very chart,
and their limit has the specified scalar curvature. -/
def RegularSliceComparison.RepresentsScalarCenter
    {g : SmoothRiemannianMetric (𝓡 d) D} {p : D}
    {G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N} {ν : ℕ → Measure N} {m : Set D → ℝ}
    (c : RegularSliceComparison g p G ν m) (z : ℕ → N) (L : ℝ) : Prop :=
  ∃ (x : c.domain) (xᵢ : ℕ → c.domain) (l : ℕ → ℕ), StrictMono l ∧
    Tendsto (xᵢ ∘ l) atTop (𝓝 x) ∧
    (∀ᶠ i in atTop, c.embed (l i) (xᵢ (l i)) = z (c.seq (l i))) ∧ metricScalarAt g x.val = L

/-- The scalar at a captured center is recovered by ordinary smooth
comparison, including when the lifted points move inside the chart. -/
theorem RegularSliceComparison.scalar_eq_of_compact_capture [SigmaCompactSpace D]
    {g : SmoothRiemannianMetric (𝓡 d) D} {p : D}
    {G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N} {ν : ℕ → Measure N} {m : Set D → ℝ}
    (c : RegularSliceComparison g p G ν m) (z : ℕ → N) {L : ℝ}
    (hscalar : Tendsto (fun i => metricScalarAt (G i) (z i)) atTop (𝓝 L))
    (C : Set c.domain) (hC : IsCompact C) (hcap : ∀ᶠ i in atTop, z (c.seq i) ∈ c.embed i '' C) :
    ∃ (x : c.domain) (xᵢ : ℕ → c.domain) (l : ℕ → ℕ), StrictMono l ∧
      Tendsto (xᵢ ∘ l) atTop (𝓝 x) ∧ (∀ᶠ i in atTop, c.embed (l i) (xᵢ (l i)) = z (c.seq (l i))) ∧
      metricScalarAt g x.val = L := by
  classical
  let : SecondCountableTopology D :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin d)) D
  let : LocallyCompactSpace c.domain :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) c.domain
  let : SigmaCompactSpace c.domain := sigmaCompactSpace_of_locallyCompact_secondCountable
  let xᵢ := fun i => if hi : z (c.seq i) ∈ c.embed i '' C then hi.choose else ⟨p,c.contains⟩
  have he : ∀ᶠ i in atTop, xᵢ i ∈ C ∧ c.embed i (xᵢ i) = z (c.seq i) := by
    filter_upwards [hcap] with i hi
    simpa only [xᵢ,dite_eq_left hi] using hi.choose_spec
  obtain ⟨x,_,l,hl,hx⟩ := hC.tendsto_subseq' (he.mono fun _ hi => hi.1).frequently
  have he' := hl.tendsto_atTop.eventually he
  refine ⟨x,xᵢ,l,hl,hx,he'.mono (fun _ hi => hi.2),?_⟩
  let g₀ := g.restrictOpen c.domain
  have huni : TendstoUniformlyOn (fun i y => metricScalarAt (G (c.seq i)) (c.embed i y))
      (metricScalarAt g₀) atTop C := by
    simpa only [metricScalarAt_localPull] using
      (c.metric C hC 2).tendstoUniformlyOn_metricScalarAt hC
  have hlim := (huni.seq_tendstoUniformlyOn l hl.tendsto_atTop).tendsto_comp
    (x := x) ((metricScalar_smooth g₀).continuous.continuousWithinAt)
    (tendsto_nhdsWithin_iff.mpr ⟨hx,he'.mono (fun _ hi => hi.1)⟩)
  have heq := tendsto_nhds_unique hlim ((hscalar.comp (c.strict.comp hl).tendsto_atTop).congr'
    (he'.mono (fun i hi => congrArg (metricScalarAt (G (c.seq (l i)))) hi.2.symm)))
  simpa only [g₀,metricScalarAt_restrictOpen] using heq

end RicciFlow.VolumeDichotomy

