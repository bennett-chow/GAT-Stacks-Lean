/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularSliceComparison
import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-! # Vanishing averaged errors at prescribed chart poles -/
noncomputable section
open Set Filter Function MeasureTheory TopologicalSpace Bamler Bamler.MetricFlow
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩


/-- Each positive-mass compact neighborhood forces an actual embedded good
point in all sufficiently late rows. Arbitrary compact boundaries are allowed. -/
private theorem good_point_in_compact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] (μ : ℕ → Measure Y)
    (e : ℕ → X → Y) (ce : ∀ i, Continuous (e i)) {C : Set X} (hC : IsCompact C)
    {m : ℝ} (pos : 0 < m) (mass : Tendsto (fun i => (μ i).real (e i '' C)) atTop (𝓝 m))
    (D : ℕ → Y → ℝ≥0∞) (small : Tendsto (fun i => ∫⁻ y, D i y ∂μ i) atTop (𝓝 0))
    {δ : ℝ≥0∞} (hδ : 0 < δ) : ∀ᶠ i in atTop, ∃ x ∈ C, D i (e i x) < δ := by
  let a := ENNReal.ofReal (m / 2)
  have ha : 0 < a := ENNReal.ofReal_pos.mpr (half_pos pos)
  filter_upwards [mass.eventually (lt_mem_nhds (half_lt_self pos)),
    small.eventually (gt_mem_nhds (ENNReal.mul_pos hδ.ne' ha.ne'))] with i lower hi
  by_contra! fail
  have hm : a ≤ μ i (e i '' C) :=
    (ENNReal.ofReal_le_ofReal lower.le).trans ENNReal.ofReal_toReal_le
  have b : δ * μ i (e i '' C) ≤ ∫⁻ y, D i y ∂μ i := by
    calc
      _ = ∫⁻ _ in e i '' C, δ ∂μ i := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ y in e i '' C, D i y ∂μ i := by
        apply setLIntegral_mono' (hC.image (ce i)).isClosed.measurableSet
        rintro _ ⟨x,hx,rfl⟩
        exact fail x hx
      _ ≤ _ := setLIntegral_le_lintegral _ _
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hm hδ.le).trans b)) hi

/-- The points are chosen on every prescribed row in the chart. Both their
coordinates and their errors converge on that same sequence. -/
theorem RegularSliceComparison.exists_poles_with_vanishing_mean_error
    {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
    [IsManifold (𝓡 d) ∞ X] [T2Space X] {g : SmoothRiemannianMetric (𝓡 d) X} {p : X}
    {G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N} {ν : ℕ → Measure N} {mass : Set X → ℝ}
    (c : RegularSliceComparison g p G ν mass) (x : c.domain)
    (pos : ∀ C : Set c.domain, IsCompact C → C ∈ 𝓝 x → 0 < mass (Subtype.val '' C))
    (D : ℕ → N → ℝ≥0∞) (small : Tendsto (fun i => ∫⁻ z, D i z ∂ν (c.seq i)) atTop (𝓝 0)) :
    ∃ y : ℕ → c.domain, Tendsto y atTop (𝓝 x) ∧
      Tendsto (fun i => D i (c.embed i (y i))) atTop (𝓝 0) := by
  classical
  let : LocallyCompactSpace c.domain := ChartedSpace.locallyCompactSpace
    (EuclideanSpace ℝ (Fin d)) c.domain
  have : (𝓝 x).IsCountablyGenerated := by
    rw [← (chartAt (EuclideanSpace ℝ (Fin d)) x).symm_map_nhds_eq (mem_chart_source _ x)]
    infer_instance
  obtain ⟨U,hU,basis⟩ := (nhds_basis_opens x).exists_antitone_subbasis
  obtain ⟨δ,anti,posδ,lim⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one : (0 : ℝ≥0∞) < 1)
  let Gd (i k : ℕ) (y : c.domain) := y ∈ U k ∧ D i (c.embed i y) < δ k
  have eventuallyGood (k : ℕ) : ∀ᶠ i in atTop, ∃ y, Gd i k y := by
    obtain ⟨C,cpt,inner,sub⟩ := exists_compact_subset (hU k).2 (hU k).1
    have found := good_point_in_compact (fun i => ν (c.seq i)) c.embed
      (fun i => (c.localDiffeo i).contMDiff.continuous) cpt
      (pos C cpt (mem_interior_iff_mem_nhds.mp inner)) (c.compactMass C cpt) D small (posδ k).1
    filter_upwards [found] with i hi
    obtain ⟨y,hy,sm⟩ := hi
    exact ⟨y,sub hy,sm⟩
  let depth (i : ℕ) := Nat.findGreatest (fun k => ∃ y, Gd i k y) i
  let y (i : ℕ) := if h : ∃ z, Gd i (depth i) z then h.choose else x
  have tails (k : ℕ) : ∀ᶠ i in atTop, Gd i k (y i) := by
    filter_upwards [eventuallyGood k,eventually_ge_atTop k] with i hit le
    have high : k ≤ depth i := Nat.le_findGreatest le hit
    have good : ∃ z, Gd i (depth i) z :=
      Nat.findGreatest_spec (P := fun k => ∃ y, Gd i k y) le hit
    have z := good.choose_spec
    simp only [y,dite_eq_left good]
    exact ⟨basis.antitone high z.1,z.2.trans_le (anti.antitone high)⟩
  refine ⟨y,basis.tendsto_right_iff.mpr (fun k _ => (tails k).mono fun _ hi => hi.1), ?_⟩
  apply ENNReal.nhds_zero_basis.tendsto_right_iff.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := (lim.eventually (gt_mem_nhds hε)).exists
  exact (tails k).mono fun _ hi => hi.2.trans hk

end RicciFlow.VolumeDichotomy
