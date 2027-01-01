/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChartLocalIdentificationGeneric
import RicciFlow.Bamler.MetricFlow.RegularSliceDistance
import RicciFlow.Bamler.MetricFlow.ConvergenceChartSubseq
/-! # Local distance control in convergence charts
Actual smooth convergence supplies a fixed reference metric bound on a spatial ball,
uniform over all sufficiently late stages and a closed time window. This is a local
geometric input for III's curvature-radius extension; no radius extension is assumed.
-/
set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry RicciFlow.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Metric
open scoped ENNReal Topology Manifold ContDiff
universe u v
namespace Bamler.MetricFlow.SmoothConvergence
variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}
private theorem local_time_comparison
    (K : ConvergenceChart P C J) {t₀ : ℝ} (ht₀ : t₀ ∈ interior K.lim.times)
    (p : K.lim.Carrier) {R : ℝ}
    (hB : IsCompact (riemannianClosedBallOf (K.lim.metric t₀) p R)) :
    ∃ δ : ℝ, 0 < δ ∧ Icc (t₀ - δ) (t₀ + δ) ⊆ interior K.lim.times ∧
      ∀ (t : Icc (t₀ - δ) (t₀ + δ)),
        ∀ z ∈ riemannianClosedBallOf (K.lim.metric t₀) p R,
          ∀ v : TangentSpace (𝓡 K.lim.dim) z,
            (K.lim.metric t).inner z v v ≤ 2 * (K.lim.metric t₀).inner z v v := by
  have hcmp := K.lim.isRicciFlowOn.eventually_inner_comparison ht₀ hB
    (by norm_num : (1 : ℝ) < 2)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (isOpen_interior.mem_nhds ht₀) hcmp)
  have hwindow : Icc (t₀ - δ / 2) (t₀ + δ / 2) ⊆ interior K.lim.times := by
    intro t ht
    apply (hδsub ?_).1
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have htime (t : Icc (t₀ - δ / 2) (t₀ + δ / 2)) :
      ∀ z ∈ riemannianClosedBallOf (K.lim.metric t₀) p R,
        ∀ v : TangentSpace (𝓡 K.lim.dim) z,
          (K.lim.metric t).inner z v v ≤ 2 * (K.lim.metric t₀).inner z v v := by
    have hmem : (t : ℝ) ∈ Metric.ball t₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [t.2.1, t.2.2]
    exact fun z hz v => ((hδsub hmem).2 z hz v).2
  exact ⟨δ / 2, half_pos hδ, hwindow, htime⟩

/-- Near each interior chart point, the same fixed reference metric controls all late
stage slice distances, uniformly over a closed time window and a spatial ball. -/
theorem ConvergenceChart.exists_local_eventually_edist_le
    (K : ConvergenceChart P C J) {t₀ : ℝ} (ht₀ : t₀ ∈ interior K.lim.times)
    (p : K.lim.Carrier) :
    ∃ R : ℝ, 0 < R ∧ IsCompact (riemannianClosedBallOf (K.lim.metric t₀) p R) ∧
      ∃ δ : ℝ, 0 < δ ∧ Icc (t₀ - δ) (t₀ + δ) ⊆ interior K.lim.times ∧
        ∀ᶠ k in atTop,
          ∃ hw : Icc (t₀ - δ) (t₀ + δ) ⊆ (K.chart k).openTimes,
            ∀ (t : Icc (t₀ - δ) (t₀ + δ)) (q : K.lim.Carrier),
              riemannianEDistOf (K.lim.metric t₀) p q < ENNReal.ofReal R →
              edist ((K.chart k).slice ⟨t, (hw t.2).1⟩ (K.toCarrier k p))
                ((K.chart k).slice ⟨t, (hw t.2).1⟩ (K.toCarrier k q)) ≤
                ENNReal.ofReal 2 * riemannianEDistOf (K.lim.metric t₀) p q := by
  let : Nonempty K.lim.Carrier := ⟨p⟩
  obtain ⟨R, hR, hB, _⟩ :=
    exists_pos_isCompact_riemannianClosedBallOf_subset_of_mem_nhds
      (K.lim.metric t₀) p univ_mem
  obtain ⟨δ, hδ, hwindow, htime⟩ := local_time_comparison K ht₀ p hB
  refine ⟨R, hR, hB, δ, hδ, hwindow, ?_⟩
  filter_upwards [K.metric_tendsto _ hB (t₀ - δ) (t₀ + δ)
    (fun t ht => interior_subset (hwindow ht)) 0 (1 / 2) (by norm_num),
    K.eventually_embedding] with k hclose hemb
  have hw : Icc (t₀ - δ) (t₀ + δ) ⊆ (K.chart k).openTimes := by
    as_aux_lemma =>
      intro t ht
      have hlim := hwindow ht
      exact ⟨hemb.1 (interior_subset hlim), mem_nhdsWithin_of_mem_nhds
        (mem_of_superset (mem_interior_iff_mem_nhds.mp hlim) hemb.1)⟩
  refine ⟨hw, ?_⟩
  intro t q hq
  obtain ⟨hdiff, hclose⟩ := hclose
  let Φ := partialDiffeomorphOfInjOnOpen (K.toCarrier k) isOpen_univ
    (hdiff.isLocalDiffeomorphOn _) hemb.2.1.injOn
  have hup : ∀ z ∈ riemannianClosedBallOf (K.lim.metric t₀) p R,
      ∀ v : TangentSpace (𝓡 K.lim.dim) z,
        ((K.chart k).metric t).inner (K.toCarrier k z)
          (mfderiv (𝓡 K.lim.dim) (𝓡 (K.chart k).dim) (K.toCarrier k) z v)
          (mfderiv (𝓡 K.lim.dim) (𝓡 (K.chart k).dim) (K.toCarrier k) z v) ≤
            2 ^ 2 * (K.lim.metric t₀).inner z v v := by
    as_aux_lemma =>
      intro z hz v
      have hh := (inner_comparison_of_metricDerivNormSupOn_lt hB (by norm_num : (1 : ℝ) < 2)
        (lt_of_lt_of_le (hclose (t : ℝ) t.2) (by norm_num)) hz v).2
      rw [localPullMetric_inner] at hh
      simpa only [pow_two, mul_assoc] using hh.trans
        (mul_le_mul_of_nonneg_left (htime t z hz v) (by norm_num : (0 : ℝ) ≤ 2))
  have hd := PDE.RicciFlow.Perelman.KappaSolutions.edistOf_map_le_of_metric_upper_on_ball
    (K.lim.metric t₀) ((K.chart k).metric (t : ℝ)) Φ p q (R := R) (L := 2)
    hR (by norm_num) (fun _ _ => mem_univ _) hup hq
  exact ((K.chart k).edist_slice_le_riemannianEDistOf ⟨(t : ℝ), (hw t.2).1⟩
    (K.toCarrier k p) (K.toCarrier k q)).trans hd
end Bamler.MetricFlow.SmoothConvergence
