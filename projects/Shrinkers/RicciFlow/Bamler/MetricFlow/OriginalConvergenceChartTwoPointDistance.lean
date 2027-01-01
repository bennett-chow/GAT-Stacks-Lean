/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChartLocalDistance
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity
/-! # Uniform two-point distances in actual convergence charts
A fixed compact reference ball controls both endpoints, uniformly in a closed time
window and all sufficiently late stages. A fixed coordinate chart then gives a
finite coordinate constant on the same neighborhood and stage tail.
-/
set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry RicciFlow.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Metric
open scoped Bundle ENNReal NNReal Topology Manifold ContDiff
universe u v
namespace Bamler.MetricFlow.SmoothConvergence
variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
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

/-- One fixed open neighborhood has uniform actual stage two-point distance bounds,
against both the fixed intrinsic metric and the same fixed coordinates. -/
theorem ConvergenceChart.exists_local_eventually_twoPoint_edist_le
    (K : ConvergenceChart P C J) {t₀ : ℝ}
    (ht₀ : t₀ ∈ interior K.lim.times) (p : K.lim.Carrier) :
    ∃ U : Set K.lim.Carrier, IsOpen U ∧ p ∈ U ∧
      U ⊆ (extChartAt (𝓡 K.lim.dim) p).source ∧
      ∃ L : ℝ≥0, 0 < L ∧
        ∃ δ : ℝ, 0 < δ ∧ Icc (t₀ - δ) (t₀ + δ) ⊆ interior K.lim.times ∧
          ∀ᶠ k in atTop,
            ∃ hw : Icc (t₀ - δ) (t₀ + δ) ⊆ (K.chart k).openTimes,
              ∀ (t : Icc (t₀ - δ) (t₀ + δ)) (x : K.lim.Carrier), x ∈ U →
                ∀ (y : K.lim.Carrier), y ∈ U →
                  edist ((K.chart k).slice ⟨t, (hw t.2).1⟩ (K.toCarrier k x))
                    ((K.chart k).slice ⟨t, (hw t.2).1⟩ (K.toCarrier k y)) ≤
                      ENNReal.ofReal 2 * riemannianEDistOf (K.lim.metric t₀) x y ∧
                  edist ((K.chart k).slice ⟨t, (hw t.2).1⟩ (K.toCarrier k x))
                    ((K.chart k).slice ⟨t, (hw t.2).1⟩ (K.toCarrier k y)) ≤
                      L * edist (extChartAt (𝓡 K.lim.dim) p x)
                        (extChartAt (𝓡 K.lim.dim) p y) := by
  let : Nonempty K.lim.Carrier := ⟨p⟩
  let g₀ := K.lim.metric t₀
  let _ : Bundle.RiemannianBundle (fun x : K.lim.Carrier => TangentSpace (𝓡 K.lim.dim) x) :=
    ⟨g₀.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin K.lim.dim))
      (fun x : K.lim.Carrier => TangentSpace (𝓡 K.lim.dim) x) :=
    ⟨g₀.inner, g₀.contMDiff.continuous, fun _ _ _ => rfl⟩
  obtain ⟨C₀, hC₀, ε, hε, hcoords⟩ :=
    DifferentialGeometry.Geometry.Riemannian.chart_symm_edist_le (I := 𝓡 K.lim.dim) p
  obtain ⟨R, hR, hB, _⟩ :=
    exists_pos_isCompact_riemannianClosedBallOf_subset_of_mem_nhds g₀ p univ_mem
  have hcoordN : (extChartAt (𝓡 K.lim.dim) p) ⁻¹'
      Metric.ball (extChartAt (𝓡 K.lim.dim) p p) ε ∈ 𝓝 p :=
    (continuousAt_extChartAt p).preimage_mem_nhds (Metric.ball_mem_nhds _ hε)
  have hUN : interior (riemannianClosedBallOf g₀ p (R / 4)) ∩
      (extChartAt (𝓡 K.lim.dim) p).source ∩
      ((extChartAt (𝓡 K.lim.dim) p) ⁻¹'
        Metric.ball (extChartAt (𝓡 K.lim.dim) p p) ε) ∈ 𝓝 p :=
    inter_mem (inter_mem
      (isOpen_interior.mem_nhds (mem_interior_riemannianClosedBallOf g₀ p
        (by positivity : 0 < R / 4))) (extChartAt_source_mem_nhds p)) hcoordN
  obtain ⟨U, hUsub, hU, hpU⟩ := mem_nhds_iff.mp hUN
  have hUball : U ⊆ riemannianClosedBallOf g₀ p (R / 4) :=
    fun x hx => interior_subset (hUsub hx).1.1
  have hUsource : U ⊆ (extChartAt (𝓡 K.lim.dim) p).source :=
    fun x hx => (hUsub hx).1.2
  have hUcoords (x : K.lim.Carrier) (hx : x ∈ U) (y : K.lim.Carrier) (hy : y ∈ U) :
      riemannianEDistOf g₀ x y ≤
        C₀ * edist (extChartAt (𝓡 K.lim.dim) p x) (extChartAt (𝓡 K.lim.dim) p y) := by
    have hh := hcoords _ ⟨(hUsub hx).2,
      extChartAt_target_subset_range p ((extChartAt (𝓡 K.lim.dim) p).map_source (hUsource hx))⟩
      _ ⟨(hUsub hy).2,
      extChartAt_target_subset_range p ((extChartAt (𝓡 K.lim.dim) p).map_source (hUsource hy))⟩
    change riemannianEDistOf g₀ _ _ ≤ _ at hh
    simpa only [(extChartAt (𝓡 K.lim.dim) p).left_inv (hUsource hx),
      (extChartAt (𝓡 K.lim.dim) p).left_inv (hUsource hy)] using hh
  obtain ⟨δ, hδ, hwindow, htime⟩ := local_time_comparison K ht₀ p hB
  refine ⟨U, hU, hpU, hUsource, 2 * C₀, mul_pos (by norm_num) hC₀,
    δ, hδ, hwindow, ?_⟩
  filter_upwards [K.metric_tendsto _ hB (t₀ - δ) (t₀ + δ)
    (fun t ht => interior_subset (hwindow ht)) 0 (1 / 2) (by norm_num),
    K.eventually_embedding] with k hclose hemb
  have hw : Icc (t₀ - δ) (t₀ + δ) ⊆ (K.chart k).openTimes := by
    intro t ht
    have hlim := hwindow ht
    exact ⟨hemb.1 (interior_subset hlim), mem_nhdsWithin_of_mem_nhds
      (mem_of_superset (mem_interior_iff_mem_nhds.mp hlim) hemb.1)⟩
  refine ⟨hw, ?_⟩
  intro t x hx y hy
  obtain ⟨hdiff, hclose⟩ := hclose
  let Φ := partialDiffeomorphOfInjOnOpen (K.toCarrier k) isOpen_univ
    (hdiff.isLocalDiffeomorphOn _) hemb.2.1.injOn
  have hup : ∀ z ∈ riemannianClosedBallOf (K.lim.metric t₀) p R,
      ∀ v : TangentSpace (𝓡 K.lim.dim) z,
        ((K.chart k).metric t).inner (K.toCarrier k z)
          (mfderiv (𝓡 K.lim.dim) (𝓡 (K.chart k).dim) (K.toCarrier k) z v)
          (mfderiv (𝓡 K.lim.dim) (𝓡 (K.chart k).dim) (K.toCarrier k) z v) ≤
            2 ^ 2 * (K.lim.metric t₀).inner z v v := by
    intro z hz v
    have hh := (inner_comparison_of_metricDerivNormSupOn_lt hB (by norm_num : (1 : ℝ) < 2)
      (lt_of_lt_of_le (hclose (t : ℝ) t.2) (by norm_num)) hz v).2
    rw [localPullMetric_inner] at hh
    simpa only [pow_two, mul_assoc] using hh.trans
      (mul_le_mul_of_nonneg_left (htime t z hz v) (by norm_num : (0 : ℝ) ≤ 2))
  have hd := PDE.RicciFlow.Perelman.KappaSolutions.edistOf_map_le_of_metric_upper_on_buffered_ball
    (K.lim.metric t₀) ((K.chart k).metric (t : ℝ)) Φ p x y
    (R := R) (r := R / 4) (L := 2) (by positivity) (by linarith) (by norm_num)
    (fun _ _ => mem_univ _) hup (hUball hx) (hUball hy)
  have hamb := ((K.chart k).edist_slice_le_riemannianEDistOf ⟨(t : ℝ), (hw t.2).1⟩
    (K.toCarrier k x) (K.toCarrier k y)).trans hd
  refine ⟨hamb, ?_⟩
  calc
    _ ≤ ENNReal.ofReal 2 * riemannianEDistOf g₀ x y := hamb
    _ ≤ ENNReal.ofReal 2 *
        (C₀ * edist (extChartAt (𝓡 K.lim.dim) p x) (extChartAt (𝓡 K.lim.dim) p y)) :=
      mul_le_mul' le_rfl (hUcoords x hx y hy)
    _ = ((2 * C₀ : ℝ≥0) : ℝ≥0∞) *
        edist (extChartAt (𝓡 K.lim.dim) p x) (extChartAt (𝓡 K.lim.dim) p y) := by
      simp only [ENNReal.coe_mul, ENNReal.coe_ofNat, ENNReal.ofReal_ofNat, mul_assoc]
end Bamler.MetricFlow.SmoothConvergence
