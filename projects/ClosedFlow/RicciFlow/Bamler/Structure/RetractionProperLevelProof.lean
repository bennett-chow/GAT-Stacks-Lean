/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitFiberTubeChildren
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall
import DifferentialGeometry.Geometry.Comparison.DistanceHessianLocal

/-! # Proof of child 7a-3(ii-b), a retract with uniformly compact balls is proper

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7142
("complete"; Hopf–Rinow for the fiber `Σ⁰∞`).

The frozen `RetractionProperLevelStatement` (`CentredLimitFiberTubeChildren.lean`) is proved by
`retractionProperLevel_proved`, with no open children:

* `exists_point_on_nearMinimizer_edistOf`: along a near-minimizing `C¹` curve from `x₀` to `x`,
  the intermediate value theorem gives `w` with `d(x₀, w) = r` and
  `d(w, x) + r < d(x₀, x) + ε` (length additivity, Mathlib `pathELength_add`);
* the induction of the frozen docstring: with `K_s = F ∩ B̄(x₀, s)` and steps `δ/3`, a finite
  `δ/3`-net of the compact `K_s` and the retraction place `K_{s+δ/3}` in finitely many compact
  `closure B(yᵢ, δ)`.

No σ-compactness or completeness of `M` is used; the binders are those of the frozen statement.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace RicciFlow.Bamler.Structure

open Bundle in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- **A point at distance `r` on a near-minimizing curve.** On a Riemannian manifold, if
`r < d(x₀, x) < ∞` and `ε > 0`, some `w` has `d(x₀, w) = r` and `d(w, x) + r < d(x₀, x) + ε`. -/
theorem exists_point_on_nearMinimizer_edistOf {d : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric (𝓡 d) M) (x₀ x : M) {r ε : ℝ} (hε : 0 < ε)
    (hrx : ENNReal.ofReal r < riemannianEDistOf g x₀ x) (hfin : riemannianEDistOf g x₀ x < ⊤) :
    ∃ w : M, riemannianEDistOf g x₀ w = ENNReal.ofReal r ∧
      riemannianEDistOf g w x + ENNReal.ofReal r <
        riemannianEDistOf g x₀ x + ENNReal.ofReal ε := by
  have hlt : riemannianEDistOf g x₀ x < riemannianEDistOf g x₀ x + ENNReal.ofReal ε :=
    ENNReal.lt_add_right hfin.ne (ENNReal.ofReal_pos.2 hε).ne'
  obtain ⟨γ, h0, h1, hγ, hL⟩ := exists_lt_of_edistOf_lt g hlt
  have hf : ContinuousOn (fun t => riemannianEDistOf g x₀ (γ t)) (Icc 0 1) :=
    (Geometry.Riemannian.continuous_riemannianEDist g x₀).comp_continuousOn hγ.continuousOn
  have hmem : ENNReal.ofReal r ∈
      Icc ((fun t => riemannianEDistOf g x₀ (γ t)) 0)
        ((fun t => riemannianEDistOf g x₀ (γ t)) 1) := by
    simp only [h0, h1, riemannianEDistOf_self]
    exact ⟨bot_le, hrx.le⟩
  obtain ⟨t, ht, hwt⟩ := intermediate_value_Icc zero_le_one hf hmem
  refine ⟨γ t, hwt, ?_⟩
  have hfirst : riemannianEDistOf g x₀ (γ t) ≤ metricPathELength g γ 0 t := by
    rw [← h0]
    exact edistOf_le_metricPathELength g ht.1 (hγ.mono (Icc_subset_Icc le_rfl ht.2))
  have hsecond : riemannianEDistOf g (γ t) x ≤ metricPathELength g γ t 1 := by
    rw [← h1]
    exact edistOf_le_metricPathELength g ht.2 (hγ.mono (Icc_subset_Icc ht.1 le_rfl))
  have hadd : metricPathELength g γ 0 t + metricPathELength g γ t 1 =
      metricPathELength g γ 0 1 := by
    let _ : Bundle.RiemannianBundle (fun z : M => TangentSpace (𝓡 d) z) := ⟨g.toRiemannianMetric⟩
    exact Manifold.pathELength_add ht.1 ht.2
  calc riemannianEDistOf g (γ t) x + ENNReal.ofReal r
      ≤ metricPathELength g γ t 1 + metricPathELength g γ 0 t := by
        rw [← hwt]
        exact add_le_add hsecond hfirst
    _ = metricPathELength g γ 0 1 := by rw [add_comm, hadd]
    _ < _ := hL

/-- **Child 7a-3(ii-b), proved: a retract with uniformly compact balls is proper.** Induction in
steps `δ/3` on `K_s = F ∩ B̄(x₀, s)`. -/
theorem retractionProperLevel_proved : RetractionProperLevelStatement.{u} := by
  intro d M _ _ _ _ g F hF π hπF hπfix hπlip δ hδ hball x₀ hx₀ r
  have hδ3 : 0 < δ / 3 := by positivity
  have hopen : ∀ (y : M) (s : ℝ), IsOpen (riemannianBallOf g y s) := fun y _ =>
    isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist g y) continuous_const
  have hclosed : ∀ s : ℝ, IsClosed (F ∩ riemannianClosedBallOf g x₀ s) := fun s =>
    hF.inter (Geometry.Metric.isClosed_riemannianClosedBallOf g x₀ s)
  have hstep : ∀ s : ℝ, 0 ≤ s → IsCompact (F ∩ riemannianClosedBallOf g x₀ s) →
      IsCompact (F ∩ riemannianClosedBallOf g x₀ (s + δ / 3)) := by
    intro s hs hK
    obtain ⟨t, htK, htfin, htcov⟩ := hK.elim_finite_subcover_image
      (b := F ∩ riemannianClosedBallOf g x₀ s) (c := fun y => riemannianBallOf g y (δ / 3))
      (fun y _ => hopen y _)
      (fun y hy => mem_biUnion hy (by
        change riemannianEDistOf g y y < ENNReal.ofReal (δ / 3)
        rw [riemannianEDistOf_self]
        exact ENNReal.ofReal_pos.2 hδ3))
    have hcpt : IsCompact (⋃ y ∈ t, closure (riemannianBallOf g y δ)) :=
      htfin.isCompact_biUnion fun y hy => hball y (htK hy).1
    refine hcpt.of_isClosed_subset (hclosed _) ?_
    rintro z ⟨hzF, hz⟩
    change riemannianEDistOf g x₀ z ≤ ENNReal.ofReal (s + δ / 3) at hz
    suffices h : ∃ y ∈ t, riemannianEDistOf g y z < ENNReal.ofReal δ by
      obtain ⟨y, hy, hyz⟩ := h
      exact mem_biUnion hy (subset_closure hyz)
    by_cases hzs : riemannianEDistOf g x₀ z ≤ ENNReal.ofReal s
    · obtain ⟨y, hy, hyz⟩ := mem_iUnion₂.1 (htcov ⟨hzF, hzs⟩)
      change riemannianEDistOf g y z < ENNReal.ofReal (δ / 3) at hyz
      exact ⟨y, hy, lt_of_lt_of_le hyz (ENNReal.ofReal_le_ofReal (by linarith))⟩
    · rw [not_le] at hzs
      have hfin : riemannianEDistOf g x₀ z < ⊤ := lt_of_le_of_lt hz ENNReal.ofReal_lt_top
      obtain ⟨w, hw, hwz⟩ := exists_point_on_nearMinimizer_edistOf g x₀ z hδ3 hzs hfin
      have hwz' : riemannianEDistOf g w z < ENNReal.ofReal (2 * δ / 3) := by
        have h1 : riemannianEDistOf g w z + ENNReal.ofReal s <
            ENNReal.ofReal (2 * δ / 3) + ENNReal.ofReal s := by
          calc _ < riemannianEDistOf g x₀ z + ENNReal.ofReal (δ / 3) := hwz
            _ ≤ ENNReal.ofReal (s + δ / 3) + ENNReal.ofReal (δ / 3) := by gcongr
            _ = ENNReal.ofReal (2 * δ / 3) + ENNReal.ofReal s := by
              rw [← ENNReal.ofReal_add (by linarith) hδ3.le,
                ← ENNReal.ofReal_add (by linarith) hs]
              congr 1
              ring
        exact (ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top).1 h1
      have hπw : π w ∈ F ∩ riemannianClosedBallOf g x₀ s := by
        refine ⟨hπF w, ?_⟩
        change riemannianEDistOf g x₀ (π w) ≤ ENNReal.ofReal s
        calc riemannianEDistOf g x₀ (π w) = riemannianEDistOf g (π x₀) (π w) := by
              rw [hπfix x₀ hx₀]
          _ ≤ riemannianEDistOf g x₀ w := hπlip x₀ w
          _ = _ := hw
      obtain ⟨y, hy, hyw⟩ := mem_iUnion₂.1 (htcov hπw)
      change riemannianEDistOf g y (π w) < ENNReal.ofReal (δ / 3) at hyw
      have hπwz : riemannianEDistOf g (π w) z ≤ riemannianEDistOf g w z := by
        calc riemannianEDistOf g (π w) z = riemannianEDistOf g (π w) (π z) := by
              rw [hπfix z hzF]
          _ ≤ riemannianEDistOf g w z := hπlip w z
      refine ⟨y, hy, ?_⟩
      calc riemannianEDistOf g y z
          ≤ riemannianEDistOf g y (π w) + riemannianEDistOf g (π w) z :=
            riemannianEDistOf_triangle g y (π w) z
        _ < ENNReal.ofReal (δ / 3) + ENNReal.ofReal (2 * δ / 3) :=
            ENNReal.add_lt_add hyw (lt_of_le_of_lt hπwz hwz')
        _ = ENNReal.ofReal δ := by
            rw [← ENNReal.ofReal_add hδ3.le (by linarith)]
            congr 1
            ring
  have hall : ∀ n : ℕ,
      IsCompact (F ∩ riemannianClosedBallOf g x₀ (((n + 1 : ℕ) : ℝ) * (δ / 3))) := by
    intro n
    induction n with
    | zero =>
      refine (hball x₀ hx₀).of_isClosed_subset (hclosed _) ?_
      rintro z ⟨-, hz⟩
      change riemannianEDistOf g x₀ z ≤ _ at hz
      refine subset_closure (lt_of_le_of_lt hz ((ENNReal.ofReal_lt_ofReal_iff hδ).2 ?_))
      push_cast
      linarith
    | succ n ih =>
      have heq : (((n + 1 + 1 : ℕ) : ℝ)) * (δ / 3) = ((n + 1 : ℕ) : ℝ) * (δ / 3) + δ / 3 := by
        push_cast
        ring
      rw [heq]
      exact hstep _ (by positivity) ih
  obtain ⟨n, hn⟩ := exists_nat_gt (r / (δ / 3))
  have hrn : r < n * (δ / 3) := by rwa [div_lt_iff₀ hδ3] at hn
  have hcl : closure (riemannianBallOf g x₀ r) ⊆ riemannianClosedBallOf g x₀ r :=
    closure_minimal (fun z hz => show riemannianEDistOf g x₀ z ≤ _ from le_of_lt hz)
      (Geometry.Metric.isClosed_riemannianClosedBallOf g x₀ r)
  refine (hall n).of_isClosed_subset (hF.inter isClosed_closure) ?_
  rintro z ⟨hzF, hz⟩
  refine ⟨hzF, riemannianClosedBallOf_mono g x₀ ?_ (hcl hz)⟩
  push_cast
  linarith

end RicciFlow.Bamler.Structure
