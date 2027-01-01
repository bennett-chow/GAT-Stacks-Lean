/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Comparison.BallCapture
import DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorphDistance
import DifferentialGeometry.Geometry.Metric.Distance.Finiteness

/-! # Full ambient distances from metric convergence on the complete translated tube -/
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Topology Manifold ContDiff ENNReal
namespace BryantBlueprint.SteadyTranslation

private theorem exists_one_lt_mul_lt {a b : ℝ} (hab : a < b) : ∃ L : ℝ, 1 < L ∧ L * a < b := by
  have hx : Tendsto (fun x : ℝ => x) (𝓝[>] (1 : ℝ)) (𝓝 1) := nhdsWithin_le_nhds
  have h : Tendsto (fun t : ℝ => t * a) (𝓝[>] 1) (𝓝 a) := by
    simpa only [one_mul] using hx.mul_const a
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (1 : ℝ), 1 < t := self_mem_nhdsWithin
  exact (hpos.and (h.eventually_lt_const hab)).exists

variable {E F H H' P M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P] [T2Space P] [PreconnectedSpace P]
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M] [T2Space M] [PreconnectedSpace M]

/-- Complete compact-ball control on the translated marked source forces the
distance measured in the actual ambient stage to converge. The lower inequality
uses capture of the ambient ball, allowing arbitrary competing paths in the stage. -/
theorem tendsto_translated_ambient_distance (g : SmoothRiemannianMetric I P)
    (G : ℕ → SmoothRiemannianMetric J M) (φ : ℕ → PartialDiffeomorph I J P M ∞)
    (hc : ∀ p R, IsCompact (riemannianClosedBallOf g p R))
    (hquad : ∀ K : Set P, IsCompact K → ∀ L : ℝ, 1 < L → ∀ᶠ n in atTop,
      K ⊆ (φ n).source ∧ ∀ z ∈ K, ∀ v : TangentSpace I z,
        let w := mfderiv I J (φ n) z v
        g.inner z v v ≤ L ^ 2 * (G n).inner (φ n z) w w ∧
          (G n).inner (φ n z) w w ≤ L ^ 2 * g.inner z v v) (p q : P) :
    Tendsto (fun n => (riemannianEDistOf (G n) (φ n p) (φ n q)).toReal) atTop
      (𝓝 (riemannianEDistOf g p q).toReal) := by
  let d := (riemannianEDistOf g p q).toReal
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have he : riemannianEDistOf g p q = ENNReal.ofReal d :=
    (ENNReal.ofReal_toReal (riemannianEDistOf_ne_top g p q)).symm
  apply tendsto_order.mpr
  constructor
  · intro a ha
    change a < d at ha
    by_cases hneg : a < 0
    · exact Eventually.of_forall fun _ => hneg.trans_le ENNReal.toReal_nonneg
    obtain ⟨r, har, hrd⟩ := exists_between ha
    obtain ⟨L, hL, hbound⟩ := exists_one_lt_mul_lt har
    have hr : 0 < r := lt_of_le_of_lt (le_of_not_gt hneg) har
    have hL₀ : 0 < L := zero_lt_one.trans hL
    let K := riemannianClosedBallOf g p r
    have hqc : q ∉ K := by
      change ¬ riemannianEDistOf g p q ≤ ENNReal.ofReal r
      rw [he, ENNReal.ofReal_le_ofReal_iff hr.le]
      exact not_le.mpr hrd
    filter_upwards [hquad K (hc p r) L hL, hquad ({q} : Set P) isCompact_singleton L hL]
      with n hn hq
    have hcap :=
      DifferentialGeometry.PartialDiffeomorph.ball_subset_image_closedBall_of_metric_lower
        g (G n) (φ n) p hr hL₀ (hc p r) hn.1 (fun x hx v => (hn.2 x hx v).1)
    have hnot : φ n q ∉ riemannianBallOf (G n) (φ n p) (r / L) := by
      intro hx
      obtain ⟨z, hz, hh⟩ := hcap hx
      have heq := (φ n).injOn (hn.1 hz) (hq.1 (mem_singleton q)) hh
      exact hqc (heq ▸ hz)
    change ¬ riemannianEDistOf (G n) (φ n p) (φ n q) < ENNReal.ofReal (r / L) at hnot
    have hne := riemannianEDistOf_ne_top (G n) (φ n p) (φ n q)
    have hle := ENNReal.toReal_mono hne (le_of_not_gt hnot)
    rw [ENNReal.toReal_ofReal (div_nonneg hr.le hL₀.le)] at hle
    exact ((lt_div_iff₀ hL₀).mpr (mul_comm a L ▸ hbound)).trans_le hle
  · intro b hb
    change d < b at hb
    obtain ⟨L, hL, hbound⟩ := exists_one_lt_mul_lt hb
    have hL₀ : 0 < L := zero_lt_one.trans hL
    let R := d + 1
    have hR : 0 < R := by dsimp [R]; linarith
    have hy : riemannianEDistOf g p q < ENNReal.ofReal R := by
      rw [he, ENNReal.ofReal_lt_ofReal_iff hR]
      exact lt_add_one d
    filter_upwards [hquad _ (hc p R) L hL] with n hn
    have h := edistOf_map_le_of_metric_upper_on_ball g (G n) (φ n) p q hR hL₀ hn.1
      (fun z hz v => (hn.2 z hz v).2) hy
    rw [he] at h
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top) h
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hL₀.le, ENNReal.toReal_ofReal hd] using
      hreal.trans_lt (by simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hL₀.le,
        ENNReal.toReal_ofReal hd] using hbound)

end BryantBlueprint.SteadyTranslation
