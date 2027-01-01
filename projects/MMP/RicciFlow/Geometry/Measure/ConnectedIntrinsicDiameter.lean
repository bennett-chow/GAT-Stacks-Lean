/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Geometry.Measure.IntrinsicFamilyPrecompactness
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Connected.Basic
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Diameter from connected distance levels and physical ball masses

Preconnectedness supplies integer distance levels. Their actual separated packing
bounds the diameter, without completeness or a geodesic assumption.
-/
noncomputable section
open Set Filter Manifold MeasureTheory GromovHausdorff
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Measure

/-- Actual lower ball masses on a preconnected metric space bound every distance
and its diameter by the same finite-mass packing constant. -/
theorem connected_diameter_of_ball_volume_lower {Y : Type*} [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [PreconnectedSpace Y]
    (ν : Measure Y) [IsFiniteMeasure ν] {c N : ℝ} (hc : 0 < c)
    (hlower : ∀ (y : Y) (r : ℝ), 0 < r → r ≤ 1 →
      ENNReal.ofReal (c * Real.rpow r N) ≤ ν (Metric.eball y (ENNReal.ofReal r))) :
    (∀ x z : Y, dist x z ≤ (ν univ).toReal / (c * Real.rpow (1/3 : ℝ) N) + 1) ∧
      Metric.diam (univ : Set Y) ≤ (ν univ).toReal / (c * Real.rpow (1/3 : ℝ) N) + 1 := by
  classical
  let a := c * Real.rpow (1/3 : ℝ) N
  have ha : 0 < a := mul_pos hc (Real.rpow_pos_of_pos (by norm_num) _)
  let C := (ν univ).toReal / a
  have hC : 0 ≤ C := div_nonneg ENNReal.toReal_nonneg ha.le
  have hdist (x z : Y) : dist x z ≤ C + 1 := by
    by_contra h
    have hlarge : C + 1 < dist x z := lt_of_not_ge h
    let n := Nat.ceil C
    have hn : (n : ℝ) < C + 1 := Nat.ceil_lt_add_one hC
    have hnC : C ≤ (n : ℝ) := Nat.le_ceil C
    have hlevel (i : Fin (n + 1)) : ∃ y : Y, dist x y = (i : ℕ) := by
      have hi : (i.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
      exact intermediate_value_univ x z (f := fun y => dist x y)
        (continuous_const.dist continuous_id)
        ⟨by simpa only [dist_self] using (Nat.cast_nonneg i.val : (0 : ℝ) ≤ i.val),
          hi.trans (hn.trans hlarge).le⟩
    choose f hf using hlevel
    have hinj : Function.Injective f := by
      intro i j hij
      have heq := congrArg (fun y => dist x y) hij
      rw [hf i, hf j] at heq
      apply Fin.ext
      exact_mod_cast heq
    have hsep (i j : Fin (n + 1)) (hij : i ≠ j) : 1 ≤ dist (f i) (f j) := by
      have hv : i.val ≠ j.val := fun heq => hij (Fin.ext heq)
      rcases lt_or_gt_of_ne hv with hlt | hlt
      · have hstep : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt hlt
        have htri := dist_triangle x (f i) (f j)
        rw [hf i, hf j] at htri
        linarith
      · have hstep : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast Nat.succ_le_of_lt hlt
        have htri := dist_triangle x (f j) (f i)
        rw [hf i, hf j, dist_comm (f j) (f i)] at htri
        linarith
    let F : Finset Y := Finset.univ.image f
    have hcard : F.card = n + 1 := by
      simp only [F, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hpack := (packing_of_ball_volume_lower ν hc hlower).1
      1 (by norm_num) le_rfl F (by
        intro y hy z hz hyz
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
        rw [edist_dist]
        exact ENNReal.ofReal_le_ofReal (hsep i j (fun hij => hyz (congrArg f hij))))
    rw [hcard, Nat.cast_add, Nat.cast_one] at hpack
    have hquot : (n : ℝ) + 1 ≤ C := (le_div_iff₀ ha).mpr hpack
    linarith
  exact ⟨hdist, Metric.diam_le_of_forall_dist_le (by positivity) (fun x _ z _ => hdist x z)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Preconnectedness of the original physical locus produces the uniform diameter,
so the same recurrence, volume and marking data yield native GH precompactness. -/
theorem intrinsic_connected_family_precompact (A : Set GHSpace)
    (g : GHSpace → SmoothRiemannianMetric I M) {S q V : ℝ}
    (hS : 0 < S) (hq : 1 < q) (hV : 0 ≤ V)
    (hmass : ∀ p ∈ A,
      (Integral.Measure.riemannianVolumeMeasure I M (g p)) univ ≤ ENNReal.ofReal V)
    (hrec : ∀ p ∈ A, ∀ (x : M) (r : ℝ), 0 < r → r ≤ 1 →
      Real.rpow ((Integral.Measure.riemannianVolumeMeasure I M (g p))
        {z | riemannianEDistOf (g p) x z < ENNReal.ofReal (r / 2)}).toReal (1 / q) ≤
        (5 * S / r ^ 2) * ((Integral.Measure.riemannianVolumeMeasure I M (g p))
          {z | riemannianEDistOf (g p) x z < ENNReal.ofReal r}).toReal)
    (ι : ∀ p : GHSpace, M → p.Rep)
    (hι : ∀ p ∈ A, Continuous (ι p)) (hdense : ∀ p ∈ A, DenseRange (ι p))
    (hdist : ∀ p ∈ A, ∀ x z : M, edist (ι p x) (ι p z) = riemannianEDistOf (g p) x z) :
    (let c := Real.rpow (5 * S) (-(q / (q - 1))) * Real.rpow 2 (-(2 * q / (q - 1) ^ 2))
     let N := 2 * q / (q - 1)
     (∀ p ∈ A, Metric.diam (univ : Set p.Rep) ≤ V / (c * Real.rpow (1/3 : ℝ) N) + 1)) ∧
    TotallyBounded A ∧ IsCompact (closure A) ∧
      ∀ x : ℕ → GHSpace, (∀ n, x n ∈ A) →
        ∃ p ∈ closure A, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (x ∘ k) atTop (𝓝 p) := by
  let c := Real.rpow (5 * S) (-(q / (q - 1))) * Real.rpow 2 (-(2 * q / (q - 1) ^ 2))
  let N := 2 * q / (q - 1)
  have hc : 0 < c := mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos (by norm_num) _)
  have ha : 0 < c * Real.rpow (1/3 : ℝ) N :=
    mul_pos hc (Real.rpow_pos_of_pos (by norm_num) _)
  have hdiam (p : GHSpace) (hp : p ∈ A) :
      Metric.diam (univ : Set p.Rep) ≤ V / (c * Real.rpow (1/3 : ℝ) N) + 1 := by
    let : MeasurableSpace p.Rep := borel p.Rep
    let : BorelSpace p.Rep := ⟨rfl⟩
    let : PreconnectedSpace p.Rep := (hdense p hp).preconnectedSpace (hι p hp)
    let μ := Integral.Measure.riemannianVolumeMeasure I M (g p)
    let : IsFiniteMeasure μ := ⟨(hmass p hp).trans_lt ENNReal.ofReal_lt_top⟩
    obtain ⟨hfinite, htotal, hlower⟩ := intrinsic_pushforward_ball_volume_lower (g p)
      hS hq (hrec p hp) (ι p) (hι p hp) (hdense p hp) (hdist p hp)
    let := hfinite
    have h := (connected_diameter_of_ball_volume_lower (μ.map (ι p)) hc hlower).2
    rw [htotal] at h
    have hm := div_le_div_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal hV (hmass p hp)) ha.le
    exact h.trans (by linarith)
  exact ⟨hdiam, intrinsic_family_precompact A g hS hq hV hmass hrec ι hι hdense hdist hdiam⟩

end DifferentialGeometry.Geometry.Measure
