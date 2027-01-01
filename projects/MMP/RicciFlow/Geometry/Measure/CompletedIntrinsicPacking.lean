/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Geometry.Measure.CompletedIntrinsicBallVolume
import DifferentialGeometry.Geometry.Comparison.Volume.Packing
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Quantitative physical packing and compact completed targets

Finite mass and a uniform ball lower bound produce finite nets. Completeness is
used only for the final compactness conclusion; distances may be infinite.
-/
noncomputable section
open Set Filter Manifold MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Measure

variable {Y : Type*} [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

private theorem packing_mul_le (ν : Measure Y) [IsFiniteMeasure ν] {c N r : ℝ}
    (hlower : ∀ (y : Y) (s : ℝ), 0 < s → s ≤ 1 →
      ENNReal.ofReal (c * Real.rpow s N) ≤ ν (Metric.eball y (ENNReal.ofReal s)))
    (hr : 0 < r) (hr1 : r ≤ 1) (F : Finset Y)
    (hsep : ∀ x ∈ F, ∀ z ∈ F, x ≠ z → ENNReal.ofReal r ≤ edist x z) :
    (F.card : ℝ) * (c * Real.rpow (r / 3) N) ≤ (ν univ).toReal := by
  have hdisj : Set.PairwiseDisjoint (↑F : Set Y)
      (fun y => Metric.eball y (ENNReal.ofReal (r / 3))) := by
    intro x hx z hz hne
    change Disjoint (Metric.eball x (ENNReal.ofReal (r / 3)))
      (Metric.eball z (ENNReal.ofReal (r / 3)))
    rw [Set.disjoint_left]
    intro y hyx hyz
    have hdist : edist x z < ENNReal.ofReal r := by
      calc
        edist x z ≤ edist x y + edist y z := edist_triangle _ _ _
        _ < ENNReal.ofReal (r / 3) + ENNReal.ofReal (r / 3) :=
          ENNReal.add_lt_add (by simpa [edist_comm] using hyx) hyz
        _ ≤ ENNReal.ofReal r := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
    exact (not_lt_of_ge (hsep x hx z hz hne)) hdist
  apply Riemannian.VolumeComparison.mul_lower_le_upper ν F
    (fun y => Metric.eball y (ENNReal.ofReal (r / 3))) univ
    (fun _ _ => Metric.isOpen_eball.measurableSet) hdisj (fun _ _ => subset_univ _)
    (measure_ne_top _ _)
  intro y _
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp
    (hlower y (r / 3) (by positivity) (by linarith))

private theorem finite_net (ν : Measure Y) [IsFiniteMeasure ν] {c N r : ℝ}
    (hc : 0 < c)
    (hlower : ∀ (y : Y) (s : ℝ), 0 < s → s ≤ 1 →
      ENNReal.ofReal (c * Real.rpow s N) ≤ ν (Metric.eball y (ENNReal.ofReal s)))
    (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ F : Finset Y, (∀ y : Y, ∃ z ∈ F, edist y z ≤ ENNReal.ofReal r) ∧
      (F.card : ℝ) * (c * Real.rpow (r / 3) N) ≤ (ν univ).toReal := by
  classical
  let K := c * Real.rpow (r / 3) N
  have hK : 0 < K := mul_pos hc (Real.rpow_pos_of_pos (by positivity) _)
  obtain ⟨n, hn⟩ := exists_nat_gt ((ν univ).toReal / K)
  have hcap : (ν univ).toReal < ((n + 1 : ℕ) : ℝ) * K := by
    have hn' := (div_lt_iff₀ hK).mp hn
    push_cast
    nlinarith
  have hcard (F : Finset Y)
      (hs : ∀ x ∈ F, ∀ z ∈ F, x ≠ z → ENNReal.ofReal r ≤ edist x z) :
      F.card ≤ n :=
    Riemannian.VolumeComparison.card_le_of_mul_lt hK
      (packing_mul_le ν hlower hr hr1 F hs) hcap
  let rr : NNReal := ⟨r, hr.le⟩
  have hrr : (rr : ℝ≥0∞) = ENNReal.ofReal r := by
    rw [ENNReal.ofReal_eq_coe_nnreal hr.le]
    rfl
  have henc (C : Set Y) (hs : Metric.IsSeparated rr C) : C.encard ≤ n := by
    by_contra! hnC
    have hsize : ((n + 1 : ℕ) : ℕ∞) ≤ C.encard := by
      simpa only [Nat.cast_add, Nat.cast_one] using ENat.natCast_add_one_le_iff.mpr hnC
    obtain ⟨T, hTC, hT⟩ := Set.exists_subset_encard_eq hsize
    have hTf := Set.finite_of_encard_eq_coe hT
    have hTC' : hTf.toFinset.card = n + 1 := by
      exact_mod_cast hTf.encard_eq_coe_toFinset_card.symm.trans hT
    have hle := hcard hTf.toFinset (fun x hx z hz hne => by
      rw [← hrr]
      exact (hs (hTC (hTf.mem_toFinset.mp hx)) (hTC (hTf.mem_toFinset.mp hz)) hne).le)
    omega
  have hpack : Metric.packingNumber rr (univ : Set Y) ≠ ⊤ := by
    apply ne_top_of_le_ne_top (ENat.natCast_ne_top n)
    simp only [Metric.packingNumber, iSup_le_iff]
    intro C _ hs
    exact henc C hs
  let C := Metric.maximalSeparatedSet rr (univ : Set Y)
  have hCf : C.Finite := Set.encard_ne_top_iff.mp (by
    dsimp [C]
    rwa [Metric.encard_maximalSeparatedSet hpack])
  refine ⟨hCf.toFinset, ?_, ?_⟩
  · intro y
    obtain ⟨z, hz, hyz⟩ := Metric.isCover_maximalSeparatedSet hpack (mem_univ y)
    exact ⟨z, hCf.mem_toFinset.mpr hz, hrr ▸ hyz⟩
  · apply packing_mul_le ν hlower hr hr1
    intro x hx z hz hne
    rw [← hrr]
    exact (Metric.isSeparated_maximalSeparatedSet
      (hCf.mem_toFinset.mp hx) (hCf.mem_toFinset.mp hz) hne).le

/-- A finite physical mass and a uniform positive ball bound produce quantitative
packing, finite closed-radius nets and total boundedness; completeness gives compactness. -/
theorem packing_of_ball_volume_lower (ν : Measure Y) [IsFiniteMeasure ν] {c N : ℝ}
    (hc : 0 < c)
    (hlower : ∀ (y : Y) (r : ℝ), 0 < r → r ≤ 1 →
      ENNReal.ofReal (c * Real.rpow r N) ≤ ν (Metric.eball y (ENNReal.ofReal r))) :
    (∀ (r : ℝ), 0 < r → r ≤ 1 → ∀ F : Finset Y,
      (∀ x ∈ F, ∀ z ∈ F, x ≠ z → ENNReal.ofReal r ≤ edist x z) →
      (F.card : ℝ) * (c * Real.rpow (r / 3) N) ≤ (ν univ).toReal) ∧
    (∀ (r : ℝ), 0 < r → r ≤ 1 → ∃ F : Finset Y,
      (∀ y : Y, ∃ z ∈ F, edist y z ≤ ENNReal.ofReal r) ∧
      (F.card : ℝ) * (c * Real.rpow (r / 3) N) ≤ (ν univ).toReal) ∧
    TotallyBounded (univ : Set Y) ∧ (CompleteSpace Y → CompactSpace Y) := by
  have hnets := fun r hr hr1 => finite_net ν hc hlower (r := r) hr hr1
  have htb : TotallyBounded (univ : Set Y) := by
    apply EMetric.totallyBounded_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, hδε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
    have hδr : 0 < (δ : ℝ) := by exact_mod_cast hδ
    let r : ℝ := min (δ : ℝ) 1
    have hr : 0 < r := lt_min hδr zero_lt_one
    obtain ⟨F, hF, _⟩ := hnets r hr (min_le_right _ _)
    refine ⟨↑F, F.finite_toSet, ?_⟩
    intro y _
    obtain ⟨z, hz, hyz⟩ := hF y
    refine mem_iUnion₂.mpr ⟨z, hz, ?_⟩
    exact hyz.trans_lt ((ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_lt (by
      simpa using hδε))
  refine ⟨fun _ hr hr1 F hs => packing_mul_le ν hlower hr hr1 F hs,
    hnets, htb, ?_⟩
  intro hcomplete
  let := hcomplete
  exact isCompact_univ_iff.mp (htb.isCompact_of_isClosed isClosed_univ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual dense intrinsic-isometric pushforward has quantitative finite nets
and is totally bounded; its complete target is compact. -/
theorem intrinsic_pushforward_packing (g : SmoothRiemannianMetric I M)
    [IsFiniteMeasure (Integral.Measure.riemannianVolumeMeasure I M g)] {S q : ℝ}
    (hS : 0 < S) (hq : 1 < q)
    (hrec : ∀ (p : M) (r : ℝ), 0 < r → r ≤ 1 →
      Real.rpow ((Integral.Measure.riemannianVolumeMeasure I M g)
        {z | riemannianEDistOf g p z < ENNReal.ofReal (r / 2)}).toReal (1 / q) ≤
        (5 * S / r ^ 2) * ((Integral.Measure.riemannianVolumeMeasure I M g)
          {z | riemannianEDistOf g p z < ENNReal.ofReal r}).toReal)
    (ι : M → Y) (hι : Continuous ι) (hdense : DenseRange ι)
    (hdist : ∀ x z : M, edist (ι x) (ι z) = riemannianEDistOf g x z) :
    let ν := Measure.map ι (Integral.Measure.riemannianVolumeMeasure I M g)
    let c := Real.rpow (5 * S) (-(q / (q - 1))) *
      Real.rpow 2 (-(2 * q / (q - 1) ^ 2))
    let N := 2 * q / (q - 1)
    (∀ (r : ℝ), 0 < r → r ≤ 1 → ∀ F : Finset Y,
      (∀ x ∈ F, ∀ z ∈ F, x ≠ z → ENNReal.ofReal r ≤ edist x z) →
      (F.card : ℝ) * (c * Real.rpow (r / 3) N) ≤ (ν univ).toReal) ∧
    (∀ (r : ℝ), 0 < r → r ≤ 1 → ∃ F : Finset Y,
      (∀ y : Y, ∃ z ∈ F, edist y z ≤ ENNReal.ofReal r) ∧
      (F.card : ℝ) * (c * Real.rpow (r / 3) N) ≤ (ν univ).toReal) ∧
    TotallyBounded (univ : Set Y) ∧ (CompleteSpace Y → CompactSpace Y) := by
  obtain ⟨hfinite, _, hlower⟩ := intrinsic_pushforward_ball_volume_lower g hS hq hrec
    ι hι hdense hdist
  let := hfinite
  exact packing_of_ball_volume_lower _
    (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by norm_num) _))
    hlower

end DifferentialGeometry.Geometry.Measure
