/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.SmoothTensorDerivativeComparison
import RicciFlow.Geometry.Manifold.SmoothTensorCovariantSeminorms
import RicciFlow.Geometry.Manifold.CompactChartCover
import RicciFlow.Geometry.Manifold.SmoothTensorCanonicalFrame
import RicciFlow.Geometry.Manifold.SmoothTensorSeminorms
import RicciFlow.Geometry.Manifold.SmoothTensorChartComparison

/-!
# Global covariant bounds from finitely many compact chart seminorms

On a compact smooth manifold, every intrinsic finite-order tensor covariant
seminorm is bounded by a constant times a finite maximum of genuine compact
chart derivative seminorms. Every selected derivative order is at most the
original order. The chart restrictions and constant are independent of the
tensor field, and the construction also covers the empty manifold. Conversely,
every component seminorm in any smooth chart and frame is bounded by an
intrinsic seminorm of the same order.
-/

noncomputable section
open Set Topology TopologicalSpace ChartedSpace IsManifold
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff BigOperators

namespace SmoothTensorTopology
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]

/-- A global covariant seminorm is controlled by finitely many compact chart seminorms
of no greater order. All restrictions and the positive constant precede the tensor field. -/
theorem exists_covariantSeminorm_le_finset_sup_chartSeminorm
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (m : ℕ) :
    ∃ s : Finset ((c : ChartFrame E M) ×
      (_ : Fin (Module.finrank ℝ (Tensor0SModel 2 ℝ E))) ×
      (_ : ℕ) × Compacts c.chart.val.target),
      (∀ i ∈ s, i.2.2.1 ≤ m) ∧ ∃ C : ℝ, 0 < C ∧
      ∀ A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M),
        covariantSeminorm g ⊤ m A ≤ C * (s.sup seminormFamily) A := by
  classical
  obtain ⟨S, K, hK, hcover⟩ := exists_finite_compact_chart_cover (H := E) (M := M)
  let b : M → ChartFrame E M := canonicalChartFrame
  let φ (p : M) : K p → (chartAt E p).target := fun y => ⟨y, (hK p).2 y.prop⟩
  have hφ (p : M) : Continuous (φ p) := continuous_subtype_val.subtype_mk _
  let K' (p : M) : Compacts (chartAt E p).target := by
    let : CompactSpace (K p) := isCompact_iff_compactSpace.mp (hK p).1
    exact ⟨Set.range (φ p), isCompact_range (hφ p)⟩
  have htarget (p : M) : (extChartAt 𝓘(ℝ, E) p).target = (chartAt E p).target := by
    simp
  have hlocal (p : M) (r : ℕ) :=
    SmoothTensorCovariantDerivatives.exists_covariant_chart_derivative_bounds g p
      (hK p).1 (by simpa only [htarget] using (hK p).2) r
  choose C hC hbound using hlocal
  let s : Finset ((c : ChartFrame E M) ×
      (_ : Fin (Module.finrank ℝ (Tensor0SModel 2 ℝ E))) ×
      (_ : ℕ) × Compacts c.chart.val.target) :=
    S.biUnion fun p => (Finset.range (m + 1)).biUnion fun j =>
      Finset.univ.image fun i => ⟨b p, i, j, K' p⟩
  let D : ℝ := 1 + ∑ p ∈ S, ∑ j ∈ Finset.range (m + 1), C p j
  have hD : 0 < D := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun j _ => (hC p j).le)
  have hCD (p : M) (hp : p ∈ S) (r : ℕ) (hr : r ≤ m) : C p r ≤ D := by
    have h₁ := Finset.single_le_sum (fun j _ => (hC p j).le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
    have h₂ := Finset.single_le_sum (f := fun p => ∑ j ∈ Finset.range (m + 1), C p j)
      (fun p _ => Finset.sum_nonneg fun j _ => (hC p j).le) hp
    dsimp [D]
    linarith
  have hmem (p : M) (hp : p ∈ S) (j : ℕ) (hj : j ≤ m)
      (i : Fin (Module.finrank ℝ (Tensor0SModel 2 ℝ E))) :
      (⟨b p, i, j, K' p⟩ : (c : ChartFrame E M) ×
        (_ : Fin (Module.finrank ℝ (Tensor0SModel 2 ℝ E))) ×
        (_ : ℕ) × Compacts c.chart.val.target) ∈ s :=
    Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj),
        Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩⟩
  refine ⟨s, ?_, D * (m + 1), mul_pos hD (by positivity), fun A => ?_⟩
  · intro i hi
    obtain ⟨p, _, hi⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨j, hj, hi⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hi
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  · let N := (s.sup seminormFamily) A
    have hN : 0 ≤ N := apply_nonneg _ _
    apply covariantSeminorm_le g ⊤ m A (by positivity)
    intro r hr x _
    obtain ⟨p, hp, hxsource, hxK⟩ := hcover x
    have hpoint (j : ℕ) (hj : j ≤ m) :
        ‖fun a : Fin 2 → CoordinateIdx (𝕜 := ℝ) E =>
          iteratedFDerivWithin ℝ j
            (fun z => SmoothTensorCovariantDerivatives.chartComponent g p 0 A z a)
            (extChartAt 𝓘(ℝ, E) p).target (chartAt E p x)‖ ≤ N := by
      apply (pi_norm_le_iff_of_nonneg hN).mpr
      intro a
      have hd := norm_componentJet_le_chartSeminorm (b p) (coordinateIndexEquiv a) j
        (K' p) A (φ p ⟨chartAt E p x, hxK⟩) ⟨⟨chartAt E p x, hxK⟩, rfl⟩
      rw [componentJet_canonicalChartFrame g p a j A] at hd
      have hle : chartSeminorm (b p) (coordinateIndexEquiv a) j (K' p) ≤
          s.sup seminormFamily := by
        change seminormFamily (E := E) (M := M)
          ⟨b p, coordinateIndexEquiv a, j, K' p⟩ ≤ _
        exact Finset.le_sup (f := seminormFamily (E := E) (M := M))
          (hmem p hp j hj (coordinateIndexEquiv a))
      exact hd.trans (hle A)
    have hsum : (∑ j ∈ Finset.range (r + 1),
        ‖fun a : Fin 2 → CoordinateIdx (𝕜 := ℝ) E =>
          iteratedFDerivWithin ℝ j
            (fun z => SmoothTensorCovariantDerivatives.chartComponent g p 0 A z a)
            (extChartAt 𝓘(ℝ, E) p).target (chartAt E p x)‖) ≤ (m + 1) * N := by
      calc
        _ ≤ ∑ j ∈ Finset.range (r + 1), N := Finset.sum_le_sum fun j hj =>
          hpoint j ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hr)
        _ ≤ ∑ _j ∈ Finset.range (m + 1), N :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hr 1))
            (fun _ _ _ => hN)
        _ = _ := by simp
    have h := (hbound p r A (chartAt E p x) hxK).1
    have hleft : (extChartAt 𝓘(ℝ, E) p).symm (chartAt E p x) = x :=
      (chartAt E p).left_inv hxsource
    rw [hleft] at h
    exact h.trans ((mul_le_mul (hCD p hp r hr) hsum
      (Finset.sum_nonneg fun _ _ => norm_nonneg _) hD.le).trans_eq (by ring))


private theorem exists_canonical_chartSeminorm_le_covariantSeminorm
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (p : M)
    (i : Fin (Module.finrank ℝ (Tensor0SModel 2 ℝ E))) (m : ℕ)
    (K : Compacts (canonicalChartFrame (E := E) p).chart.val.target) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M),
      chartSeminorm (canonicalChartFrame p) i m K A ≤ C * covariantSeminorm g ⊤ m A := by
  let L : Set E := Subtype.val '' (K : Set (canonicalChartFrame (E := E) p).chart.val.target)
  have hL : IsCompact L := K.isCompact.image continuous_subtype_val
  have hLt : L ⊆ (extChartAt 𝓘(ℝ, E) p).target := by
    rintro y ⟨z, _, rfl⟩
    rw [show (extChartAt 𝓘(ℝ, E) p).target = (chartAt E p).target from by simp]
    exact z.prop
  obtain ⟨C, hC, hbound⟩ :=
    SmoothTensorCovariantDerivatives.exists_covariant_chart_derivative_bounds g p hL hLt m
  refine ⟨C * (m + 1), mul_pos hC (by positivity), fun A => ?_⟩
  rw [chartSeminorm_apply]
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro y
  let a := (coordinateIndexEquiv (E := E)).symm i
  have hi : coordinateIndexEquiv a = i := Equiv.apply_symm_apply _ _
  have he := componentJet_canonicalChartFrame g p a m A y.val
  rw [hi] at he
  change ‖componentJet (canonicalChartFrame p) i m A y.val‖ ≤ _
  rw [he]
  have h := (hbound A y.val ⟨y.val, y.prop, rfl⟩).2
  have hpoint (j : ℕ) (hj : j ∈ Finset.range (m + 1)) :
      tensor0SFiberNorm g ((extChartAt 𝓘(ℝ, E) p).symm y.val) (2 + j)
        (DifferentialGeometry.CheegerGromovCompactness.iterCov g 2 A j
          ((extChartAt 𝓘(ℝ, E) p).symm y.val)) ≤ covariantSeminorm g ⊤ m A :=
    covariantPointSeminorm_le_covariantSeminorm g ⊤
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) (Set.mem_univ _) A
  have hs := Finset.sum_le_sum hpoint
  have ht := (norm_le_pi_norm (fun a : Fin 2 → CoordinateIdx (𝕜 := ℝ) E =>
    iteratedFDerivWithin ℝ m
      (fun z => SmoothTensorCovariantDerivatives.chartComponent g p 0 A z a)
      (extChartAt 𝓘(ℝ, E) p).target y.val) a).trans h
  calc
    _ ≤ C * ∑ j ∈ Finset.range (m + 1),
      tensor0SFiberNorm g ((extChartAt 𝓘(ℝ, E) p).symm y.val) (2 + j)
        (DifferentialGeometry.CheegerGromovCompactness.iterCov g 2 A j
          ((extChartAt 𝓘(ℝ, E) p).symm y.val)) := ht
    _ ≤ C * ∑ _j ∈ Finset.range (m + 1), covariantSeminorm g ⊤ m A :=
      mul_le_mul_of_nonneg_left hs hC.le
    _ = _ := by simp; ring

/-- Every component seminorm in every smooth chart and frame is controlled by
an intrinsic seminorm of the same order. The constant precedes the varying tensor. -/
theorem exists_chartSeminorm_le_covariantSeminorm
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (c : ChartFrame E M)
    (i : Fin (Module.finrank ℝ (Tensor0SModel 2 ℝ E))) (m : ℕ)
    (K : Compacts c.chart.val.target) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M),
      chartSeminorm c i m K A ≤ C * covariantSeminorm g ⊤ m A := by
  classical
  obtain ⟨t, K', C, hC, hbound⟩ := exists_chartSeminorm_le_sum_cover
    (canonicalChartFrame (E := E)) mem_canonicalChartFrame_source c i m K
  choose D hD hcanonical using fun p j i =>
    exists_canonical_chartSeminorm_le_covariantSeminorm g p i j (K' p)
  let B : ℝ := 1 + ∑ p ∈ t, ∑ j ∈ Finset.range (m + 1), ∑ i, D p j i
  have hB : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun i _ => (hD p j i).le)
  refine ⟨C * B, mul_pos hC hB, fun A => ?_⟩
  let q := covariantSeminorm g ⊤ m A
  have hq : 0 ≤ q := apply_nonneg _ _
  have hc (p : M) (j : ℕ) (hj : j ∈ Finset.range (m + 1)) (i) :
      chartSeminorm (canonicalChartFrame p) i j (K' p) A ≤ D p j i * q :=
    (hcanonical p j i A).trans (mul_le_mul_of_nonneg_left
      (covariantSeminorm_mono g (K := ⊤) (L := ⊤) le_rfl
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) A) (hD p j i).le)
  calc
    _ ≤ C * ∑ p ∈ t, ∑ j ∈ Finset.range (m + 1),
      ∑ i, chartSeminorm (canonicalChartFrame p) i j (K' p) A := hbound A
    _ ≤ C * ∑ p ∈ t, ∑ j ∈ Finset.range (m + 1), ∑ i, D p j i * q := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      exact Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun j hj =>
        Finset.sum_le_sum fun i _ => hc p j hj i
    _ = C * ((∑ p ∈ t, ∑ j ∈ Finset.range (m + 1), ∑ i, D p j i) * q) := by
      simp_rw [Finset.sum_mul]
    _ ≤ C * (B * q) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) hq) hC.le
    _ = _ := by dsimp [q]; ring

end SmoothTensorTopology
