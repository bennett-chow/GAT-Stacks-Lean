/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.SmoothScalarDerivativeComparison
import RicciFlow.Geometry.Manifold.SmoothScalarCovariantSeminorms
import RicciFlow.Geometry.Manifold.CompactChartCover

/-!
# Global covariant bounds from finitely many compact chart seminorms

On a compact smooth manifold, every intrinsic finite-order scalar covariant
seminorm is bounded by a constant times a finite maximum of genuine compact
chart derivative seminorms. Every selected derivative order is at most the
original order. The chart restrictions and constant are independent of the
scalar function, and the construction also covers the empty manifold.
-/

noncomputable section
open Set Topology TopologicalSpace ChartedSpace IsManifold
open DifferentialGeometry
open scoped Manifold ContDiff BigOperators

namespace SmoothMapTopology
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]

/-- A global covariant seminorm is controlled by finitely many compact chart seminorms
of no greater order, with all restrictions and the positive constant chosen before the function. -/
theorem exists_covariantSeminorm_le_finset_sup_chartSeminorm
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (m : ℕ) :
    ∃ s : Finset ((e : Chart E M) × (_ : ℕ) × Compacts e.val.target),
      (∀ i ∈ s, i.2.1 ≤ m) ∧ ∃ C : ℝ, 0 < C ∧
      ∀ f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
        covariantSeminorm g m f ≤ C * (s.sup seminormFamily) f := by
  classical
  obtain ⟨S, K, hK, hcover⟩ := exists_finite_compact_chart_cover (H := E) (M := M)
  let b : M → Chart E M := fun p => ⟨chartAt E p, chart_mem_maximalAtlas p⟩
  let φ (p : M) : K p → (chartAt E p).target := fun y => ⟨y, (hK p).2 y.prop⟩
  have hφ (p : M) : Continuous (φ p) := continuous_subtype_val.subtype_mk _
  let K' (p : M) : Compacts (chartAt E p).target := by
    let : CompactSpace (K p) := isCompact_iff_compactSpace.mp (hK p).1
    exact ⟨Set.range (φ p), isCompact_range (hφ p)⟩
  have htarget (p : M) : (extChartAt 𝓘(ℝ, E) p).target = (chartAt E p).target := by
    simp
  have hlocal (p : M) (r : ℕ) :=
    SmoothScalarCovariantDerivatives.exists_covariant_chart_derivative_bounds g p
      (hK p).1 (by simpa only [htarget] using (hK p).2) r
  choose C hC hbound using hlocal
  let s : Finset ((e : Chart E M) × (_ : ℕ) × Compacts e.val.target) :=
    S.biUnion fun p => (Finset.range (m + 1)).image fun j => ⟨b p, j, K' p⟩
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
  have hmem (p : M) (hp : p ∈ S) (j : ℕ) (hj : j ≤ m) :
      (⟨b p, j, K' p⟩ : (e : Chart E M) × (_ : ℕ) × Compacts e.val.target) ∈ s :=
    Finset.mem_biUnion.mpr ⟨p, hp,
      Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩⟩
  refine ⟨s, ?_, D * (m + 1), mul_pos hD (by positivity), fun f => ?_⟩
  · intro i hi
    obtain ⟨p, _, hi⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  · let N := (s.sup seminormFamily) f
    have hN : 0 ≤ N := apply_nonneg _ _
    apply covariantSeminorm_le g m f (by positivity)
    intro r hr x
    obtain ⟨p, hp, hxsource, hxK⟩ := hcover x
    have hpoint (j : ℕ) (hj : j ≤ m) :
        ‖iteratedFDerivWithin ℝ j (fun z => f ((extChartAt 𝓘(ℝ, E) p).symm z))
          (extChartAt 𝓘(ℝ, E) p).target (chartAt E p x)‖ ≤ N := by
      have hnorm :=
        ((chartJet (b p) j f).restrict (K' p : Set (chartAt E p).target)).norm_coe_le_norm
        ⟨φ p ⟨chartAt E p x, hxK⟩, ⟨⟨chartAt E p x, hxK⟩, rfl⟩⟩
      have hle : chartSeminorm (b p) j (K' p) ≤ s.sup seminormFamily := by
        change seminormFamily (E := E) (M := M) ⟨b p, j, K' p⟩ ≤ _
        exact Finset.le_sup (f := seminormFamily (E := E) (M := M)) (hmem p hp j hj)
      have hd : ‖iteratedFDerivWithin ℝ j
          (fun z => f ((extChartAt 𝓘(ℝ, E) p).symm z))
          (extChartAt 𝓘(ℝ, E) p).target (chartAt E p x)‖ ≤
          chartSeminorm (b p) j (K' p) f := by
        change ‖iteratedFDerivWithin ℝ j (fun z => f ((chartAt E p).symm z))
          (chartAt E p).target (chartAt E p x)‖ ≤ chartSeminorm (b p) j (K' p) f at hnorm
        simpa only [htarget, extChartAt_coe_symm, Function.comp_apply,
          modelWithCornersSelf_coe_symm, id_eq] using hnorm
      exact hd.trans (hle f)
    have hsum : (∑ j ∈ Finset.range (r + 1),
        ‖iteratedFDerivWithin ℝ j (fun z => f ((extChartAt 𝓘(ℝ, E) p).symm z))
          (extChartAt 𝓘(ℝ, E) p).target (chartAt E p x)‖) ≤ (m + 1) * N := by
      calc
        _ ≤ ∑ j ∈ Finset.range (r + 1), N := Finset.sum_le_sum fun j hj =>
          hpoint j ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hr)
        _ ≤ ∑ _j ∈ Finset.range (m + 1), N :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hr 1))
            (fun _ _ _ => hN)
        _ = _ := by simp
    have h := (hbound p r f (chartAt E p x) hxK).1
    have hleft : (extChartAt 𝓘(ℝ, E) p).symm (chartAt E p x) = x :=
      (chartAt E p).left_inv hxsource
    rw [hleft] at h
    exact h.trans ((mul_le_mul (hCD p hp r hr) hsum
      (Finset.sum_nonneg fun _ _ => norm_nonneg _) hD.le).trans_eq (by ring))

end SmoothMapTopology
