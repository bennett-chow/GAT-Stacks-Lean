/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.EmbeddedPointedPrecompactness
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.L2Product
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.ProductPointedConvergence
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PointedUniqueness

/-! A proper pointed limit of actual Euclidean products is itself a Euclidean product. -/
noncomputable section
open Set Filter Metric WithLp
namespace Metric

/-- Extract an actual proper transverse limit from a converging sequence of
Euclidean products, then use pointed uniqueness to construct the global isometry. -/
theorem TendstoPointedGromovHausdorff.exists_real_product_isometryEquiv
    (A : ℕ → Type*) [∀ i, MetricSpace (A i)] [∀ i, ProperSpace (A i)] (a : ∀ i, A i)
    {X : Type*} [MetricSpace X] [ProperSpace X] {o : X}
    (hlim : TendstoPointedGromovHausdorff (fun i => WithLp 2 (ℝ × A i))
      (fun i => toLp 2 ((0 : ℝ), a i)) o) :
    ∃ (Y : Type) (dY : MetricSpace Y),
      letI := dY
      ∃ (_ : ProperSpace Y) (b : Y) (F : X ≃ᵢ WithLp 2 (ℝ × Y)),
        F o = toLp 2 ((0 : ℝ), b) := by
  let e (i : ℕ) (x : A i) : WithLp 2 (ℝ × A i) := toLp 2 (0, x)
  have he (i : ℕ) : Isometry (e i) := by
    apply Isometry.of_dist_eq
    intro x y
    have hh := WithLp.prod_dist_sq_eq_of_L2 (e i x) (e i y)
    change dist (e i x) (e i y) ^ 2 = dist (0 : ℝ) 0 ^ 2 + dist x y ^ 2 at hh
    simp only [dist_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_add] at hh
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hh
  obtain ⟨φ, hφ, Y, dY, pY, b, hY⟩ :=
    exists_pointed_limit_subseq_of_based_isometric_embeddings A
      (fun i => WithLp 2 (ℝ × A i)) a (fun i => toLp 2 ((0 : ℝ), a i))
      e he (fun _ => rfl) hlim
  obtain ⟨F, hF⟩ := (hlim.comp hφ.tendsto_atTop).exists_isometryEquiv hY.real_l2_product
  exact ⟨Y, dY, pY, b, F, hF⟩
/-- Extract an actual proper transverse limit from a converging sequence of
Euclidean products, then use pointed uniqueness to construct the global isometry. -/
theorem TendstoPointedGromovHausdorffWithCoordinates.exists_real_product_isometryEquiv
    (A : ℕ → Type*) [∀ i, MetricSpace (A i)] [∀ i, ProperSpace (A i)] (a : ∀ i, A i)
    {X : Type*} [MetricSpace X] [ProperSpace X] {o : X}
    (v : X → ℝ) (hv : LipschitzWith 1 v)
    (hlim : TendstoPointedGromovHausdorffWithCoordinates (fun i => WithLp 2 (ℝ × A i))
      (fun i => toLp 2 ((0 : ℝ), a i)) o (fun _ x => x.fst) v) :
    ∃ (Y : Type) (dY : MetricSpace Y),
      letI := dY
      ∃ (_ : ProperSpace Y) (b : Y) (F : X ≃ᵢ WithLp 2 (ℝ × Y)),
        F o = toLp 2 ((0 : ℝ), b) ∧ ∀ x, (F x).fst = v x := by
  let e (i : ℕ) (x : A i) : WithLp 2 (ℝ × A i) := toLp 2 (0, x)
  have he (i : ℕ) : Isometry (e i) := by
    apply Isometry.of_dist_eq
    intro x y
    have hh := WithLp.prod_dist_sq_eq_of_L2 (e i x) (e i y)
    change dist (e i x) (e i y) ^ 2 = dist (0 : ℝ) 0 ^ 2 + dist x y ^ 2 at hh
    simp only [dist_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_add] at hh
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hh
  obtain ⟨φ, hφ, Y, dY, pY, b, hY⟩ :=
    exists_pointed_limit_subseq_of_based_isometric_embeddings A
      (fun i => WithLp 2 (ℝ × A i)) a (fun i => toLp 2 ((0 : ℝ), a i))
      e he (fun _ => rfl) hlim.to_pointed
  have hfst : LipschitzWith 1 (fun y : WithLp 2 (ℝ × Y) => y.fst) :=
    LipschitzWith.mk_one WithLp.dist_fst_le
  obtain ⟨F, hF0, hFc⟩ := (hlim.comp hφ.tendsto_atTop).exists_isometryEquiv
    hY.real_l2_product_coordinates 1 hv hfst.continuous
  exact ⟨Y, dY, pY, b, F, hF0, hFc⟩
end Metric
