/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.PointedDiagonal
import CheegerColdingNaber.Topology.MetricSpace.PointedUniqueness

/-! Subsequential tangents are stable under constant scaling, tangent blowup at the
vertex, and pointed limits. All metric instances and scale sequences are explicit.
The further tangent is based at the given tangent vertex, not at an arbitrary point. -/

noncomputable section
open Set Filter Metric
open scoped Topology

namespace PseudoMetricSpace
/-- Two positive distance rescalings multiply, with the same topology. -/
theorem rescale_rescale {X : Type*} (m : PseudoMetricSpace X)
    (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    (m.rescale c hc).rescale d hd = m.rescale (d * c) (mul_pos hd hc) := by
  apply PseudoMetricSpace.ext
  ext x y
  change d * (c * @dist X m.toDist x y) = d * c * @dist X m.toDist x y
  ring
end PseudoMetricSpace

namespace Metric
/-- A tangent at the vertex of a subsequential tangent is a tangent of the original space. -/
theorem IsTangentCone.trans
    {X Y Z : Type*} [mX : PseudoMetricSpace X] [mY : PseudoMetricSpace Y]
    [PseudoMetricSpace Z] {x : X} {y : Y} {z : Z}
    (hXY : IsTangentCone x y) (hYZ : IsTangentCone y z) : IsTangentCone x z := by
  obtain ⟨r, hr, hrzero, hXY⟩ := hXY
  obtain ⟨s, hs, hszero, hYZ⟩ := hYZ
  obtain ⟨φ, hφ, hdiag⟩ := @TendstoPointedGromovHausdorff.exists_rescaled_subsequence
    (fun _ => X) (fun n => mX.rescale (r n)⁻¹ (inv_pos.mpr (hr n)))
    (fun _ => x) Y mY y Z inferInstance z hXY
    (fun n => (s n)⁻¹) (fun n => inv_pos.mpr (hs n)) hYZ
  refine ⟨fun n => r (φ n) * s n, fun n => mul_pos (hr (φ n)) (hs n), ?_, ?_⟩
  · simpa using (hrzero.comp hφ.tendsto_atTop).mul hszero
  · have hm : (fun n =>
        (mX.rescale (r (φ n))⁻¹ (inv_pos.mpr (hr (φ n)))).rescale
          (s n)⁻¹ (inv_pos.mpr (hs n))) =
        (fun n => mX.rescale (r (φ n) * s n)⁻¹
          (inv_pos.mpr (mul_pos (hr (φ n)) (hs n)))) := by
      funext n
      apply PseudoMetricSpace.ext
      ext a b
      change (s n)⁻¹ * ((r (φ n))⁻¹ * @dist X mX.toDist a b) =
        (r (φ n) * s n)⁻¹ * @dist X mX.toDist a b
      rw [mul_inv_rev, mul_assoc]
    exact Eq.mp (congrArg (fun m => @TendstoPointedGromovHausdorff
      (fun _ => X) m (fun _ => x) Z inferInstance z) hm) hdiag

/-- Constant rescaling of a tangent is again a tangent at the same original point. -/
theorem IsTangentCone.rescale
    {X Y : Type*} [mX : PseudoMetricSpace X] [mY : PseudoMetricSpace Y]
    {x : X} {y : Y} (h : IsTangentCone x y) (c : ℝ) (hc : 0 < c) :
    @IsTangentCone X mX x Y (mY.rescale c hc) y := by
  obtain ⟨r, hr, hrzero, hlim⟩ := h
  refine ⟨fun n => r n / c, fun n => div_pos (hr n) hc, ?_, ?_⟩
  · simpa using hrzero.div_const c
  · have hh := @TendstoPointedGromovHausdorff.rescale
      (fun _ => X) (fun n => mX.rescale (r n)⁻¹ (inv_pos.mpr (hr n)))
      (fun _ => x) Y mY y hlim c hc
    have hm : (fun n => (mX.rescale (r n)⁻¹ (inv_pos.mpr (hr n))).rescale c hc) =
        (fun n => mX.rescale (r n / c)⁻¹ (inv_pos.mpr (div_pos (hr n) hc))) := by
      funext n
      apply PseudoMetricSpace.ext
      ext a b
      change c * ((r n)⁻¹ * @dist X mX.toDist a b) =
        (r n / c)⁻¹ * @dist X mX.toDist a b
      rw [inv_div, div_eq_mul_inv, mul_assoc]
    exact Eq.mp (congrArg (fun m => @TendstoPointedGromovHausdorff
      (fun _ => X) m (fun _ => x) Y (mY.rescale c hc) y) hm) hh
end Metric
noncomputable section
open Set Filter Metric
open scoped Topology
namespace Metric

/-- A pointed limit of tangents at the same original point is again a tangent there. -/
theorem isTangentCone_of_tendstoPointedGromovHausdorff
    {X : Type*} [mX : PseudoMetricSpace X] (x : X)
    (Y : ℕ → Type*) [mY : ∀ n, PseudoMetricSpace (Y n)] (p : ∀ n, Y n)
    (ht : ∀ n, IsTangentCone x (p n))
    {Z : Type*} [PseudoMetricSpace Z] (z : Z)
    (hlim : TendstoPointedGromovHausdorff Y p z) : IsTangentCone x z := by
  choose r hr hrzero hconv using ht
  let R : ℕ → ℝ := fun n => (n : ℝ) + 1
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hR : ∀ n, 0 < R n := fun n => by dsimp [R]; positivity
  have hδ : ∀ n, 0 < δ n := fun n => by dsimp [δ]; positivity
  have hRtop : Tendsto R atTop atTop := by
    apply tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ))
    · intro n; dsimp [R]; linarith
    · exact tendsto_natCast_atTop_atTop
  have hδzero : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hex (n : ℕ) : ∃ j, r n j < δ n ∧
      ∃ f : @ball X (mX.rescale (r n j)⁻¹ (inv_pos.mpr (hr n j))) x (R n) → Y n,
        f ⟨x, by
          change (r n j)⁻¹ * dist x x < R n
          rw [dist_self, mul_zero]
          exact hR n⟩ = p n ∧
        (∀ a b, |dist (f a) (f b) -
          @dist X (mX.rescale (r n j)⁻¹ (inv_pos.mpr (hr n j))).toDist a b| ≤ δ n) ∧
        ∀ y, y ∈ ball (p n) (R n - δ n) → ∃ a, dist (f a) y ≤ δ n := by
    obtain ⟨j, hj, hjr⟩ := ((hconv n (R n) (hR n) (δ n) (hδ n)).and
      ((hrzero n).eventually_lt_const (hδ n))).exists
    exact ⟨j, hjr, hj⟩
  choose j hj f hbase hdist hdense using hex
  refine ⟨fun n => r n (j n), fun n => hr n (j n), ?_, ?_⟩
  · exact squeeze_zero (fun n => (hr n (j n)).le) (fun n => (hj n).le) hδzero
  · exact @tendstoPointedGromovHausdorff_of_approximation_chain
      (fun _ => X) Y (fun n => mX.rescale (r n (j n))⁻¹ (inv_pos.mpr (hr n (j n))))
      mY (fun _ => x) p Z inferInstance z hlim R δ hR hRtop hδzero f hbase hdist hdense
end Metric
