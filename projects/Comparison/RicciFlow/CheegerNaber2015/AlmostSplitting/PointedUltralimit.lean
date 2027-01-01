/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Path
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Pointed metric ultralimits of geodesic spaces before separation

Essentially bounded sequences carry their ultralimit pseudodistance. Keeping
representatives allows geometric fields and original calibrated points to be
evaluated at every index. All distance conclusions respect zero pseudodistance.
-/

noncomputable section

open Set Metric Filter
open scoped Topology NNReal

namespace Metric

/-- A real function which is bounded on a set in the ultrafilter has the
ordinary Hausdorff limit given by limUnder. -/
theorem tendsto_limUnder_of_ultrafilter_bounded {ι : Type*} (U : Ultrafilter ι) (f : ι → ℝ)
    (h : ∃ C, ∀ᶠ i in (U : Filter ι), |f i| ≤ C) :
    Tendsto f U (𝓝 (limUnder (U : Filter ι) f)) := by
  obtain ⟨C,hC⟩ := h
  have hmem : ∀ᶠ i in (U : Filter ι), f i ∈ Icc (-C) C := hC.mono fun _ hi => abs_le.mp hi
  obtain ⟨z, _, hz⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map f) hmem
  exact tendsto_nhds_limUnder ⟨z, hz⟩

/-- The pointed metric ultralimit before quotienting zero pseudodistance.
Boundedness is required only on a set belonging to the ultrafilter. -/
@[ext] structure PointedUltralimit {ι : Type*} {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)]
    (U : Ultrafilter ι) (o : ∀ i, X i) where
  point : ∀ i, X i
  bounded : ∃ C, ∀ᶠ i in (U : Filter ι), dist (point i) (o i) ≤ C

namespace PointedUltralimit

variable {ι : Type*} {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)]
    {U : Ultrafilter ι} {o : ∀ i, X i}

def base (U : Ultrafilter ι) (o : ∀ i, X i) : PointedUltralimit U o :=
  ⟨o, 0, Eventually.of_forall (fun i => (dist_self (o i)).le)⟩

@[simp] theorem base_point (i : ι) : (base U o).point i = o i := rfl

private theorem pair_bounded (x y : PointedUltralimit U o) :
    ∃ C : ℝ, ∀ᶠ i in (U : Filter ι), |dist (x.point i) (y.point i)| ≤ C := by
  obtain ⟨A,hA⟩ := x.bounded
  obtain ⟨B,hB⟩ := y.bounded
  refine ⟨A + B, ?_⟩
  filter_upwards [hA,hB] with i hx hy
  rw [abs_of_nonneg dist_nonneg]
  exact (dist_triangle_right _ _ (o i)).trans (add_le_add hx hy)

private def d (x y : PointedUltralimit U o) : ℝ :=
  limUnder (U : Filter ι) (fun i => dist (x.point i) (y.point i))

private theorem tends_d (x y : PointedUltralimit U o) :
    Tendsto (fun i => dist (x.point i) (y.point i)) U (𝓝 (d x y)) :=
  tendsto_limUnder_of_ultrafilter_bounded U _ (pair_bounded x y)

instance : PseudoMetricSpace (PointedUltralimit U o) where
  dist := d
  dist_self x := tendsto_nhds_unique (tends_d x x) (by simp)
  dist_comm x y := tendsto_nhds_unique (tends_d x y) (by simpa only [dist_comm] using tends_d y x)
  dist_triangle x y z := le_of_tendsto_of_tendsto' (tends_d x z) ((tends_d x y).add (tends_d y z))
    (fun i => dist_triangle (x.point i) (y.point i) (z.point i))

/-- Actual source distances converge to the pseudodistance of their representatives. -/
theorem tendsto_dist (x y : PointedUltralimit U o) :
    Tendsto (fun i => dist (x.point i) (y.point i)) U (𝓝 (dist x y)) := tends_d x y

/-- Pointwise constant-speed minimizing paths induce a constant-speed
minimizing path between any two bounded ultralimit representatives. -/
theorem exists_geodesic
    (hseg : ∀ i, ∀ a b : X i, ∃ γ : Path a b,
      ∀ s t, dist (γ s) (γ t) = dist s t * dist a b)
    (x y : PointedUltralimit U o) :
    ∃ γ : Path x y, ∀ s t, dist (γ s) (γ t) = dist s t * dist x y := by
  choose γ hγ using fun i => hseg i (x.point i) (y.point i)
  have hbounded (s : unitInterval) :
      ∃ C, ∀ᶠ i in (U : Filter ι), dist (γ i s) (o i) ≤ C := by
    obtain ⟨A,hA⟩ := x.bounded
    obtain ⟨B,hB⟩ := pair_bounded x y
    refine ⟨dist s 0 * B + A, ?_⟩
    filter_upwards [hA,hB] with i hx hy
    have he := hγ i s 0
    rw [Path.source] at he
    exact (dist_triangle _ (x.point i) _).trans
      (add_le_add (he.le.trans (mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans hy) dist_nonneg)) hx)
  let c (s : unitInterval) : PointedUltralimit U o := ⟨fun i => γ i s, hbounded s⟩
  have hd (s t : unitInterval) : dist (c s) (c t) = dist s t * dist x y := by
    apply tendsto_nhds_unique (tendsto_dist (c s) (c t))
    simpa only [c, hγ] using (tendsto_dist x y).const_mul (dist s t)
  have hLip : LipschitzWith (Real.toNNReal (dist x y)) c := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [hd, Real.coe_toNNReal _ dist_nonneg, mul_comm]
  exact ⟨⟨⟨c, hLip.continuous⟩, by ext i; exact (γ i).source, by ext i; exact (γ i).target⟩, hd⟩

end PointedUltralimit
end Metric
