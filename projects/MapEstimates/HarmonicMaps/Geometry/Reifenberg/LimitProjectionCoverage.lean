/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Topology.MetricSpace.ClosedBallCoverage
import HarmonicMaps.Geometry.Reifenberg.LimitMap
import HarmonicMaps.Geometry.AffineGraphCoordinates
import HarmonicMaps.Geometry.NormalGraphMass
import HarmonicMaps.MeasureTheory.SphericalImage
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Projection coverage of the actual limit above its cutoff

The finite parameter disk has radius t/2. Its whole image is in the actual
finite surface, so the finite embedding inverse lifts the entire selected
closed parameter disk. Uniform convergence then gives a continuous near-
identity projected patch, without differentiable convergence of the limit.

Source: Chow--Jiang--Naber, working book v68, Chapter6,
`p:reifenberg:limit_projection_coverage`. The radius is above the cutoff;
no upper mass or all-scale estimate is asserted here.
-/
open Set Metric EuclideanGeometry
open scoped NNReal ENNReal
noncomputable section

namespace Reifenberg.CutoffData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k δ c L)

/-- Above the stopping cutoff, a rank-k projection of the actual limit in an
ambient ball covers a full parameter ball. The plane is produced from an
actual finite-stage chart; no degree or coverage premise is supplied. -/
theorem exists_projection_ball_subset_limitMap_inter_ball
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000)
    {x : E} (hx : x ∈ ball (0 : E) 1) (hxrange : x ∈ range (d.limitMap hF))
    {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 2) (hcr : c x ≤ r) :
    ∃ P : Submodule ℝ E, Module.finrank ℝ P = k ∧
      ball (0 : P) (r / 8) ⊆
        (fun y : E => P.orthogonalProjectionOnto (y - x)) ''
          (range (d.limitMap hF) ∩ ball x r) := by
  classical
  obtain ⟨n, hnlo, hnhi⟩ := exists_nat_pow_near_of_lt_one
    (by positivity : 0 < r / 2) (by linarith : r / 2 ≤ 1)
    (by norm_num : (0 : ℝ) < 1 / 1000) (by norm_num : (1 / 1000 : ℝ) < 1)
  let t : ℝ := 2 * (1 / 1000 : ℝ) ^ n
  have ht : 0 < t := by dsimp [t]; positivity
  have hrt : r ≤ t := by dsimp only [t]; linarith
  have htr : t ≤ 1000 * r := by
    rw [pow_succ] at hnlo
    dsimp only [t]
    linarith
  have hct : c x ≤ t := hcr.trans hrt
  have hscale : partitionScale d.cutoff n x = t :=
    d.scale_eq_of_cutoff_eq_one n (d.cutoff_core n x hx hct).eq_of_nhds
  let Q := extendedPlane c L (partitionScale d.cutoff n) x t
  let P := Q.direction
  let : NormedSpace ℝ P := P.normedSpace
  let : NormedSpace ℝ Pᗮ := Pᗮ.normedSpace
  let : Nonempty Q := hF.extendedPlane_nonempty (d.original_center hF n) ht hscale.le
  have hpos (z : E) : 0 < partitionScale d.cutoff n z :=
    lt_of_lt_of_le ht
      ((d.scale_properties hF.cutoff_lipschitz
        (fun w hw => (hF.cutoff_bounds w hw).2) n).2.1 z).1
  have hdim : Module.finrank ℝ P = k :=
    (hF.extendedPlane_dimension hpos (d.original_center hF n) hscale.le).2
  let q : E := orthogonalProjection Q x
  let e : ℝ := (graphBound M₁ M₂ * δ : ℝ≥0)
  have he0 : 0 ≤ e := NNReal.coe_nonneg _
  have he : e ≤ 1 / 100000 := by exact_mod_cast hsmall
  have he1 : e ≤ 1 := he.trans (by norm_num)
  let τ : ℝ := e * t / (1 - (1 / 1000 : ℝ))
  have hτ0 : 0 ≤ τ := by dsimp [τ]; positivity
  have hτr : τ ≤ r / 90 := by
    have hmul : e * t ≤ (1 / 100000 : ℝ) * (1000 * r) :=
      mul_le_mul he htr ht.le (by norm_num)
    dsimp only [τ]
    apply (div_le_iff₀ (by norm_num : 0 < 1 - (1 / 1000 : ℝ))).mpr
    nlinarith
  have hτt : τ < t / 3 := by
    have hmul := mul_le_mul_of_nonneg_right he ht.le
    dsimp only [τ]
    apply (div_lt_iff₀ (by norm_num : 0 < 1 - (1 / 1000 : ℝ))).mpr
    nlinarith
  let S := L 0 ((c 0 + 2) / 2)
  let fn : S → E := fun a => d.finiteMap hF n a
  have htail (a : S) : dist (fn a) (d.limitMap hF a) ≤ τ := by
    convert d.dist_finiteMap_limitMap_le hF hsmall n a using 1
    dsimp [fn, τ, e, t]
    ring
  obtain ⟨u, hu, hinc, hclip, hbounds⟩ :=
    d.finiteImage_exists_normal_graph hF hsmall n hx hct
  let U : Set P := ball 0 (t / 2)
  let G : P → E := fun v => q + (v : E) + (u v : E)
  have huLip : LipschitzOnWith (graphBound M₁ M₂ * δ) u U :=
    (convex_ball (0 : P) (t / 2)).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun v hv => (hu.contDiffAt (isOpen_ball.mem_nhds hv)).differentiableAt
        (by norm_num))
      (fun v hv => NNReal.coe_le_coe.mp (hbounds v hv).2.1)
  have hGLip : LipschitzOnWith (1 + graphBound M₁ M₂ * δ) G U :=
    P.lipschitzOnWith_normalGraph q huLip
  have hGdist (v w : P) (hv : v ∈ U) (hw : w ∈ U) :
      dist (G v) (G w) ≤ 2 * dist v w := by
    have hh := hGLip.dist_le_mul v hv w hw
    have hc : ((1 + graphBound M₁ M₂ * δ : ℝ≥0) : ℝ) ≤ 2 := by
      change 1 + e ≤ 2
      linarith
    exact hh.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)
  obtain ⟨a, ha⟩ := hxrange
  have han : fn a ∈ d.finiteImage hF n ∩ ball x (t / 3) := by
    refine ⟨mem_image_of_mem (d.finiteMap hF n) a.property, ?_⟩
    change dist (fn a) x < t / 3
    rw [← ha]
    exact (htail a).trans_lt hτt
  rw [hclip] at han
  obtain ⟨v₀, hv₀, hv₀n⟩ := han.1
  change G v₀ = fn a at hv₀n
  have hv₀τ : ‖v₀‖ ≤ τ := by
    have hh := Q.norm_tangent_le_dist_graph_point x v₀ (u v₀)
    change ‖v₀‖ ≤ dist (G v₀) x at hh
    rw [hv₀n] at hh
    exact hh.trans (by simpa only [ha] using htail a)
  have hC (v : closedBall (0 : P) (r / 4)) : (v : P) ∈ U := by
    have hv : ‖(v : P)‖ ≤ r / 4 := by
      simpa only [mem_closedBall, dist_zero_right] using v.property
    change dist (v : P) 0 < t / 2
    rw [dist_zero_right]
    linarith
  have hGRange (v : closedBall (0 : P) (r / 4)) : G v ∈ range fn := by
    obtain ⟨b, hb, hbn⟩ := hinc ⟨v, hC v, rfl⟩
    exact ⟨⟨b, hb⟩, hbn⟩
  let Gn : closedBall (0 : P) (r / 4) → range fn := fun v => ⟨G v, hGRange v⟩
  have hGc : Continuous (fun v : closedBall (0 : P) (r / 4) => G v) := by
    have huc : Continuous (fun v : closedBall (0 : P) (r / 4) => u v) :=
      hu.continuousOn.comp_continuous continuous_subtype_val hC
    exact (continuous_const.add
      (P.subtypeL.continuous.comp continuous_subtype_val)).add
        (Pᗮ.subtypeL.continuous.comp huc)
  have hGn : Continuous Gn := hGc.subtype_mk _
  let en : S ≃ₜ range fn :=
    (d.finiteMap_isClosedEmbedding_seed hF hsmall n).isEmbedding.toHomeomorph
  let lift : closedBall (0 : P) (r / 4) → S := fun v => en.symm (Gn v)
  have hlift : Continuous lift := en.symm.continuous.comp hGn
  have hfnlift (v : closedBall (0 : P) (r / 4)) : fn (lift v) = G v := by
    have hh := congrArg (fun z : range fn => (z : E)) (en.apply_symm_apply (Gn v))
    exact hh
  let H : closedBall (0 : P) (r / 4) → E := fun v => d.limitMap hF (lift v)
  have hH : Continuous H := (d.limitMap_continuous hF hsmall).comp hlift
  have hHG (v : closedBall (0 : P) (r / 4)) : dist (H v) (G v) ≤ τ := by
    rw [← hfnlift v, dist_comm]
    exact htail (lift v)
  have hHball (v : closedBall (0 : P) (r / 4)) : H v ∈ ball x r := by
    have hv : ‖(v : P)‖ ≤ r / 4 := by
      simpa only [mem_closedBall, dist_zero_right] using v.property
    have hvdist : dist (v : P) v₀ ≤ r / 4 + τ := by
      calc
        dist (v : P) v₀ ≤ dist (v : P) 0 + dist (0 : P) v₀ := dist_triangle _ _ _
        _ = ‖(v : P)‖ + ‖v₀‖ := by rw [dist_zero_right, dist_zero_left]
        _ ≤ r / 4 + τ := add_le_add hv hv₀τ
    have hnx : dist (G v₀) x ≤ τ := by rw [hv₀n, ← ha]; exact htail a
    have hdist : dist (H v) x ≤ τ + 2 * (r / 4 + τ) + τ := by
      calc
        dist (H v) x ≤ dist (H v) (G v) + dist (G v) x := dist_triangle _ _ _
        _ ≤ τ + (dist (G v) (G v₀) + dist (G v₀) x) :=
          add_le_add (hHG v) (dist_triangle _ _ _)
        _ ≤ τ + (2 * (r / 4 + τ) + τ) :=
          add_le_add (le_refl τ) (add_le_add
            ((hGdist v v₀ (hC v) hv₀).trans
              (mul_le_mul_of_nonneg_left hvdist (by norm_num))) hnx)
        _ = τ + 2 * (r / 4 + τ) + τ := by ring
    change dist (H v) x < r
    linarith
  let f : closedBall (0 : P) (r / 4) → P :=
    fun v => P.orthogonalProjectionOnto (H v - x)
  have hf : Continuous f :=
    P.orthogonalProjectionOnto.continuous.comp (hH.sub continuous_const)
  have hclose (v : closedBall (0 : P) (r / 4)) : dist (f v) (v : P) ≤ τ := by
    have hcoord : P.orthogonalProjectionOnto (G v - x) = (v : P) :=
      Q.orthogonalProjectionOnto_graph_point_sub_base x v (u v)
    rw [← hcoord]
    have hh := P.lipschitzWith_orthogonalProjectionOnto.dist_le_mul (H v - x) (G v - x)
    have hh' : dist (f v) (P.orthogonalProjectionOnto (G v - x)) ≤ dist (H v) (G v) := by
      simpa only [f, NNReal.coe_one, one_mul, dist_eq_norm, sub_sub_sub_cancel_right] using hh
    exact hh'.trans (hHG v)
  have hcover := Metric.ball_subset_range_of_continuous_dist_le
    (by positivity : 0 < r / 4) f hf hclose
  refine ⟨P, hdim, ?_⟩
  intro y hy
  have hy' : y ∈ ball (0 : P) (r / 4 - τ) :=
    ball_subset_ball (by linarith) hy
  obtain ⟨v, hv⟩ := hcover hy'
  exact ⟨H v, ⟨mem_range_self (lift v), hHball v⟩, hv⟩

variable [MeasurableSpace E] [BorelSpace E]

/-- Spherical lower mass for the actual carrier at every radius above its
cutoff and at most two, under the original graph budget. The normalization is
the project's literal spherical radius-cover measure, including k=0. -/
theorem pow_le_sphericalHausdorffMeasure_limitMap_inter_ball
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000)
    {x : E} (hx : x ∈ ball (0 : E) 1) (hxrange : x ∈ range (d.limitMap hF))
    {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 2) (hcr : c x ≤ r) :
    ENNReal.ofReal (r / 8) ^ k ≤
      (MeasureTheory.Measure.sphericalHausdorffMeasure k : MeasureTheory.Measure E)
        (range (d.limitMap hF) ∩ ball x r) := by
  obtain ⟨P, hdim, hcover⟩ :=
    d.exists_projection_ball_subset_limitMap_inter_ball hF hsmall hx hxrange hr hr2 hcr
  let f : E → P := fun y => P.orthogonalProjectionOnto (y - x)
  have hf : LipschitzWith 1 f := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    have hh := P.lipschitzWith_orthogonalProjectionOnto.dist_le_mul (y - x) (z - x)
    simpa only [f, NNReal.coe_one, one_mul, dist_eq_norm, sub_sub_sub_cancel_right] using hh
  simpa only [hdim] using hf.pow_le_sphericalHausdorffMeasure_of_ball_subset_image
    (0 : P) (by positivity : 0 < r / 8) hcover

end Reifenberg.CutoffData

end
