/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.LimitDiniMass
import HarmonicMaps.Geometry.Reifenberg.ParametrizationHolder
import HarmonicMaps.Geometry.Reifenberg.LimitProjectionCoverage
import HarmonicMaps.Geometry.SphericalNormalGraph
import HarmonicMaps.MeasureTheory.HausdorffBall
import HarmonicMaps.MeasureTheory.LevelSetMass

import HarmonicMaps.Geometry.SharpNormalGraphMass

/-!
# Local Dini mass of the actual Reifenberg limit

The same actual intermediate chart, stopped graph and positive coherence tail
give local sublevel bounds at every positive radius. Actual carrier centers
retain the radius and graph slope in the sharp estimate; arbitrary centers
have the earlier rough bound. Shared private mechanics preserve both APIs.
A separate Markov argument establishes local finiteness without absorption
of an unknown infinite mass. Source: Chow--Jiang--Naber, working
revision2026-10-26-v74, Chapter6, `p:reifenberg:uniform_local_dini_sublevel_mass`,
`p:reifenberg:sharp_centered_dini_sublevels` and
`l:reifenberg:local_integrated_coherence_finite_mass`.
-/

open Set Metric EuclideanGeometry MeasureTheory
open scoped NNReal ENNReal Topology
noncomputable section

namespace Reifenberg.CutoffData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k δ c L)

/-- Shared actual finite-chart mass engine. The radius ρ records a genuine
pointwise distance bound from this level to its actual seed anchor. Chart
containment uses the original ball radius r and never assumes ρ controls it. -/
private theorem sphericalHausdorffMeasure_local_dini_level_le_of_anchor
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000)
    (hquad : 32 * squashDistortionBound M₁ M₂ * δ ^ 2 ≤ 1)
    (m : ℕ) {x : E} {r : ℝ} (hr : 0 < r)
    (hball : ball x r ⊆ ball (0 : E) 1)
    (hcoarse : 200 * r ≤ 2 * (1 / 1000 : ℝ) ^ m)
    (hcoarse_upper : 2 * (1 / 1000 : ℝ) ^ m < 200000 * r)
    (a₀ : L 0 ((c 0 + 2) / 2)) (ha₀ : d.limitMap hF a₀ ∈ ball x r)
    (hca₀ : c (d.limitMap hF a₀) ≤ 2 * (1 / 1000 : ℝ) ^ m)
    (B : ℝ≥0) (ρ : ℝ) (hρ : 0 < ρ)
    (hanchor : ∀ z ∈ range (d.limitMap hF) ∩ ball x r ∩ {y |
        (∫⁻ s in Icc (c y) (2 * r),
          coherenceError (ball 0 1) c L y s ((10 : ℝ) ^ 13) ^ 2
            ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) ≤ B},
      dist z (d.limitMap hF a₀) < ρ) :
    let Ψ := 400 * (graphBound M₁ M₂ : ℝ) * δ / (1 - (1 / 1000 : ℝ)) +
      4096 * (squashDistortionBound M₁ M₂ : ℝ) * (δ : ℝ) ^ 2 +
      128 * (squashDistortionBound M₁ M₂ : ℝ) *
        (8 ^ 10 / Real.log (3 / 2 : ℝ)) * B
    let Λ : ℝ≥0 := Real.toNNReal (Real.exp Ψ)
    (Measure.sphericalHausdorffMeasure k : Measure E)
      (range (d.limitMap hF) ∩ ball x r ∩ {y |
        (∫⁻ s in Icc (c y) (2 * r),
          coherenceError (ball 0 1) c L y s ((10 : ℝ) ^ 13) ^ 2
            ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) ≤ B}) ≤
      ((1 + graphBound M₁ M₂ * δ : ℝ≥0) : ℝ≥0∞) ^ k *
        (Λ : ℝ≥0∞) ^ (2 * k) * ENNReal.ofReal ρ ^ k := by
  classical
  let Ψ := 400 * (graphBound M₁ M₂ : ℝ) * δ / (1 - (1 / 1000 : ℝ)) +
    4096 * (squashDistortionBound M₁ M₂ : ℝ) * (δ : ℝ) ^ 2 +
    128 * (squashDistortionBound M₁ M₂ : ℝ) *
      (8 ^ 10 / Real.log (3 / 2 : ℝ)) * B
  let Λ : ℝ≥0 := Real.toNNReal (Real.exp Ψ)
  have hΛ : (Λ : ℝ) = Real.exp Ψ := Real.coe_toNNReal _ (Real.exp_pos _).le
  have hΛpos : 0 < (Λ : ℝ) := by rw [hΛ]; exact Real.exp_pos _
  let t : ℝ := 2 * (1 / 1000 : ℝ) ^ m
  have ht : 0 < t := by dsimp [t]; positivity
  let y₀ := d.limitMap hF a₀
  have hy₀ : y₀ ∈ ball (0 : E) 1 := hball ha₀
  let Seed := L 0 ((c 0 + 2) / 2)
  let : Nonempty Seed := ⟨a₀⟩
  let fn : Seed → E := fun a => d.finiteMap hF m a
  let I : E → ℝ≥0∞ := fun y => ∫⁻ s in Icc (c y) (2 * r),
    coherenceError (ball 0 1) c L y s ((10 : ℝ) ^ 13) ^ 2
      ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))
  let T := range (d.limitMap hF) ∩ ball x r ∩ {y | I y ≤ B}
  let S : Set Seed := (d.limitMap hF) ⁻¹' T
  let Q : Set E := fn '' S
  let f : E → E := fun z => d.limitMap hF (Function.invFun fn z)
  change (Measure.sphericalHausdorffMeasure k : Measure E) T ≤
    ((1 + graphBound M₁ M₂ * δ : ℝ≥0) : ℝ≥0∞) ^ k *
      (Λ : ℝ≥0∞) ^ (2 * k) * ENNReal.ofReal ρ ^ k
  have hfn : Function.Injective fn := by
    intro a b hab
    exact Subtype.ext (d.finiteMap_injOn_seed hF hsmall m a.property b.property hab)
  have hffn (a : Seed) : f (fn a) = d.limitMap hF a := by
    dsimp only [f]
    rw [Function.leftInverse_invFun hfn a]
  have himage : f '' Q = T := by
    apply Set.Subset.antisymm
    · rintro z ⟨w, ⟨a, ha, rfl⟩, rfl⟩
      rw [hffn]
      exact ha
    · intro z hz
      obtain ⟨a, rfl⟩ := hz.1.1
      exact ⟨fn a, ⟨a, hz, rfl⟩, hffn a⟩
  have hnear (a b : Seed) (ha : d.limitMap hF a ∈ ball x r)
      (hb : d.limitMap hF b ∈ ball x r) :
      dist (d.limitMap hF a) (d.limitMap hF b) < 2 * r := by
    calc
      dist (d.limitMap hF a) (d.limitMap hF b) ≤
          dist (d.limitMap hF a) x + dist x (d.limitMap hF b) := dist_triangle _ _ _
      _ < r + r := add_lt_add ha (by simpa only [mem_ball, dist_comm] using hb)
      _ = 2 * r := by ring
  have hcut (a : Seed) (ha : d.limitMap hF a ∈ ball x r) :
      c (d.limitMap hF a) ≤ t + 20 * r := by
    have hl := hF.cutoff_lipschitz.dist_le_mul
      (d.limitMap hF a) (hball ha) y₀ hy₀
    rw [Real.dist_eq] at hl
    norm_num only [NNReal.coe_ofNat] at hl
    have hn := hnear a a₀ ha ha₀
    change dist (d.limitMap hF a) y₀ < 2 * r at hn
    change c y₀ ≤ t at hca₀
    linarith [le_abs_self (c (d.limitMap hF a) - c y₀)]
  have hpair (a b : Seed) (ha : a ∈ S)
      (hb : d.limitMap hF b ∈ ball x r) :
      Real.exp (-Ψ) * dist (fn a) (fn b) ≤
          dist (d.limitMap hF a) (d.limitMap hF b) ∧
        dist (d.limitMap hF a) (d.limitMap hF b) ≤
          (Λ : ℝ) * dist (fn a) (fn b) := by
    have hp := d.dist_limitMap_finiteMap_local_dini_exp_bounds hF hsmall hquad
      m hr hcoarse hcoarse_upper a b (hball ha.1.2) (hball hb)
      (hnear a b ha.1.2 hb) (hcut a ha.1.2) (hcut b hb) B ha.2
    change Real.exp (-Ψ) * dist (fn a) (fn b) ≤ _ ∧
      _ ≤ Real.exp Ψ * dist (fn a) (fn b) at hp
    simpa only [hΛ] using hp
  have hlip : LipschitzOnWith Λ f Q := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro z ⟨a, ha, rfl⟩ w ⟨b, hb, rfl⟩
    rw [hffn, hffn]
    exact (hpair a b ha hb.1.2).2
  have hQball : Q ⊆ ball (fn a₀) ((Λ : ℝ) * ρ) := by
    rintro z ⟨a, ha, rfl⟩
    have hp := (hpair a a₀ ha ha₀).1
    have hinv : dist (fn a) (fn a₀) ≤
        (Λ : ℝ) * dist (d.limitMap hF a) y₀ := by
      rw [hΛ]
      calc
        dist (fn a) (fn a₀) = Real.exp Ψ *
            (Real.exp (-Ψ) * dist (fn a) (fn a₀)) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        _ ≤ Real.exp Ψ * dist (d.limitMap hF a) y₀ :=
          mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le
    change dist (fn a) (fn a₀) < (Λ : ℝ) * ρ
    calc
      dist (fn a) (fn a₀) ≤ (Λ : ℝ) * dist (d.limitMap hF a) y₀ := hinv
      _ < (Λ : ℝ) * ρ := mul_lt_mul_of_pos_left (hanchor (d.limitMap hF a) ha) hΛpos
  let e : ℝ := (graphBound M₁ M₂ * δ : ℝ≥0)
  have he : e ≤ 1 / 100000 := by exact_mod_cast hsmall
  let τ : ℝ := e * t / (1 - (1 / 1000 : ℝ))
  have hτt : τ < t / 1000 := by
    apply (div_lt_iff₀ (by norm_num : 0 < 1 - (1 / 1000 : ℝ))).mpr
    nlinarith [mul_le_mul_of_nonneg_right he ht.le]
  have htail (a : Seed) : dist (fn a) (d.limitMap hF a) ≤ τ := by
    convert d.dist_finiteMap_limitMap_le hF hsmall m a using 1
    dsimp [fn, τ, e, t]
    ring
  have hQclip : Q ⊆ d.finiteImage hF m ∩ ball y₀ (t / 3) := by
    rintro z ⟨a, ha, rfl⟩
    refine ⟨mem_image_of_mem (d.finiteMap hF m) a.property, ?_⟩
    have hn := hnear a a₀ ha.1.2 ha₀
    have htau := (htail a).trans_lt hτt
    change dist (fn a) y₀ < t / 3
    have htri := dist_triangle (fn a) (d.limitMap hF a) y₀
    change dist (d.limitMap hF a) y₀ < 2 * r at hn
    change 200 * r ≤ t at hcoarse
    linarith
  have hscale : partitionScale d.cutoff m y₀ = t :=
    d.scale_eq_of_cutoff_eq_one m (d.cutoff_core m y₀ hy₀ hca₀).eq_of_nhds
  let A := extendedPlane c L (partitionScale d.cutoff m) y₀ t
  let P := A.direction
  let : NormedSpace ℝ P := P.normedSpace
  let : NormedSpace ℝ Pᗮ := Pᗮ.normedSpace
  let : Nonempty A := hF.extendedPlane_nonempty (d.original_center hF m) ht hscale.le
  have hpos (z : E) : 0 < partitionScale d.cutoff m z :=
    lt_of_lt_of_le ht
      ((d.scale_properties hF.cutoff_lipschitz
        (fun w hw => (hF.cutoff_bounds w hw).2) m).2.1 z).1
  have hdim : Module.finrank ℝ P = k :=
    (hF.extendedPlane_dimension hpos (d.original_center hF m) hscale.le).2
  let q : E := orthogonalProjection A y₀
  obtain ⟨u, hu, _hinc, hclip, hbounds⟩ :=
    d.finiteImage_exists_normal_graph hF hsmall m hy₀ hca₀
  let U : Set P := ball 0 (t / 2)
  let G : P → E := fun v => q + (v : E) + (u v : E)
  have huLip : LipschitzOnWith (graphBound M₁ M₂ * δ) u U :=
    (convex_ball (0 : P) (t / 2)).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun v hv => (hu.contDiffAt (isOpen_ball.mem_nhds hv)).differentiableAt
        (by norm_num))
      (fun v hv => NNReal.coe_le_coe.mp (hbounds v hv).2.1)
  have hgraph : Q ⊆ G '' U := by
    intro z hz
    have hh := hQclip hz
    rw [hclip] at hh
    exact hh.1
  have ha₀clip : fn a₀ ∈ d.finiteImage hF m ∩ ball y₀ (t / 3) := by
    refine ⟨mem_image_of_mem (d.finiteMap hF m) a₀.property, ?_⟩
    change dist (fn a₀) y₀ < t / 3
    exact ((htail a₀).trans_lt hτt).trans (by linarith)
  rw [hclip] at ha₀clip
  obtain ⟨v₀, _hv₀, hv₀eq⟩ := ha₀clip.1
  change G v₀ = fn a₀ at hv₀eq
  have hmass := P.sphericalHausdorffMeasure_image_le_of_normalGraph q huLip hlip
    v₀ (mul_pos hΛpos hρ) hgraph (by
      change Q ⊆ ball (G v₀) ((Λ : ℝ) * ρ)
      rw [hv₀eq]
      exact hQball)
  rw [hdim, himage] at hmass
  calc
    (Measure.sphericalHausdorffMeasure k : Measure E) T ≤
        ((Λ * (1 + graphBound M₁ M₂ * δ) : ℝ≥0) : ℝ≥0∞) ^ k *
          ENNReal.ofReal ((Λ : ℝ) * ρ) ^ k := hmass
    _ = ((1 + graphBound M₁ M₂ * δ : ℝ≥0) : ℝ≥0∞) ^ k *
        (Λ : ℝ≥0∞) ^ (2 * k) * ENNReal.ofReal ρ ^ k := by
      rw [ENNReal.coe_mul, mul_pow, ENNReal.ofReal_mul Λ.coe_nonneg,
        ENNReal.ofReal_coe_nnreal, mul_pow, Nat.two_mul, pow_add]
      ring


/-- Local spherical mass of the actual extended-Dini level, when one actual
limit point in the ball is active at the displayed coarse stage. The base
point need not itself belong to the Dini level. The raw Euclidean unit-ball
normalization is retained, including rank zero. -/
theorem sphericalHausdorffMeasure_limitMap_local_dini_level_le_of_coarse_stage
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000)
    (hquad : 32 * squashDistortionBound M₁ M₂ * δ ^ 2 ≤ 1)
    (m : ℕ) {x : E} {r : ℝ} (hr : 0 < r)
    (hball : ball x r ⊆ ball (0 : E) 1)
    (hcoarse : 200 * r ≤ 2 * (1 / 1000 : ℝ) ^ m)
    (hcoarse_upper : 2 * (1 / 1000 : ℝ) ^ m < 200000 * r)
    (a₀ : L 0 ((c 0 + 2) / 2)) (ha₀ : d.limitMap hF a₀ ∈ ball x r)
    (hca₀ : c (d.limitMap hF a₀) ≤ 2 * (1 / 1000 : ℝ) ^ m)
    (B : ℝ≥0) :
    let Ψ := 400 * (graphBound M₁ M₂ : ℝ) * δ / (1 - (1 / 1000 : ℝ)) +
      4096 * (squashDistortionBound M₁ M₂ : ℝ) * (δ : ℝ) ^ 2 +
      128 * (squashDistortionBound M₁ M₂ : ℝ) *
        (8 ^ 10 / Real.log (3 / 2 : ℝ)) * B
    let Λ : ℝ≥0 := Real.toNNReal (Real.exp Ψ)
    (Measure.sphericalHausdorffMeasure k : Measure E)
      (range (d.limitMap hF) ∩ ball x r ∩ {y |
        (∫⁻ s in Icc (c y) (2 * r),
          coherenceError (ball 0 1) c L y s ((10 : ℝ) ^ 13) ^ 2
            ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) ≤ B}) ≤
      (Λ : ℝ≥0∞) ^ (2 * k) * ENNReal.ofReal (4 * r) ^ k *
        (Measure.hausdorffMeasure (k : ℝ) :
          Measure (EuclideanSpace ℝ (Fin k))) (ball 0 1) := by
  classical
  let Ψ := 400 * (graphBound M₁ M₂ : ℝ) * δ / (1 - (1 / 1000 : ℝ)) +
    4096 * (squashDistortionBound M₁ M₂ : ℝ) * (δ : ℝ) ^ 2 +
    128 * (squashDistortionBound M₁ M₂ : ℝ) *
      (8 ^ 10 / Real.log (3 / 2 : ℝ)) * B
  let Λ : ℝ≥0 := Real.toNNReal (Real.exp Ψ)
  let ν : Measure (EuclideanSpace ℝ (Fin k)) := Measure.hausdorffMeasure (k : ℝ)
  have hanchor : ∀ z ∈ range (d.limitMap hF) ∩ ball x r ∩ {y |
      (∫⁻ s in Icc (c y) (2 * r),
        coherenceError (ball 0 1) c L y s ((10 : ℝ) ^ 13) ^ 2
          ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) ≤ B},
      dist z (d.limitMap hF a₀) < 2 * r := by
    intro z hz
    calc
      dist z (d.limitMap hF a₀) ≤ dist z x + dist x (d.limitMap hF a₀) :=
        dist_triangle _ _ _
      _ < r + r := add_lt_add hz.1.2 (by simpa only [mem_ball, dist_comm] using ha₀)
      _ = 2 * r := by ring
  have hmass := d.sphericalHausdorffMeasure_local_dini_level_le_of_anchor hF
    hsmall hquad m hr hball hcoarse hcoarse_upper a₀ ha₀ hca₀ B
    (2 * r) (by positivity) hanchor
  change (Measure.sphericalHausdorffMeasure k : Measure E) _ ≤
    ((1 + graphBound M₁ M₂ * δ : ℝ≥0) : ℝ≥0∞) ^ k *
      (Λ : ℝ≥0∞) ^ (2 * k) * ENNReal.ofReal (2 * r) ^ k at hmass
  have hgraph : ((1 + graphBound M₁ M₂ * δ : ℝ≥0) : ℝ≥0∞) ≤ 2 := by
    apply ENNReal.coe_le_coe.mpr
    have hg : graphBound M₁ M₂ * δ ≤ 1 := hsmall.trans (by
      exact_mod_cast (by norm_num : (1 / 100000 : ℝ) ≤ 1))
    calc
      1 + graphBound M₁ M₂ * δ ≤ 1 + 1 := add_le_add_right hg 1
      _ = 2 := by norm_num
  have hunit : (1 : ℝ≥0∞) ≤ ν (ball 0 1) := by
    have hsharp := Measure.sphericalHausdorffMeasure_ball
      (0 : EuclideanSpace ℝ (Fin k)) (by norm_num : (0 : ℝ) < 1)
    simp only [finrank_euclideanSpace_fin, ENNReal.ofReal_one, one_pow] at hsharp
    have hraw := Measure.sphericalHausdorffMeasure_le_hausdorffMeasure
      (X := EuclideanSpace ℝ (Fin k)) k (ball 0 1)
    rw [hsharp] at hraw
    exact hraw
  calc
    (Measure.sphericalHausdorffMeasure k : Measure E) _ ≤
        ((1 + graphBound M₁ M₂ * δ : ℝ≥0) : ℝ≥0∞) ^ k *
          (Λ : ℝ≥0∞) ^ (2 * k) * ENNReal.ofReal (2 * r) ^ k := hmass
    _ ≤ (2 : ℝ≥0∞) ^ k * (Λ : ℝ≥0∞) ^ (2 * k) *
        ENNReal.ofReal (2 * r) ^ k :=
      mul_le_mul' (mul_le_mul' (pow_le_pow_left' hgraph k) le_rfl) le_rfl
    _ = (Λ : ℝ≥0∞) ^ (2 * k) * ENNReal.ofReal (4 * r) ^ k := by
      have hrad : ENNReal.ofReal (4 * r) =
          (2 : ℝ≥0∞) * ENNReal.ofReal (2 * r) := by
        rw [show 4 * r = 2 * (2 * r) by ring,
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      rw [hrad, mul_pow]
      ring
    _ ≤ (Λ : ℝ≥0∞) ^ (2 * k) * ENNReal.ofReal (4 * r) ^ k * ν (ball 0 1) := by
      simpa only [mul_one] using
        mul_le_mul' (le_rfl : (Λ : ℝ≥0∞) ^ (2 * k) * ENNReal.ofReal (4 * r) ^ k ≤ _)
          hunit

/-- Sharp-normalized local mass at an actual active center. The same finite
chart and actual trajectory supply the comparison; the center need not lie
in the Dini sublevel. -/
theorem sphericalHausdorffMeasure_limitMap_local_dini_level_le_at_active_center
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000)
    (hquad : 32 * squashDistortionBound M₁ M₂ * δ ^ 2 ≤ 1)
    (m : ℕ) {x : E} {r : ℝ} (hr : 0 < r)
    (hball : ball x r ⊆ ball (0 : E) 1)
    (hcoarse : 200 * r ≤ 2 * (1 / 1000 : ℝ) ^ m)
    (hcoarse_upper : 2 * (1 / 1000 : ℝ) ^ m < 200000 * r)
    (hxrange : x ∈ range (d.limitMap hF))
    (hcx : c x ≤ 2 * (1 / 1000 : ℝ) ^ m)
    (B : ℝ≥0) :
    let Ψ := 400 * (graphBound M₁ M₂ : ℝ) * δ / (1 - (1 / 1000 : ℝ)) +
      4096 * (squashDistortionBound M₁ M₂ : ℝ) * (δ : ℝ) ^ 2 +
      128 * (squashDistortionBound M₁ M₂ : ℝ) *
        (8 ^ 10 / Real.log (3 / 2 : ℝ)) * B
    let Λ : ℝ≥0 := Real.toNNReal (Real.exp Ψ)
    (Measure.sphericalHausdorffMeasure k : Measure E)
      (range (d.limitMap hF) ∩ ball x r ∩ {y |
        (∫⁻ s in Icc (c y) (2 * r),
          coherenceError (ball 0 1) c L y s ((10 : ℝ) ^ 13) ^ 2
            ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) ≤ B}) ≤
      ((1 + graphBound M₁ M₂ * δ : ℝ≥0) : ℝ≥0∞) ^ k *
        (Λ : ℝ≥0∞) ^ (2 * k) * ENNReal.ofReal r ^ k := by
  classical
  obtain ⟨a₀, ha₀x⟩ := hxrange
  have ha₀ : d.limitMap hF a₀ ∈ ball x r := by
    rw [ha₀x]
    exact mem_ball_self hr
  have hca₀ : c (d.limitMap hF a₀) ≤ 2 * (1 / 1000 : ℝ) ^ m := by
    rw [ha₀x]
    exact hcx
  apply d.sphericalHausdorffMeasure_local_dini_level_le_of_anchor hF
    hsmall hquad m hr hball hcoarse hcoarse_upper a₀ ha₀ hca₀ B r hr
  intro z hz
  rw [ha₀x]
  exact hz.1.2


end Reifenberg.CutoffData
end

open Set Metric EuclideanGeometry MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace Reifenberg.CutoffData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {c : E → ℝ} {M₁ M₂ : ℝ≥0} (d : CutoffData c M₁ M₂)
  {k : ℕ} {δ : ℝ≥0} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)

/-- Spherical mass upper bound inside the actual positive-cutoff graph.
Rank zero is included. The upper radius is the proved chart radius c(x)/100. -/
theorem sphericalHausdorffMeasure_limitMap_inter_ball_le_of_below_cutoff
    {x : E} (hx : x ∈ ball (0 : E) 1) (hxrange : x ∈ range (d.limitMap hF))
    {r : ℝ} (hr : 0 < r) (hcr : r ≤ c x / 100) :
    let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
    let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
    let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
    let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
    let B₁ := F B₀
    let B₂ := F B₁
    B₂ * δ ≤ 1 / 100000 →
      (Measure.sphericalHausdorffMeasure k : Measure E)
        (range (d.limitMap hF) ∩ ball x r) ≤
      (2 : ℝ≥0∞) ^ k * ENNReal.ofReal r ^ k *
        (Measure.hausdorffMeasure (k : ℝ) :
          Measure (EuclideanSpace ℝ (Fin k))) (ball 0 1) := by
  classical
  let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
  let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
  let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
  let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
  let B₁ := F B₀
  let B₂ := F B₁
  dsimp only
  intro hreg
  have hc : 0 < c x := by linarith
  let ρ : ℝ := c x / 100
  let σ : ℝ := min ((101 / 100 : ℝ) * c x) ((c x + 2) / 2)
  have hc2 := (hF.cutoff_bounds x hx).2
  have hcσ : c x < σ := lt_min (by linarith) (by linarith)
  have hσ2 : σ < 2 := (min_le_right _ _).trans_lt (by linarith)
  let Q := L x σ
  let P := Q.direction
  let : NormedSpace ℝ P := P.normedSpace
  let : NormedSpace ℝ Pᗮ := Pᗮ.normedSpace
  let : Nonempty Q := by
    obtain ⟨z, hz, _⟩ := hF.intersects x hx σ (hc.trans hcσ) hcσ.le hσ2.le
    exact ⟨⟨z, hz⟩⟩
  have hdim : Module.finrank ℝ P = k :=
    (hF.dimension x hx σ (hc.trans hcσ) hcσ.le hσ2.le).2
  let q : E := orthogonalProjection Q x
  let slope : ℝ≥0 := 200 * B₂ * δ
  obtain ⟨g, _hg, _hinc, hclip, hcenter, hgSlope⟩ :=
    d.range_limitMap_exists_lipschitz_graph_at_positive_cutoff hF hx hxrange hc hreg
  let U : Set P := ball 0 ρ
  let G : P → E := fun v => q + (v : E) + (g v : E)
  change G 0 = x at hcenter
  change LipschitzOnWith slope g U at hgSlope
  have hslope : slope ≤ 1 := by
    have hB₂δ : (B₂ : ℝ) * δ ≤ 1 / 100000 := by exact_mod_cast hreg
    apply NNReal.coe_le_coe.mp
    change (200 * (B₂ : ℝ)) * δ ≤ (1 : ℝ)
    nlinarith only [hB₂δ]
  have hgLip : LipschitzOnWith 1 g U := hgSlope.weaken hslope
  have hclipr : range (d.limitMap hF) ∩ ball x r ⊆ G '' U := by
    intro z hz
    have hzρ : z ∈ range (d.limitMap hF) ∩ ball x ρ :=
      ⟨hz.1, ball_subset_ball hcr hz.2⟩
    rw [hclip] at hzρ
    exact hzρ.1
  have hmass := P.hausdorffMeasure_inter_ball_normalGraph_le q hgLip k 0 r
    (T := range (d.limitMap hF)) (by
      change range (d.limitMap hF) ∩ ball (G 0) r ⊆ G '' U
      rw [hcenter]
      exact hclipr)
  change (Measure.hausdorffMeasure (k : ℝ) : Measure E)
    (range (d.limitMap hF) ∩ ball (G 0) r) ≤ _ at hmass
  rw [hcenter] at hmass
  have hscale : (Measure.hausdorffMeasure (k : ℝ) : Measure P) (ball 0 r) =
      ENNReal.ofReal r ^ k *
        (Measure.hausdorffMeasure (k : ℝ) :
          Measure (EuclideanSpace ℝ (Fin k))) (ball 0 1) := by
    have hparameter := Measure.hausdorffMeasure_ball_eq_euclidean (F := P) (0 : P) r
    rw [hdim] at hparameter
    rw [hparameter]
    simpa only [finrank_euclideanSpace_fin, ENNReal.ofReal_pow hr.le] using
      (Measure.hausdorffMeasure
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) : ℝ) :
          Measure (EuclideanSpace ℝ (Fin k))).addHaar_ball_of_pos 0 hr
  calc
    (Measure.sphericalHausdorffMeasure k : Measure E)
        (range (d.limitMap hF) ∩ ball x r) ≤
      (Measure.hausdorffMeasure (k : ℝ) : Measure E)
        (range (d.limitMap hF) ∩ ball x r) :=
      Measure.sphericalHausdorffMeasure_le_hausdorffMeasure k _
    _ ≤ (2 : ℝ≥0∞) ^ k *
        (Measure.hausdorffMeasure (k : ℝ) : Measure P) (ball 0 r) := by
      simpa only [show (1 + 1 : ℝ≥0) = 2 by norm_num,
        ENNReal.coe_ofNat] using hmass
    _ = _ := by rw [hscale, mul_assoc]

end Reifenberg.CutoffData
end

open Set Metric MeasureTheory
open scoped NNReal ENNReal Topology
noncomputable section

namespace Reifenberg.CutoffData
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k δ c L)

/-- A common coarse scale for the rough and centered local estimates. -/
private theorem exists_local_dini_coarse_stage {r : ℝ} (hr : 0 < r)
    (hrsmall : r ≤ 1 / 100) :
    ∃ m : ℕ, 200 * r ≤ 2 * (1 / 1000 : ℝ) ^ m ∧
      2 * (1 / 1000 : ℝ) ^ m < 200000 * r := by
  obtain ⟨m, hmlo, hmhi⟩ := exists_nat_pow_near_of_lt_one
    (by positivity : 0 < 100 * r) (by linarith : 100 * r ≤ 1)
    (by norm_num : (0 : ℝ) < 1 / 1000) (by norm_num : (1 / 1000 : ℝ) < 1)
  refine ⟨m, by linarith, ?_⟩
  rw [pow_succ] at hmlo
  linarith

/-- The existing trajectory budget also bounds the scalar error tolerance. -/
private theorem local_dini_delta_le_quarter {M₁ M₂ δ : ℝ≥0}
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000) : (δ : ℝ) ≤ 1 / 4 := by
  have hs : (δ : ℝ) ≤ 1 / 100000 := by
    exact_mod_cast Reifenberg.le_of_graphBound_mul_le hsmall
  exact hs.trans (by norm_num)

/-- Both exponent comparisons used in the uniform radius argument. The
active restart and the fixed positive tail have the same final coefficient. -/
private theorem local_dini_uniform_exponent_bounds {A K : ℝ}
    (hA : 0 ≤ A) (hK : 0 ≤ K) (δ b : ℝ≥0) (hδ : (δ : ℝ) ≤ 1) :
    let U := 400 * A / (1 - (1 / 1000 : ℝ))
    let V := 128 * K * (8 ^ 10 / Real.log (3 / 2 : ℝ))
    let C₀ := U + V
    let C₁ := (C₀ + 4096 * K) * (1 + 16 * Real.log 100)
    0 ≤ C₁ ∧
      (400 * A * δ / (1 - (1 / 1000 : ℝ)) +
        4096 * K * (δ : ℝ) ^ 2 + V * b ≤ C₁ * ((δ : ℝ) + b)) ∧
      C₀ * ((δ : ℝ) + b + 16 * (δ : ℝ) ^ 2 * Real.log 100) ≤
        C₁ * ((δ : ℝ) + b) := by
  let U := 400 * A / (1 - (1 / 1000 : ℝ))
  let V := 128 * K * (8 ^ 10 / Real.log (3 / 2 : ℝ))
  let C₀ := U + V
  let C₁ := (C₀ + 4096 * K) * (1 + 16 * Real.log 100)
  change 0 ≤ C₁ ∧
    (400 * A * δ / (1 - (1 / 1000 : ℝ)) +
      4096 * K * (δ : ℝ) ^ 2 + V * b ≤ C₁ * ((δ : ℝ) + b)) ∧
    C₀ * ((δ : ℝ) + b + 16 * (δ : ℝ) ^ 2 * Real.log 100) ≤
      C₁ * ((δ : ℝ) + b)
  have hlog : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hlog100 : 0 ≤ Real.log (100 : ℝ) := Real.log_nonneg (by norm_num)
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hC₀ : 0 ≤ C₀ := add_nonneg hU hV
  have hbase : 0 ≤ C₀ + 4096 * K := by positivity
  have hC₁base : C₀ + 4096 * K ≤ C₁ := by
    dsimp only [C₁]
    nlinarith only [mul_nonneg hbase hlog100]
  have hδsq : (δ : ℝ) ^ 2 ≤ δ := by
    nlinarith only [δ.coe_nonneg, hδ]
  refine ⟨hbase.trans hC₁base, ?_, ?_⟩
  · have hq := mul_le_mul_of_nonneg_left hδsq (show 0 ≤ 4096 * K by positivity)
    calc
      400 * A * δ / (1 - (1 / 1000 : ℝ)) +
          4096 * K * (δ : ℝ) ^ 2 + V * b =
          U * δ + 4096 * K * (δ : ℝ) ^ 2 + V * b := by
        dsimp only [U]
        ring
      _ ≤ (C₀ + 4096 * K) * ((δ : ℝ) + b) := by
        dsimp only [C₀]
        nlinarith only [hq, mul_nonneg hU b.coe_nonneg,
          mul_nonneg hV δ.coe_nonneg,
          mul_nonneg (show 0 ≤ 4096 * K by positivity) b.coe_nonneg]
      _ ≤ C₁ * ((δ : ℝ) + b) :=
        mul_le_mul_of_nonneg_right hC₁base (add_nonneg δ.coe_nonneg b.coe_nonneg)
  · have hinner : (δ : ℝ) + b + 16 * (δ : ℝ) ^ 2 * Real.log 100 ≤
        (1 + 16 * Real.log 100) * ((δ : ℝ) + b) := by
      have hs := mul_le_mul_of_nonneg_right hδsq
        (show 0 ≤ 16 * Real.log 100 by positivity)
      nlinarith only [hs, mul_nonneg hlog100 b.coe_nonneg]
    have hcoeff : C₀ * (1 + 16 * Real.log 100) ≤ C₁ := by
      exact mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (show 0 ≤ 4096 * K by positivity))
        (by positivity : 0 ≤ 1 + 16 * Real.log 100)
    calc
      C₀ * ((δ : ℝ) + b + 16 * (δ : ℝ) ^ 2 * Real.log 100) ≤
          C₀ * ((1 + 16 * Real.log 100) * ((δ : ℝ) + b)) :=
        mul_le_mul_of_nonneg_left hinner hC₀
      _ = (C₀ * (1 + 16 * Real.log 100)) * ((δ : ℝ) + b) := by ring
      _ ≤ C₁ * ((δ : ℝ) + b) :=
        mul_le_mul_of_nonneg_right hcoeff (add_nonneg δ.coe_nonneg b.coe_nonneg)

omit [MeasurableSpace E] [BorelSpace E] in
/-- The genuine local extended integral controls the full one above a fixed
positive radius. This is independent of mass or level measurability. -/
private theorem local_dini_level_subset_full_level_of_large_radius
    (hδ : (δ : ℝ) ≤ 1 / 4) {x : E} {r : ℝ} (hrlarge : 1 / 100 < r)
    (hball : ball x r ⊆ ball (0 : E) 1) (b : ℝ≥0) :
    range (d.limitMap hF) ∩ ball x r ∩ {y |
      (∫⁻ s in Icc (c y) (2 * r),
        coherenceError (ball 0 1) c L y s ((10 : ℝ) ^ 13) ^ 2
          ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) ≤ b} ⊆
      range (d.limitMap hF) ∩ ball x r ∩ {y |
        (∫⁻ s in Icc (c y) 2,
          coherenceError (ball 0 1) c L y s ((10 : ℝ) ^ 13) ^ 2
            ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) ≤
          b + Real.toNNReal (16 * (δ : ℝ) ^ 2 * Real.log 100)} := by
  let R : ℝ := min (2 * r) 2
  have hRlo : (1 / 50 : ℝ) < R := lt_min (by linarith) (by norm_num)
  have hR : 0 < R := (by norm_num : (0 : ℝ) < 1 / 50).trans hRlo
  have hR2 : R ≤ 2 := min_le_right _ _
  have hRlocal : R ≤ 2 * r := min_le_left _ _
  have hlogR : Real.log (2 / R) ≤ Real.log 100 := by
    apply Real.log_le_log (by positivity : 0 < 2 / R)
    apply (div_le_iff₀ hR).mpr
    linarith
  intro y hy
  refine ⟨hy.1, ?_⟩
  have htail := hF.lintegral_sq_coherenceError_le_local_add_log_tail hδ
    (hball hy.1.2) (by norm_num : (10 : ℝ) ≤ (10 : ℝ) ^ 13) le_rfl hR hR2
  have hloc : (∫⁻ s in Icc (c y) R,
      coherenceError (ball 0 1) c L y s ((10 : ℝ) ^ 13) ^ 2
        ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) ≤
      ∫⁻ s in Icc (c y) (2 * r),
        coherenceError (ball 0 1) c L y s ((10 : ℝ) ^ 13) ^ 2
          ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹)) :=
    lintegral_mono_set (fun _ hs => ⟨hs.1, hs.2.trans hRlocal⟩)
  change _ ≤ (b : ℝ≥0∞) + ENNReal.ofReal (16 * (δ : ℝ) ^ 2 * Real.log 100)
  exact htail.trans (add_le_add (hloc.trans hy.2)
    (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hlogR (by positivity))))


/-- The actual stopped graph gives an upper spherical mass bound with its
unrounded slope coefficient. The sharp image theorem is applied on the
actual parameter plane, whose dimension is k. Rank zero is included. -/
theorem sphericalHausdorffMeasure_limitMap_inter_ball_le_sharp_of_below_cutoff
    {x : E} (hxrange : x ∈ range (d.limitMap hF))
    {r : ℝ} (hr : 0 < r) (hball : ball x r ⊆ ball (0 : E) 1)
    (hcr : r ≤ c x / 100) :
    let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
    let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
    let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
    let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
    let B₁ := F B₀
    let B₂ := F B₁
    B₂ * δ ≤ 1 / 100000 →
      (Measure.sphericalHausdorffMeasure k : Measure E)
        (range (d.limitMap hF) ∩ ball x r) ≤
      ((1 + 200 * B₂ * δ : ℝ≥0) : ℝ≥0∞) ^ k * ENNReal.ofReal r ^ k := by
  classical
  let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
  let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
  let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
  let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
  let B₁ := F B₀
  let B₂ := F B₁
  dsimp only
  intro hreg
  have hx : x ∈ ball (0 : E) 1 := hball (mem_ball_self hr)
  have hc : 0 < c x := by linarith
  let ρ : ℝ := c x / 100
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  let σ : ℝ := min ((101 / 100 : ℝ) * c x) ((c x + 2) / 2)
  have hc2 := (hF.cutoff_bounds x hx).2
  have hcσ : c x < σ := lt_min (by linarith) (by linarith)
  have hσ2 : σ < 2 := (min_le_right _ _).trans_lt (by linarith)
  let Q := L x σ
  let P := Q.direction
  let : NormedSpace ℝ P := P.normedSpace
  let : NormedSpace ℝ Pᗮ := Pᗮ.normedSpace
  let : Nonempty Q := by
    obtain ⟨z, hz, _⟩ := hF.intersects x hx σ (hc.trans hcσ) hcσ.le hσ2.le
    exact ⟨⟨z, hz⟩⟩
  have hdim : Module.finrank ℝ P = k :=
    (hF.dimension x hx σ (hc.trans hcσ) hcσ.le hσ2.le).2
  let q : E := orthogonalProjection Q x
  let K : ℝ≥0 := 200 * B₂ * δ
  obtain ⟨g, _hg, _hinc, hclip, hcenter, hgLip⟩ :=
    d.range_limitMap_exists_lipschitz_graph_at_positive_cutoff hF hx hxrange hc hreg
  let U : Set P := ball 0 ρ
  let G : P → E := fun v => q + (v : E) + (g v : E)
  change G 0 = x at hcenter
  change LipschitzOnWith K g U at hgLip
  have hclipr : range (d.limitMap hF) ∩ ball x r ⊆ G '' U := by
    intro z hz
    have hzρ : z ∈ range (d.limitMap hF) ∩ ball x ρ :=
      ⟨hz.1, ball_subset_ball hcr hz.2⟩
    rw [hclip] at hzρ
    exact hzρ.1
  have hparameters : range (d.limitMap hF) ∩ ball x r ⊆ G '' ball (0 : P) r := by
    intro z hz
    obtain ⟨v, _hv, hvz⟩ := hclipr hz
    refine ⟨v, ?_, hvz⟩
    rw [mem_ball, dist_zero_right]
    have hh := Q.norm_tangent_le_dist_graph_point x v (g v)
    change ‖v‖ ≤ dist (G v) x at hh
    have hh' : ‖v‖ ≤ dist (G v) (G 0) := by
      simpa only [hcenter] using hh
    have hz' : G v ∈ ball (G 0) r := by
      rw [hcenter, hvz]
      exact hz.2
    exact hh'.trans_lt hz'
  have hparamsub : ball (0 : P) r ⊆ U := ball_subset_ball hcr
  have hGLip : LipschitzOnWith (1 + K) G (ball (0 : P) r) :=
    (P.lipschitzOnWith_normalGraph q hgLip).mono hparamsub
  have himage :
      (Measure.sphericalHausdorffMeasure k : Measure E) (G '' ball (0 : P) r) ≤
      ((1 + K : ℝ≥0) : ℝ≥0∞) ^ k *
        (Measure.sphericalHausdorffMeasure k : Measure P) (ball 0 r) := by
    simpa only [hdim] using hGLip.sphericalHausdorffMeasure_image_le
  have hballmass : (Measure.sphericalHausdorffMeasure k : Measure P) (ball 0 r) =
      ENNReal.ofReal r ^ k := by
    simpa only [hdim] using Measure.sphericalHausdorffMeasure_ball (0 : P) hr
  calc
    (Measure.sphericalHausdorffMeasure k : Measure E)
        (range (d.limitMap hF) ∩ ball x r) ≤
      (Measure.sphericalHausdorffMeasure k : Measure E) (G '' ball (0 : P) r) :=
      measure_mono hparameters
    _ ≤ ((1 + K : ℝ≥0) : ℝ≥0∞) ^ k *
        (Measure.sphericalHausdorffMeasure k : Measure P) (ball 0 r) := himage
    _ = _ := by rw [hballmass]

/-- A rough uniform local sublevel mass bound for the SAME actual limit range.
The actual local extended integral has upper endpoint 2r. The sole stopping
budget supplies both the trajectory and stopped-chart inputs. -/
theorem sphericalHausdorffMeasure_limitMap_local_dini_level_le
    (hreg :
      let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
      let B₁ := F B₀
      let B₂ := F B₁
      B₂ * δ ≤ 1 / 100000)
    {x : E} {r : ℝ} (hr : 0 < r) (hball : ball x r ⊆ ball (0 : E) 1)
    (b : ℝ≥0) :
    let C₀ := 400 * (graphBound M₁ M₂ : ℝ) / (1 - (1 / 1000 : ℝ)) +
      128 * (squashDistortionBound M₁ M₂ : ℝ) * (8 ^ 10 / Real.log (3 / 2 : ℝ))
    let C₁ := (C₀ + 4096 * (squashDistortionBound M₁ M₂ : ℝ)) *
      (1 + 16 * Real.log 100)
    let Λ : ℝ≥0 := Real.toNNReal (Real.exp (C₁ * ((δ : ℝ) + b)))
    (Measure.sphericalHausdorffMeasure k : Measure E)
      (range (d.limitMap hF) ∩ ball x r ∩ {y |
        (∫⁻ s in Icc (c y) (2 * r),
          coherenceError (ball 0 1) c L y s ((10 : ℝ) ^ 13) ^ 2
            ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) ≤ b}) ≤
      (Λ : ℝ≥0∞) ^ (2 * k) * ENNReal.ofReal (4 * r) ^ k *
        (Measure.hausdorffMeasure (k : ℝ) :
          Measure (EuclideanSpace ℝ (Fin k))) (ball 0 1) := by
  classical
  have hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000 :=
    (mul_le_mul_of_nonneg_right (graphBound_le_two_stopping_steps M₁ M₂)
      (show 0 ≤ δ from zero_le)).trans hreg
  have hquad : 32 * squashDistortionBound M₁ M₂ * δ ^ 2 ≤ 1 :=
    Reifenberg.quadratic_budget_of_stopping_graph_bound M₁ M₂ δ hreg
  let A : ℝ := graphBound M₁ M₂
  let K : ℝ := squashDistortionBound M₁ M₂
  let U : ℝ := 400 * A / (1 - (1 / 1000 : ℝ))
  let V : ℝ := 128 * K * (8 ^ 10 / Real.log (3 / 2 : ℝ))
  let C₀ := U + V
  let C₁ := (C₀ + 4096 * K) * (1 + 16 * Real.log 100)
  let Λ : ℝ≥0 := Real.toNNReal (Real.exp (C₁ * ((δ : ℝ) + b)))
  let μ : Measure E := Measure.sphericalHausdorffMeasure k
  let ν : Measure (EuclideanSpace ℝ (Fin k)) := Measure.hausdorffMeasure (k : ℝ)
  let I : E → ℝ≥0∞ := fun y => ∫⁻ s in Icc (c y) (2 * r),
    coherenceError (ball 0 1) c L y s ((10 : ℝ) ^ 13) ^ 2
      ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))
  let T := range (d.limitMap hF) ∩ ball x r ∩ {y | I y ≤ b}
  change μ T ≤ (Λ : ℝ≥0∞) ^ (2 * k) * ENNReal.ofReal (4 * r) ^ k * ν (ball 0 1)
  have hδ : (δ : ℝ) ≤ 1 / 4 := local_dini_delta_le_quarter hsmall
  have hlog100 : 0 ≤ Real.log (100 : ℝ) := Real.log_nonneg (by norm_num)
  obtain ⟨hC₁, hactiveExponent, hfullExponent⟩ :=
    local_dini_uniform_exponent_bounds
      (show 0 ≤ A from (graphBound M₁ M₂).coe_nonneg)
      (show 0 ≤ K from (squashDistortionBound M₁ M₂).coe_nonneg)
      δ b (hδ.trans (by norm_num))
  have hΛone : (1 : ℝ≥0∞) ≤ Λ := by
    apply ENNReal.coe_le_coe.mpr
    apply NNReal.coe_le_coe.mp
    rw [NNReal.coe_one, show (Λ : ℝ) = Real.exp (C₁ * ((δ : ℝ) + b)) from
      Real.coe_toNNReal _ (Real.exp_pos _).le]
    simpa only [Real.exp_zero] using
      (Real.exp_le_exp.mpr (mul_nonneg hC₁ (add_nonneg δ.coe_nonneg b.coe_nonneg)))
  by_cases hrsmall : r ≤ 1 / 100
  · by_cases hT : T.Nonempty
    · obtain ⟨y₀, hy₀⟩ := hT
      obtain ⟨a₀, ha₀⟩ := hy₀.1.1
      have hx₀ : y₀ ∈ ball (0 : E) 1 := hball hy₀.1.2
      obtain ⟨m, hcoarse, hcoarse_upper⟩ := exists_local_dini_coarse_stage hr hrsmall
      by_cases hc : c y₀ ≤ 2 * (1 / 1000 : ℝ) ^ m
      · let Ψ := 400 * A * δ / (1 - (1 / 1000 : ℝ)) +
          4096 * K * (δ : ℝ) ^ 2 + V * b
        let Λ₀ : ℝ≥0 := Real.toNNReal (Real.exp Ψ)
        have hΨ : Ψ ≤ C₁ * ((δ : ℝ) + b) := hactiveExponent
        have hΛ : (Λ₀ : ℝ≥0∞) ≤ Λ :=
          ENNReal.coe_le_coe.mpr (Real.toNNReal_mono (Real.exp_le_exp.mpr hΨ))
        have hmass := d.sphericalHausdorffMeasure_limitMap_local_dini_level_le_of_coarse_stage
          hF hsmall hquad m hr hball hcoarse hcoarse_upper a₀
          (by rw [ha₀]; exact hy₀.1.2) (by rw [ha₀]; exact hc) b
        change μ T ≤ (Λ₀ : ℝ≥0∞) ^ (2 * k) * ENNReal.ofReal (4 * r) ^ k *
          ν (ball 0 1) at hmass
        apply hmass.trans
        exact mul_le_mul' (mul_le_mul' (pow_le_pow_left' hΛ (2 * k)) le_rfl) le_rfl
      · have hcr : 2 * r ≤ c y₀ / 100 := by
          linarith [lt_of_not_ge hc]
        have hsub : T ⊆ range (d.limitMap hF) ∩ ball y₀ (2 * r) := by
          intro y hy
          refine ⟨hy.1.1, ?_⟩
          change dist y y₀ < 2 * r
          calc
            dist y y₀ ≤ dist y x + dist x y₀ := dist_triangle _ _ _
            _ < r + r := add_lt_add hy.1.2 (by simpa only [mem_ball, dist_comm] using hy₀.1.2)
            _ = 2 * r := by ring
        have hmass := d.sphericalHausdorffMeasure_limitMap_inter_ball_le_of_below_cutoff
          hF hx₀ hy₀.1.1 (by positivity : 0 < 2 * r) hcr hreg
        change μ (range (d.limitMap hF) ∩ ball y₀ (2 * r)) ≤
          (2 : ℝ≥0∞) ^ k * ENNReal.ofReal (2 * r) ^ k * ν (ball 0 1) at hmass
        calc
          μ T ≤ μ (range (d.limitMap hF) ∩ ball y₀ (2 * r)) := measure_mono hsub
          _ ≤ (2 : ℝ≥0∞) ^ k * ENNReal.ofReal (2 * r) ^ k * ν (ball 0 1) := hmass
          _ = ENNReal.ofReal (4 * r) ^ k * ν (ball 0 1) := by
            have hrad : ENNReal.ofReal (4 * r) =
                (2 : ℝ≥0∞) * ENNReal.ofReal (2 * r) := by
              rw [show 4 * r = 2 * (2 * r) by ring,
                ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
            rw [hrad, mul_pow]
          _ ≤ (Λ : ℝ≥0∞) ^ (2 * k) * ENNReal.ofReal (4 * r) ^ k * ν (ball 0 1) := by
            simpa only [one_pow, one_mul, mul_assoc] using
              mul_le_mul' (pow_le_pow_left' hΛone (2 * k))
                (le_rfl : ENNReal.ofReal (4 * r) ^ k * ν (ball 0 1) ≤ _)
    · rw [Set.not_nonempty_iff_eq_empty.mp hT, measure_empty]
      exact zero_le
  · let β : ℝ := 16 * (δ : ℝ) ^ 2 * Real.log 100
    have hβ : 0 ≤ β := by dsimp [β]; positivity
    let B : ℝ≥0 := b + Real.toNNReal β
    have hB : (B : ℝ) = b + β := by
      simp only [B, NNReal.coe_add, Real.coe_toNNReal _ hβ]
    have hsub : T ⊆ range (d.limitMap hF) ∩ ball x r ∩ {y |
        (∫⁻ s in Icc (c y) 2,
          coherenceError (ball 0 1) c L y s ((10 : ℝ) ^ 13) ^ 2
            ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) ≤ B} :=
      d.local_dini_level_subset_full_level_of_large_radius hF hδ
        (lt_of_not_ge hrsmall) hball b
    have hexp : C₀ * ((δ : ℝ) + B) ≤ C₁ * ((δ : ℝ) + b) := by
      rw [hB]
      have hh : C₀ * ((δ : ℝ) + b + β) ≤ C₁ * ((δ : ℝ) + b) := hfullExponent
      simpa only [add_assoc] using hh
    let Λ₀ : ℝ≥0 := Real.toNNReal (Real.exp (C₀ * ((δ : ℝ) + B)))
    have hΛ : (Λ₀ : ℝ≥0∞) ≤ Λ :=
      ENNReal.coe_le_coe.mpr (Real.toNNReal_mono (Real.exp_le_exp.mpr hexp))
    have hmass := d.sphericalHausdorffMeasure_limitMap_dini_level_le
      hF hsmall hquad hr hball B
    change μ (range (d.limitMap hF) ∩ ball x r ∩ {y |
      (∫⁻ s in Icc (c y) 2,
        coherenceError (ball 0 1) c L y s ((10 : ℝ) ^ 13) ^ 2
          ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) ≤ B}) ≤
      (Λ₀ : ℝ≥0∞) ^ (2 * k) * ENNReal.ofReal (2 * r) ^ k * ν (ball 0 1) at hmass
    apply (measure_mono hsub).trans (hmass.trans ?_)
    exact mul_le_mul'
      (mul_le_mul' (pow_le_pow_left' hΛ (2 * k))
        (pow_le_pow_left' (ENNReal.ofReal_le_ofReal (by linarith : 2 * r ≤ 4 * r)) k))
      le_rfl


/-- The same actual limit carrier has a sharp-normalized local sublevel bound
in every positive-radius interior ball centered on the carrier. The center
need not belong to the Dini sublevel. The sole construction premise is the
existing two-transition stopping budget. Rank zero and cutoff zero remain. -/
theorem sphericalHausdorffMeasure_limitMap_local_dini_level_le_of_mem_range
    (hreg :
      let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
      let B₁ := F B₀
      let B₂ := F B₁
      B₂ * δ ≤ 1 / 100000)
    {x : E} (hxrange : x ∈ range (d.limitMap hF))
    {r : ℝ} (hr : 0 < r) (hball : ball x r ⊆ ball (0 : E) 1)
    (b : ℝ≥0) :
    let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
    let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
    let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
    let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
    let B₁ := F B₀
    let B₂ := F B₁
    let C₀ := 400 * (graphBound M₁ M₂ : ℝ) / (1 - (1 / 1000 : ℝ)) +
      128 * (squashDistortionBound M₁ M₂ : ℝ) * (8 ^ 10 / Real.log (3 / 2 : ℝ))
    let C₁ := (C₀ + 4096 * (squashDistortionBound M₁ M₂ : ℝ)) *
      (1 + 16 * Real.log 100)
    let Λ : ℝ≥0 := Real.toNNReal (Real.exp (C₁ * ((δ : ℝ) + b)))
    (Measure.sphericalHausdorffMeasure k : Measure E)
      (range (d.limitMap hF) ∩ ball x r ∩ {y |
        (∫⁻ s in Icc (c y) (2 * r),
          coherenceError (ball 0 1) c L y s ((10 : ℝ) ^ 13) ^ 2
            ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) ≤ b}) ≤
      ((1 + 200 * B₂ * δ : ℝ≥0) : ℝ≥0∞) ^ k *
        (Λ : ℝ≥0∞) ^ (2 * k) * ENNReal.ofReal r ^ k := by
  classical
  let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
  let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
  let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
  let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
  let B₁ := F B₀
  let B₂ := F B₁
  let Γ : ℝ≥0 := 1 + 200 * B₂ * δ
  have hGB : graphBound M₁ M₂ ≤ B₂ := graphBound_le_two_stopping_steps M₁ M₂
  have hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000 :=
    (mul_le_mul_of_nonneg_right hGB (show 0 ≤ δ from zero_le)).trans hreg
  have hquad : 32 * squashDistortionBound M₁ M₂ * δ ^ 2 ≤ 1 :=
    Reifenberg.quadratic_budget_of_stopping_graph_bound M₁ M₂ δ hreg
  have hΓone : (1 : ℝ≥0∞) ≤ Γ := by
    apply ENNReal.coe_le_coe.mpr
    change (1 : ℝ≥0) ≤ 1 + 200 * B₂ * δ
    exact le_add_of_nonneg_right zero_le
  have hgraph : ((1 + graphBound M₁ M₂ * δ : ℝ≥0) : ℝ≥0∞) ≤ Γ := by
    have hB : B₂ ≤ 200 * B₂ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (show (1 : ℝ≥0) ≤ 200 by norm_num) (show 0 ≤ B₂ from zero_le)
    apply ENNReal.coe_le_coe.mpr
    change (1 + graphBound M₁ M₂ * δ : ℝ≥0) ≤ 1 + 200 * B₂ * δ
    exact add_le_add_right
      (mul_le_mul_of_nonneg_right (hGB.trans hB) (show 0 ≤ δ from zero_le)) 1
  let A : ℝ := graphBound M₁ M₂
  let K : ℝ := squashDistortionBound M₁ M₂
  let U : ℝ := 400 * A / (1 - (1 / 1000 : ℝ))
  let V : ℝ := 128 * K * (8 ^ 10 / Real.log (3 / 2 : ℝ))
  let C₀ := U + V
  let C₁ := (C₀ + 4096 * K) * (1 + 16 * Real.log 100)
  let Λ : ℝ≥0 := Real.toNNReal (Real.exp (C₁ * ((δ : ℝ) + b)))
  let μ : Measure E := Measure.sphericalHausdorffMeasure k
  let I : E → ℝ≥0∞ := fun y => ∫⁻ s in Icc (c y) (2 * r),
    coherenceError (ball 0 1) c L y s ((10 : ℝ) ^ 13) ^ 2
      ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))
  let T := range (d.limitMap hF) ∩ ball x r ∩ {y | I y ≤ b}
  change μ T ≤ (Γ : ℝ≥0∞) ^ k * (Λ : ℝ≥0∞) ^ (2 * k) * ENNReal.ofReal r ^ k
  have hδ : (δ : ℝ) ≤ 1 / 4 := local_dini_delta_le_quarter hsmall
  have hlog100 : 0 ≤ Real.log (100 : ℝ) := Real.log_nonneg (by norm_num)
  obtain ⟨hC₁, hactiveExponent, hfullExponent⟩ :=
    local_dini_uniform_exponent_bounds
      (show 0 ≤ A from (graphBound M₁ M₂).coe_nonneg)
      (show 0 ≤ K from (squashDistortionBound M₁ M₂).coe_nonneg)
      δ b (hδ.trans (by norm_num))
  have hΛone : (1 : ℝ≥0∞) ≤ Λ := by
    apply ENNReal.coe_le_coe.mpr
    apply NNReal.coe_le_coe.mp
    rw [NNReal.coe_one, show (Λ : ℝ) = Real.exp (C₁ * ((δ : ℝ) + b)) from
      Real.coe_toNNReal _ (Real.exp_pos _).le]
    simpa only [Real.exp_zero] using
      (Real.exp_le_exp.mpr (mul_nonneg hC₁ (add_nonneg δ.coe_nonneg b.coe_nonneg)))
  by_cases hrsmall : r ≤ 1 / 100
  · obtain ⟨m, hcoarse, hcoarse_upper⟩ := exists_local_dini_coarse_stage hr hrsmall
    by_cases hc : c x ≤ 2 * (1 / 1000 : ℝ) ^ m
    · let Ψ := 400 * A * δ / (1 - (1 / 1000 : ℝ)) +
        4096 * K * (δ : ℝ) ^ 2 + V * b
      let Λ₀ : ℝ≥0 := Real.toNNReal (Real.exp Ψ)
      have hΨ : Ψ ≤ C₁ * ((δ : ℝ) + b) := hactiveExponent
      have hΛ : (Λ₀ : ℝ≥0∞) ≤ Λ :=
        ENNReal.coe_le_coe.mpr (Real.toNNReal_mono (Real.exp_le_exp.mpr hΨ))
      have hmass := d.sphericalHausdorffMeasure_limitMap_local_dini_level_le_at_active_center
        hF hsmall hquad m hr hball hcoarse hcoarse_upper hxrange hc b
      change μ T ≤ ((1 + graphBound M₁ M₂ * δ : ℝ≥0) : ℝ≥0∞) ^ k *
        (Λ₀ : ℝ≥0∞) ^ (2 * k) * ENNReal.ofReal r ^ k at hmass
      apply hmass.trans
      exact mul_le_mul'
        (mul_le_mul' (pow_le_pow_left' hgraph k) (pow_le_pow_left' hΛ (2 * k))) le_rfl
    · have hcr : r ≤ c x / 100 := by linarith [lt_of_not_ge hc]
      have hmass := d.sphericalHausdorffMeasure_limitMap_inter_ball_le_sharp_of_below_cutoff
        hF hxrange hr hball hcr hreg
      change μ (range (d.limitMap hF) ∩ ball x r) ≤
        (Γ : ℝ≥0∞) ^ k * ENNReal.ofReal r ^ k at hmass
      calc
        μ T ≤ μ (range (d.limitMap hF) ∩ ball x r) := measure_mono inter_subset_left
        _ ≤ (Γ : ℝ≥0∞) ^ k * ENNReal.ofReal r ^ k := hmass
        _ ≤ (Γ : ℝ≥0∞) ^ k * (Λ : ℝ≥0∞) ^ (2 * k) * ENNReal.ofReal r ^ k := by
          have hp : (1 : ℝ≥0∞) ≤ (Λ : ℝ≥0∞) ^ (2 * k) := by
            simpa only [one_pow] using pow_le_pow_left' hΛone (2 * k)
          calc
            (Γ : ℝ≥0∞) ^ k * ENNReal.ofReal r ^ k =
                ((Γ : ℝ≥0∞) ^ k * 1) * ENNReal.ofReal r ^ k := by rw [mul_one]
            _ ≤ _ := mul_le_mul' (mul_le_mul' le_rfl hp) le_rfl
  · let β : ℝ := 16 * (δ : ℝ) ^ 2 * Real.log 100
    have hβ : 0 ≤ β := by dsimp [β]; positivity
    let B : ℝ≥0 := b + Real.toNNReal β
    have hB : (B : ℝ) = b + β := by
      simp only [B, NNReal.coe_add, Real.coe_toNNReal _ hβ]
    have hsub : T ⊆ range (d.limitMap hF) ∩ ball x r ∩ {y |
        (∫⁻ s in Icc (c y) 2,
          coherenceError (ball 0 1) c L y s ((10 : ℝ) ^ 13) ^ 2
            ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) ≤ B} :=
      d.local_dini_level_subset_full_level_of_large_radius hF hδ
        (lt_of_not_ge hrsmall) hball b
    have hexp : C₀ * ((δ : ℝ) + B) ≤ C₁ * ((δ : ℝ) + b) := by
      rw [hB]
      have hh : C₀ * ((δ : ℝ) + b + β) ≤ C₁ * ((δ : ℝ) + b) := hfullExponent
      simpa only [add_assoc] using hh
    let Λ₀ : ℝ≥0 := Real.toNNReal (Real.exp (C₀ * ((δ : ℝ) + B)))
    have hΛ : (Λ₀ : ℝ≥0∞) ≤ Λ :=
      ENNReal.coe_le_coe.mpr (Real.toNNReal_mono (Real.exp_le_exp.mpr hexp))
    have hmass := d.sphericalHausdorffMeasure_limitMap_dini_level_le_of_mem_range
      hF hsmall hquad hxrange hr hball B
    change μ (range (d.limitMap hF) ∩ ball x r ∩ {y |
      (∫⁻ s in Icc (c y) 2,
        coherenceError (ball 0 1) c L y s ((10 : ℝ) ^ 13) ^ 2
          ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) ≤ B}) ≤
      (Λ₀ : ℝ≥0∞) ^ (2 * k) * ENNReal.ofReal r ^ k at hmass
    calc
      μ T ≤ (Λ₀ : ℝ≥0∞) ^ (2 * k) * ENNReal.ofReal r ^ k :=
        (measure_mono hsub).trans hmass
      _ ≤ (Λ : ℝ≥0∞) ^ (2 * k) * ENNReal.ofReal r ^ k :=
        mul_le_mul' (pow_le_pow_left' hΛ (2 * k)) le_rfl
      _ ≤ (Γ : ℝ≥0∞) ^ k * (Λ : ℝ≥0∞) ^ (2 * k) * ENNReal.ofReal r ^ k := by
        have hp : (1 : ℝ≥0∞) ≤ (Γ : ℝ≥0∞) ^ k := by
          simpa only [one_pow] using pow_le_pow_left' hΓone k
        simpa only [one_mul, mul_assoc] using mul_le_mul' hp
          (le_rfl : (Λ : ℝ≥0∞) ^ (2 * k) * ENNReal.ofReal r ^ k ≤ _)

end Reifenberg.CutoffData
end

open Set Metric MeasureTheory
open scoped NNReal ENNReal Topology
noncomputable section



namespace IsReifenbergSubspaceFamily
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {k : ℕ} {δ : ℝ≥0} {c : E → ℝ} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)
include hF

/-- At one fixed positive radius, the unit local-Dini sublevel lies in a
uniform finite full-Dini sublevel. The bound may grow as the radius shrinks. -/
private theorem exists_full_dini_level_of_local_unit_level
    (hδ : (δ : ℝ) ≤ 1 / 4) {r : ℝ} (hr : 0 < r) :
    ∃ B : ℝ≥0, ∀ y ∈ ball (0 : E) 1,
      (∫⁻ s in Icc (c y) (2 * r),
        Reifenberg.coherenceError (ball 0 1) c L y s ((10 : ℝ) ^ 13) ^ 2
          ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) ≤ 1 →
      (∫⁻ s in Icc (c y) 2,
        Reifenberg.coherenceError (ball 0 1) c L y s ((10 : ℝ) ^ 13) ^ 2
          ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) ≤ B := by
  by_cases hr1 : r ≤ 1
  · let β : ℝ := 16 * (δ : ℝ) ^ 2 * Real.log (2 / (2 * r))
    refine ⟨1 + Real.toNNReal β, ?_⟩
    intro y hy hlevel
    have ht := hF.lintegral_sq_coherenceError_le_local_add_log_tail hδ hy
      (by norm_num : (10 : ℝ) ≤ (10 : ℝ) ^ 13) le_rfl
      (by positivity : 0 < 2 * r) (by linarith : 2 * r ≤ 2)
    change _ ≤ (1 : ℝ≥0∞) + ENNReal.ofReal β
    exact ht.trans (add_le_add hlevel le_rfl)
  · refine ⟨1, ?_⟩
    intro y _hy hlevel
    have hsub : Icc (c y) 2 ⊆ Icc (c y) (2 * r) := by
      intro s hs
      exact ⟨hs.1, hs.2.trans (by linarith [lt_of_not_ge hr1])⟩
    exact (lintegral_mono_set hsub).trans hlevel

end IsReifenbergSubspaceFamily

namespace Reifenberg.CutoffData
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k δ c L)

/-- Finite local integrated coherence implies finite mass of the SAME actual
local carrier, for any finite nonnegative scalar multiple of spherical measure.
The analytic premise is an extended integral; no mass finiteness, ordinary
`toReal` substitute, or scale-uniform upper bound is assumed. -/
theorem smul_sphericalHausdorffMeasure_limitMap_inter_ball_lt_top_of_local_coherence
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000)
    (hquad : 32 * squashDistortionBound M₁ M₂ * δ ^ 2 ≤ 1)
    {x : E} {r : ℝ} (hr : 0 < r) (hball : ball x r ⊆ ball (0 : E) 1)
    (ω : ℝ≥0)
    (hlocal : (∫⁻ y in range (d.limitMap hF) ∩ ball x r,
      ∫⁻ s in Icc (c y) (2 * r),
        coherenceError (ball 0 1) c L y s ((10 : ℝ) ^ 13) ^ 2
          ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))
      ∂((ω : ℝ≥0∞) • (Measure.sphericalHausdorffMeasure k : Measure E))) < ∞) :
    ((ω : ℝ≥0∞) • (Measure.sphericalHausdorffMeasure k : Measure E))
      (range (d.limitMap hF) ∩ ball x r) < ∞ := by
  let μ : Measure E := (ω : ℝ≥0∞) • Measure.sphericalHausdorffMeasure k
  let T := range (d.limitMap hF) ∩ ball x r
  let I : E → ℝ≥0∞ := fun y => ∫⁻ s in Icc (c y) (2 * r),
    coherenceError (ball 0 1) c L y s ((10 : ℝ) ^ 13) ^ 2
      ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))
  have hδ : (δ : ℝ) ≤ 1 / 4 := by
    have hG : (1 : ℝ≥0) ≤ graphBound M₁ M₂ := by
      unfold graphBound
      calc
        1 ≤ (256000 : ℝ≥0) + 2 * 128 := by norm_num
        _ ≤ _ := le_add_of_nonneg_right zero_le
    have hd : δ ≤ graphBound M₁ M₂ * δ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hG (show 0 ≤ δ from zero_le)
    have hsR : (δ : ℝ) ≤ 1 / 100000 := by exact_mod_cast hd.trans hsmall
    exact hsR.trans (by norm_num)
  have hm : AEMeasurable I (μ.restrict (ball (0 : E) 1)) :=
    aemeasurable_restrict_of_measurable_subtype measurableSet_ball
      (hF.measurable_lintegral_sq_coherenceError hδ
        (by norm_num : (10 : ℝ) ≤ (10 : ℝ) ^ 13) le_rfl)
  have hTsub : T ⊆ ball (0 : E) 1 := fun _ hy => hball hy.2
  have hmT : AEMeasurable I (μ.restrict T) :=
    hm.mono_measure (Measure.restrict_mono_set μ hTsub)
  obtain ⟨B, hB⟩ := hF.exists_full_dini_level_of_local_unit_level hδ hr
  let G := range (d.limitMap hF) ∩ ball x r ∩ {y |
    (∫⁻ s in Icc (c y) 2,
      coherenceError (ball 0 1) c L y s ((10 : ℝ) ^ 13) ^ 2
        ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) ≤ B}
  have hsub : T ∩ {y | I y ≤ 1} ⊆ G := by
    intro y hy
    exact ⟨hy.1, hB y (hball hy.1.2) hy.2⟩
  have hunit : (Measure.hausdorffMeasure (k : ℝ) :
      Measure (EuclideanSpace ℝ (Fin k))) (ball 0 1) < ∞ := by
    simpa only [finrank_euclideanSpace_fin] using
      (measure_ball_lt_top (μ := (Measure.hausdorffMeasure
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) : ℝ) :
          Measure (EuclideanSpace ℝ (Fin k)))) (x := 0) (r := (1 : ℝ)))
  have hGfinite : (Measure.sphericalHausdorffMeasure k : Measure E) G < ∞ := by
    have hmass := d.sphericalHausdorffMeasure_limitMap_dini_level_le
      hF hsmall hquad hr hball B
    apply hmass.trans_lt
    exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top)
        (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)) hunit
  have hgood : μ (T ∩ {y | I y ≤ 1}) < ∞ := by
    change ((ω : ℝ≥0∞) • (Measure.sphericalHausdorffMeasure k : Measure E))
      (T ∩ {y | I y ≤ 1}) < ∞
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top ((measure_mono hsub).trans_lt hGfinite)
  have hbound : μ T ≤ μ (T ∩ {y | I y ≤ 1}) + ∫⁻ y in T, I y ∂μ := by
    simpa only [div_one] using
      MeasureTheory.measure_le_sublevel_add_setLIntegral_div μ T hmT
        (by norm_num : (1 : ℝ≥0∞) ≠ 0) (by norm_num : (1 : ℝ≥0∞) ≠ ∞)
  exact hbound.trans_lt (ENNReal.add_lt_top.mpr ⟨hgood, hlocal⟩)

/-- Unweighted spherical normalization of actual local mass finiteness. -/
theorem sphericalHausdorffMeasure_limitMap_inter_ball_lt_top_of_local_coherence
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000)
    (hquad : 32 * squashDistortionBound M₁ M₂ * δ ^ 2 ≤ 1)
    {x : E} {r : ℝ} (hr : 0 < r) (hball : ball x r ⊆ ball (0 : E) 1)
    (hlocal : (∫⁻ y in range (d.limitMap hF) ∩ ball x r,
      ∫⁻ s in Icc (c y) (2 * r),
        coherenceError (ball 0 1) c L y s ((10 : ℝ) ^ 13) ^ 2
          ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))
      ∂(Measure.sphericalHausdorffMeasure k : Measure E)) < ∞) :
    (Measure.sphericalHausdorffMeasure k : Measure E)
      (range (d.limitMap hF) ∩ ball x r) < ∞ := by
  simpa only [ENNReal.coe_one, one_smul] using
    d.smul_sphericalHausdorffMeasure_limitMap_inter_ball_lt_top_of_local_coherence
      hF hsmall hquad hr hball 1 (by simpa only [ENNReal.coe_one, one_smul] using hlocal)

end Reifenberg.CutoffData
end
