/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.LevelNorm
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.AnnularImprovement
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Decay.Annular

/-! # The level estimates on the fixed geometric end

Law's optimal error uses the full potential level and a single real multiple of
the actual Ricci tensor. We realize these levels in supremum norm and transfer
level decay back to the normal coordinates used in the weighted estimate. -/

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff ENNReal Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open BryantBlueprint

namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "L∞" => comap (norm : Euc 4 → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Cov" => Tensor0SField (𝕜 := ℝ) (E := Euc 4) (H := Euc 4) (I := I₄) (M := M) ∞

/-- Only the specified end is used. Below its starting radius the level is empty. -/
def endLevel (C : NormalEndChart g f) (r : ℝ) : Set M :=
  {x | C.start < r ∧ f x = r}

theorem endLevel_compact (C : NormalEndChart g f) (r : ℝ) : IsCompact (endLevel C r) := by
  by_cases hr : C.start < r
  · convert C.isCompact_band hr r using 1
    ext x
    exact ⟨fun hx => ⟨hx.2.ge, hx.2.le⟩,
      fun (hx : r ≤ f x ∧ f x ≤ r) => ⟨hr, le_antisymm hx.2 hx.1⟩⟩
  · have he : endLevel C r = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        (fun x hx => hr hx.1)
    rw [he]
    exact isCompact_empty

/-- Restriction to a spherical potential level in its intrinsic supremum norm. -/
def onLevel (C : NormalEndChart g f) {k : ℕ} (A : Cov k) (r : ℝ) :
    LevelSpace (endLevel C r) k :=
  levelSection g _ (endLevel_compact C r) A

theorem point_norm_le_onLevel (C : NormalEndChart g f) {k : ℕ} (A : Cov k) {x : M}
    {r : ℝ} (hr : C.start < r) (hx : f x = r) :
    Real.sqrt (normSq0S g x k (A x)) ≤ ‖onLevel C A r‖ :=
  (levelSection_norm_le_iff g _ _ A (norm_nonneg _)).mp le_rfl x ⟨hr, hx⟩

theorem onLevel_corrected [T2Space M] (C : NormalEndChart g f) (A : Cov 2) (c r : ℝ) :
    onLevel C (correctedStrain g A c) r =
      onLevel C A r - c • onLevel C (metricRicci g) r :=
  levelSection_sub_smul g _ _ _ _ _

/-- Rapid squared level-norm decay implies the precise weighted pointwise tail
limit required by the exponential barrier. -/
theorem rapid_chart_of_level_decay (C : NormalEndChart g f) {j : ℕ} (A : Cov j) {k : ℕ}
    (hh : Tendsto (fun r : ℝ => r ^ k * ‖onLevel C A r‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun x => ‖x‖ ^ k * normSq0S g (C.chart x) j (A (C.chart x))) L∞ (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun x =>
    mul_nonneg (pow_nonneg (norm_nonneg x) k) (normSq0S_nonneg ..)) _
    (hh.comp tendsto_comap)
  filter_upwards [tendsto_comap.eventually_gt_atTop C.start] with x hx
  have h := point_norm_le_onLevel C A hx (C.potential_eq x ((C.source_iff x).mpr hx))
  change _ ≤ ‖x‖ ^ k * ‖onLevel C A ‖x‖‖ ^ 2
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (norm_nonneg x) _)
  exact (Real.sq_sqrt (normSq0S_nonneg ..)).ge.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2)

/-- In four dimensions the scalar trace bounds the Ricci norm from below.
The coarse factor four suffices to single out the Ricci mode. -/
theorem scalar_le_four_ricci_norm [T2Space M] (g : SmoothRiemannianMetric I₄ M) (x : M) :
    metricScalarAt g x ≤ 4 * Real.sqrt (normSq0S g x 2 (metricRicciAt g x)) := by
  obtain ⟨b, hb⟩ := BryantComparison.exists_frame g x finrank_euclideanSpace_fin
  rw [metricScalarAt_eq_orthonormal_trace g x b hb]
  let B := Real.sqrt (normSq0S g x 2 (metricRicciAt g x))
  have he (i : Fin 4) : ricciTensor g x (b i) (b i) ≤ B := by
    apply (le_abs_self _).trans
    have hcomp := abs_apply_le_sqrt_normSq0S g x 2 b hb (metricRicciAt g x) (vec2 (b i) (b i))
    have hbii : g.inner x (b i) (b i) = 1 := by simpa using hb i i
    simpa [vec2, apply_ite, hbii, Fin.prod_univ_two, B,
      metricRicciAt_apply_eq_ricciTensor] using hcomp
  exact (Finset.sum_le_sum (fun i _ => he i)).trans_eq (by simp [B])

/-- The leading coefficient `r R → 3/2` forces a positive lower bound on
`r ‖Ric‖` over late compact levels, even without a sign assumption on Ricci. -/
theorem eventually_ricci_level_lower [T2Space M] (C : NormalEndChart g f)
    (hs : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x)) L∞ (𝓝 (3 / 2 : ℝ))) :
    ∀ᶠ r : ℝ in atTop, (1 / 4 : ℝ) ≤ r * ‖onLevel C (metricRicci g) r‖ := by
  open NormalEndChart in
    have hray : Tendsto (fun r : ℝ => r • north) atTop L∞ := by
      apply tendsto_comap_iff.mpr
      apply tendsto_id.congr'
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      simp [Function.comp_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
    have hpos := (hs.comp hray).eventually_const_lt (show (1 : ℝ) < 3 / 2 by norm_num)
    filter_upwards [hpos, eventually_gt_atTop C.start] with r hr hs₀
    have hr₀ : 0 ≤ r := (C.start_pos.trans hs₀).le
    have hn : ‖r • north‖ = r := by simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr₀]
    change 1 < ‖r • north‖ * metricScalarAt g (C.chart (r • north)) at hr
    rw [hn] at hr
    have h := point_norm_le_onLevel C (metricRicci g) hs₀ (C.potential_ray hs₀ norm_north)
    have hs₁ := scalar_le_four_ricci_norm g (C.chart (r • north))
    rw [metricRicci_apply] at h
    linarith only [hr, mul_le_mul_of_nonneg_left hs₁ hr₀,
      mul_le_mul_of_nonneg_left h hr₀]

/-- A pointwise bound in the named end chart bounds the entire geometric level. -/
theorem eventually_onLevel_le (C : NormalEndChart g f) {k : ℕ} (A : Cov k) {b : ℝ → ℝ}
    (hb : ∀ᶠ r in atTop, 0 ≤ b r)
    (h : ∀ᶠ x in L∞, Real.sqrt (normSq0S g (C.chart x) k (A (C.chart x))) ≤ b ‖x‖) :
    ∀ᶠ r : ℝ in atTop, ‖onLevel C A r‖ ≤ b r := by
  obtain ⟨R, hR⟩ := C.tail_to_potential (P := fun p =>
    Real.sqrt (normSq0S g p k (A p)) ≤ b (f p)) (by
      filter_upwards [h, tendsto_comap.eventually_gt_atTop C.start] with x hx hr
      rwa [C.potential_eq x ((C.source_iff x).mpr hr)])
  filter_upwards [hb, eventually_ge_atTop R] with r hr hRr
  apply (levelSection_norm_le_iff g _ _ A hr).mpr
  intro x hx
  exact hx.2 ▸ hR x (hx.2.symm ▸ hRr)

/-- The growing weighted Ricci norm provides the two distinct levels needed
for compactness of the coefficients. -/
theorem exists_larger_weighted_ricci [T2Space M] (C : NormalEndChart g f)
    (hs : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x)) L∞ (𝓝 (3 / 2 : ℝ)))
    {n : ℕ} (hn : 2 ≤ n) (a : ℝ) : ∃ b ≥ a,
      a ^ n * ‖onLevel C (metricRicci g) a‖ < b ^ n * ‖onLevel C (metricRicci g) b‖ := by
  let W := a ^ n * ‖onLevel C (metricRicci g) a‖
  obtain ⟨b, hb, h₁, h₂, h₃⟩ := ((eventually_ricci_level_lower C hs).and
    ((eventually_ge_atTop a).and
      ((eventually_ge_atTop (1 : ℝ)).and (eventually_gt_atTop (4 * W))))).exists
  refine ⟨b, h₁, ?_⟩
  have h₀ : 0 ≤ b := zero_le_one.trans h₂
  have hlin := mul_le_mul_of_nonneg_left hb h₀
  have hpow := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h₂ hn)
    (norm_nonneg (onLevel C (metricRicci g) b))
  change W < _
  nlinarith only [hlin, hpow, h₃]

end BryantLaw
