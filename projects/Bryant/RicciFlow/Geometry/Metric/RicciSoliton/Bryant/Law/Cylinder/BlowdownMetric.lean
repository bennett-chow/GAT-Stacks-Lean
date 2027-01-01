/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.IntrinsicEnd

/-! # The zeroth-order metric in moving potential coordinates

Use potential height `r(1-t)+√r z` at blow-down scale `r`. Normal coordinates
make the mixed radial-angular metric zero. The following limits identify the
radial coefficient and the angular coefficient of the rescaled metric along
varying points and times in a compact subinterval before extinction. -/

noncomputable section
open Manifold Filter Set
open scoped Manifold ContDiff Topology RealInnerProductSpace InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open BryantBlueprint BryantBlueprint.NormalEndChart
namespace BryantLaw

/-- Potential height of the moving rescaled cylinder coordinate `z`. -/
def movingHeight (r t z : ℝ) := r * (1 - t) + Real.sqrt r * z

theorem movingHeight_asymptotics {ι : Type*} {L : Filter ι}
    {R t z : ι → ℝ} {T Z : ℝ} (hr : Tendsto R L atTop)
    (ht : Tendsto t L (𝓝 T)) (hz : Tendsto z L (𝓝 Z)) (hT : T < 1) :
    Tendsto (fun i => movingHeight (R i) (t i) (z i) / R i) L (𝓝 (1 - T)) ∧
    Tendsto (fun i => movingHeight (R i) (t i) (z i)) L atTop := by
  have hi := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hr)
  have he := ((tendsto_const_nhds (x := (1 : ℝ))).sub ht).add (hz.mul hi)
  have hratio : Tendsto (fun i => movingHeight (R i) (t i) (z i) / R i) L (𝓝 (1 - T)) := by
    apply (show Tendsto (fun i => (1 - t i) + z i * (Real.sqrt (R i))⁻¹) L (𝓝 (1 - T))
      by simpa using he).congr'
    filter_upwards [hr.eventually_gt_atTop 0] with i h
    have hsq := Real.sq_sqrt h.le
    have hpos := Real.sqrt_pos.mpr h
    dsimp [movingHeight]
    field_simp
    linear_combination -(z i) * hsq
  refine ⟨hratio, (hr.atTop_mul_pos (sub_pos.mpr hT) hratio).congr' ?_⟩
  filter_upwards [hr.eventually_gt_atTop 0] with i h
  exact mul_div_cancel₀ _ h.ne'

local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "L∞" => comap (norm : Euc 4 → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- The coefficient in the rescaled axial direction tends to one even when the
angular directions vary without convergence. -/
theorem radialGram_blowdown (C : NormalEndChart g f)
    (hs : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x)) L∞ (𝓝 (3 / 2 : ℝ)))
    {ι : Type*} {L : Filter ι} {P : ι → Euc 4} (hP : Tendsto P L L∞) :
    Tendsto (fun i => C.radialGram (P i)) L (𝓝 1) := by
  have hn : Tendsto (fun i => ‖P i‖) L atTop := tendsto_comap.comp hP
  have hR : Tendsto (fun i => metricScalarAt g (C.chart (P i))) L (𝓝 0) := by
    apply (show Tendsto (fun i => (‖P i‖ * metricScalarAt g (C.chart (P i))) * ‖P i‖⁻¹)
      L (𝓝 0) by simpa using (hs.comp hP).mul (tendsto_inv_atTop_zero.comp hn)).congr'
    filter_upwards [hn.eventually_gt_atTop 0] with i hi
    field_simp
  have h := (tendsto_const_nhds.sub hR).inv₀ (show (1 : ℝ) - 0 ≠ 0 by norm_num)
  apply (show Tendsto (fun i => (1 - metricScalarAt g (C.chart (P i)))⁻¹) L (𝓝 1)
    by simpa using h).congr'
  filter_upwards [hn.eventually_gt_atTop C.start] with i hi
  exact (C.radialGram_eq ((C.source_iff _).mpr hi)).symm

/-- Along an arbitrary sequence of unit angles, the normalized angular form
converges uniformly on bounded pairs of test vectors as the potential rises. -/
theorem angular_error_blowdown (C : NormalEndChart g f) (hround : C.UniformRoundLimit)
    {ι : Type*} {L : Filter ι} {s : ι → ℝ} (hs : Tendsto s L atTop)
    {θ v w : ι → Euc 4} (hθ : ∀ᶠ i in L, ‖θ i‖ = 1) {V W : ℝ}
    (hv : ∀ᶠ i in L, ‖angularPart (θ i) (v i)‖ ≤ V)
    (hw : ∀ᶠ i in L, ‖angularPart (θ i) (w i)‖ ≤ W) :
    Tendsto (fun i => C.angularForm (s i) (θ i) (v i) (w i) / (4 * s i) -
      ⟪angularPart (θ i) (v i), angularPart (θ i) (w i)⟫_ℝ) L (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let K := |V| * |W| + 1
  have hp : 0 < K := by dsimp [K]; positivity
  filter_upwards [hs.eventually (hround (ε / K) (div_pos hε hp)), hθ, hv, hw]
    with i hi hiθ hiv hiw
  rw [Real.dist_eq, sub_zero]
  apply (hi _ hiθ _ _).trans_lt
  have hb : ‖angularPart (θ i) (v i)‖ * ‖angularPart (θ i) (w i)‖ < K := by
    apply lt_of_le_of_lt (mul_le_mul (hiv.trans (le_abs_self _)) (hiw.trans (le_abs_self _))
      (norm_nonneg _) (abs_nonneg _))
    dsimp [K]
    linarith
  rw [mul_assoc]
  exact (mul_lt_mul_of_pos_left hb (div_pos hε hp)).trans_eq (div_mul_cancel₀ _ hp.ne')

/-- The angular block after metric rescaling by `R⁻¹` converges to the
shrinking-cylinder block, with coefficient `4*(1-T)`. -/
theorem angular_block_movingHeight (C : NormalEndChart g f) (hround : C.UniformRoundLimit)
    {ι : Type*} {L : Filter ι} {R t z : ι → ℝ} {T Z : ℝ} (hr : Tendsto R L atTop)
    (ht : Tendsto t L (𝓝 T)) (hz : Tendsto z L (𝓝 Z)) (hT : T < 1)
    {θ v w : Euc 4} (hθ : ‖θ‖ = 1) :
    Tendsto (fun i => C.angularForm (movingHeight (R i) (t i) (z i)) θ v w / R i) L
      (𝓝 (4 * (1 - T) * ⟪angularPart θ v, angularPart θ w⟫_ℝ)) := by
  obtain ⟨hsc, hheight⟩ := movingHeight_asymptotics hr ht hz hT
  have hshape := (UniformRoundLimit.pointwise C hround θ hθ v w).comp hheight
  have hlimit := (hsc.const_mul 4).mul hshape
  apply hlimit.congr'
  filter_upwards [hr.eventually_gt_atTop 0, hheight.eventually_gt_atTop 0] with i hi hs
  dsimp only [Function.comp_apply]
  field_simp

end BryantLaw
