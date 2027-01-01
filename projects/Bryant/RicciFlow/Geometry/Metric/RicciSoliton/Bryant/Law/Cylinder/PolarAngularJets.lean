/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.MovingJetCalculus
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.PolarBlowdown

/-! # Angular and axial derivatives of the moving level metric -/

noncomputable section
open Filter Manifold Set
open scoped Topology ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- The normalized level metric, extended constantly on positive rays in the angular variable. -/
def movingAngularForm (C : NormalEndChart g f) (R t : ℝ) (v w : Euc 4) (q : ℝ × Euc 4) : ℝ :=
  C.angularForm (movingHeight R t q.1) (NormalEndChart.radialDirection q.2) v w / R

omit [T3Space M] in
theorem movingAngularForm_eq (C : NormalEndChart g f) {R t : ℝ} (v w : Euc 4) (q : ℝ × Euc 4)
    (hs : 0 < movingHeight R t q.1) :
    movingAngularForm C R t v w q = (4 * (movingHeight R t q.1 / R)) *
      ((movingHeight R t q.1 / 4) * C.polarGram v w (movingHeight R t q.1, q.2)) := by
  rw [C.normalizedPolarGram_eq_level v w hs]
  unfold movingAngularForm
  field_simp

theorem movingAngularForm_smoothAt (C : NormalEndChart g f) {R t : ℝ} (v w : Euc 4)
    {q : ℝ × Euc 4} (hs : C.start < movingHeight R t q.1) (hy : q.2 ≠ 0) :
    ContDiffAt ℝ ∞ (movingAngularForm C R t v w) q := by
  let s := fun z : ℝ × Euc 4 => movingHeight R t z.1
  have h : ContDiff ℝ ∞ s := by dsimp [s,movingHeight]; fun_prop
  have he : movingAngularForm C R t v w =ᶠ[𝓝 q] (fun z =>
      (4 * (s z / R)) * ((s z / 4) * C.polarGram v w (s z, z.2))) :=
    (h.continuous.continuousAt.eventually (lt_mem_nhds (C.start_pos.trans hs))).mono
      (fun z hz => movingAngularForm_eq C v w z hz)
  apply ContDiffAt.congr_of_eventuallyEq _ he
  apply (contDiffAt_const.mul (h.contDiffAt.div_const _)).mul
  apply (h.contDiffAt.div_const _).mul
  exact ContDiffAt.comp (g := C.polarGram v w) (f := fun z => (s z, z.2)) q
    (C.polarGram_smoothAt v w (p := (s q, q.2)) hs hy) (h.contDiffAt.prodMk contDiffAt_snd)

/-- Pure angular jets remain bounded at each finite axial coordinate before extinction. -/
theorem movingAngularForm_angularJets (C : NormalEndChart g f) (ha : C.BoundedAngularMetricJets)
    {ι : Type*} {L : Filter ι} {R t z : ι → ℝ} {θ : ι → Euc 4} {T Z : ℝ}
    (hR : Tendsto R L atTop) (ht : Tendsto t L (𝓝 T)) (hz : Tendsto z L (𝓝 Z))
    (hT : T < 1) (hθ : ∀ᶠ i in L, ‖θ i‖ = 1) (v w : Euc 4) (n : ℕ) :
    MovingJetBound L θ n (fun i y => movingAngularForm C (R i) (t i) v w (z i,y)) := by
  let s := fun i => movingHeight (R i) (t i) (z i)
  obtain ⟨hscale,hs⟩ := movingHeight_asymptotics hR ht hz hT
  have hsc := (hscale.const_mul 4).norm
  apply MovingJetBound.of_orders
  intro j _
  obtain ⟨B,hB,hjet⟩ := ha v w j
  refine ⟨(‖4 * (1 - T)‖ + 1) * B, ?_⟩
  filter_upwards [hθ, hs.eventually hjet, hs.eventually_gt_atTop C.start,
    hsc.eventually (gt_mem_nhds (lt_add_one _))] with i hθi hi hsi hc
  have he (y : Euc 4) := movingAngularForm_eq C (R := R i) (t := t i) v w (z i,y)
    (C.start_pos.trans hsi)
  let U := fun y : Euc 4 => (s i / 4) * C.polarGram v w (s i,y)
  have hne : θ i ≠ 0 := norm_ne_zero_iff.mp (hθi.trans_ne one_ne_zero)
  have hU : ContDiffAt ℝ ∞ U (θ i) := contDiffAt_const.mul
    ((C.polarGram_smoothAt v w (p := (s i, θ i)) hsi hne).comp _
      (contDiffAt_const.prodMk contDiffAt_id))
  have he' : (fun y => movingAngularForm C (R i) (t i) v w (z i,y)) =
      (4 * (s i / R i)) • U := funext he
  rw [he']
  change ‖iteratedFDeriv ℝ j (fun y => (4 * (s i / R i)) • U y) (θ i)‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (hU.of_le (by simp)),norm_smul]
  exact mul_le_mul hc.le (hi _ hθi) (norm_nonneg _) (le_of_lt (by positivity))

/-- The exact axial evolution at finite scale, with both angular slots kept fixed. -/
theorem hasDerivAt_movingAngularForm (C : NormalEndChart g f) (hsol : PositiveSolitonChart g f)
    {R t z : ℝ} (hR : 0 < R) {u : Euc 4} (hu : u ≠ 0)
    (hs : C.start < movingHeight R t z) (v w : Euc 4)
    (hS : metricScalarAt g (C.chart (movingHeight R t z • NormalEndChart.radialDirection u)) < 1) :
    HasDerivAt (fun z' => movingAngularForm C R t v w (z',u))
      ((2 / √R) *
        (1 - metricScalarAt g (C.chart (movingHeight R t z • NormalEndChart.radialDirection u)))⁻¹ *
        C.angularRicciForm (movingHeight R t z) (NormalEndChart.radialDirection u) v w) z := by
  have hh : HasDerivAt (movingHeight R t) (√R) z := by
    change HasDerivAt (fun a : ℝ => R * (1-t) + √R * a) (√R) z
    simpa only [id_eq, mul_one] using (((hasDerivAt_id z).const_mul (√R)).const_add (R*(1-t)))
  have hd := ((C.hasDerivAt_angularForm hsol hs
    (NormalEndChart.norm_radialDirection (norm_pos_iff.mpr hu)) v w hS).comp z hh).div_const R
  apply hd.congr_deriv
  have hr : √R / R = (√R)⁻¹ := by
    have hpos := Real.sqrt_pos.mpr hR
    field_simp
    nlinarith only [Real.sq_sqrt hR.le]
  generalize (1 - metricScalarAt g (C.chart (movingHeight R t z •
    NormalEndChart.radialDirection u)))⁻¹ = a
  generalize C.angularRicciForm (movingHeight R t z) (NormalEndChart.radialDirection u) v w = b
  calc 2 * a * b * √R / R = (2 * a * b) * (√R / R) := by ring
       _ = _ := by rw [hr]; ring

end BryantLaw
