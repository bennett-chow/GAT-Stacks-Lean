/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Mass.ModelChart
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Mass.Order

/-! # Asymptotic flatness and zero ADM mass of the shifted metric in one actual end chart -/

open Set Filter Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
noncomputable section
namespace BryantBlueprint.BryantModel
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "L∞" => comap (norm : Euc 4 → ℝ) atTop
variable (m : BryantModel)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]

/-- The shifted metric whose scalar sign is supplied by the comparison argument. -/
abbrev shiftedMetric (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄, M; ℝ⟯) (c : ℝ) :=
  conformalMetricOfContDiff g (fun p => m.profiles.logFactor (f p + c))
    ((m.profiles.logFactor_smooth.comp (contDiff_id.add contDiff_const)).contMDiff.comp f.contMDiff)

variable {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} {s₀ c : ℝ}
variable (hs : 0 < s₀) (hc : 0 < s₀ + c) (e : PartialDiffeomorph I₄ I₄ (Euc 4) M ∞)
  (he : e.source = {x | s₀ < ‖x‖})

include he

omit [IsManifold I₄ ∞ M] in
theorem massChart_maps : MapsTo (m.massChart hs hc) (m.massChart hs hc).source e.source := by
  rw [he]
  intro y hy
  exact (m.massChart hs hc).map_source hy

omit [IsManifold I₄ ∞ M] in
theorem massComposite_source : ((m.massChart hs hc).trans e).source =
    {y | m.massRadius (s₀ + c) < ‖y‖} := by
  ext y
  change (y ∈ (m.massChart hs hc).source ∧ m.massChart hs hc y ∈ e.source) ↔ _
  exact ⟨fun h => h.1, fun h => ⟨h, m.massChart_maps hs hc e he h⟩⟩

omit [IsManifold I₄ ∞ M] in
theorem massComposite_target : ((m.massChart hs hc).trans e).target = e.target := by
  ext p
  change (p ∈ e.target ∧ e.symm p ∈ (m.massChart hs hc).target) ↔ _
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  change s₀ < ‖e.symm p‖
  have hh := e.map_target h
  rwa [he] at hh

theorem massChart_metric_rapid
    (hf : ∀ x ∈ e.source, f (e x) = ‖x‖)
    (hG : ∀ v w, ShellJetDecay (fun x => chartForm g e x v w -
      shellForm m.polar.scalar m.polar.radius c x v w)) (v w : Euc 4) :
    RapidJetDecay (fun y => chartForm (m.shiftedMetric g f c) ((m.massChart hs hc).trans e)
      y v w - inner ℝ v w) := by
  let ψ := m.massChart hs hc
  have hmap := m.massChart_maps hs hc e he
  have hu := m.massMultiplier_jets hs hc
  have hup : PolynomialJetGrowth (fun y => m.massMultiplier y ^ 2) := by
    simpa only [sq, smul_eq_mul] using PolynomialJetGrowth.smul_on ψ.open_source
      (m.massChart_tail hs hc) hu.1 hu.1 hu.2 hu.2
  apply rapidJetDecay_chartForm_defect e ψ (m.massChart_tail hs hc) hmap _
    m.polar.scalar m.polar.radius c hG _ (ρ := fun s => m.massRadius (s + c)) _
    (m.log_shift_massRadius_sublinear c) (m.massChart_tendsto hs hc) _
    (m.massChart_growth hs hc) (hu.1.pow 2) hup _ _ v w
  · intro a b
    rw [he]
    exact contDiffOn_shellForm hs hc m.profiles.scalar_smooth.contDiffOn m.levelRadius_smooth
      (fun z hz => (m.reference.range_pos hz).2) a b
  · filter_upwards [eventually_gt_atTop (-c)] with s hz
    exact m.massRadius_pos (by linarith)
  · filter_upwards [m.massChart_tail hs hc] with y hy
    rw [m.norm_massChart hs hc hy, sub_add_cancel]
    exact (m.massInverse.2.1 _ ((m.massRadius_pos hc).trans hy)).2.1
  · intro y hy
    rw [hf _ (hmap hy), m.norm_massChart hs hc hy, sub_add_cancel, m.massMultiplier_eq hs hc hy,
      two_mul, Real.exp_add, sq]
  · intro y hy a b
    exact m.massChart_flat hs hc hy a b

omit he in
/-- In the same chart the asymptotically flat estimates hold to every order and the ADM flux
has limit zero. Its image is the full potential superlevel. -/
theorem exists_mass_chart (hmatch : HasMatchedEnd g f m.polar.scalar m.polar.radius c) :
    ∃ (s₀ r₀ : ℝ) (χ : PartialDiffeomorph I₄ I₄ (Euc 4) M ∞),
    0 < r₀ ∧ χ.source = {y | r₀ < ‖y‖} ∧ χ.target = {p | s₀ < f p} ∧
    (∀ v w, RapidJetDecay (fun y => chartForm (m.shiftedMetric g f c) χ y v w - inner ℝ v w)) ∧
    HasADMMass (fun i j y => chartForm (m.shiftedMetric g f c) χ y
      (coordinateAxis i) (coordinateAxis j)) 0 := by
  obtain ⟨s, e, hs, hc, he, ht, hf, _, _, hG⟩ := hmatch
  have h := m.massChart_metric_rapid hs hc e he hf hG
  refine ⟨s, m.massRadius (s + c), (m.massChart hs hc).trans e, m.massRadius_pos hc,
    m.massComposite_source hs hc e he, (m.massComposite_target hs hc e he).trans ht, h,
    zero_adm_of_rapid fun i j => ?_⟩
  simpa only [inner_coordinateAxis] using h (coordinateAxis i) (coordinateAxis j)

end BryantBlueprint.BryantModel
