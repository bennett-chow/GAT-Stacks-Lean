/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/


import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.NormalChartEquation
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.MovingChartDomain

/-! # Joint smoothness and exhaustion for normalized moving charts -/

noncomputable section
open Set Filter Bundle Manifold TopologicalSpace
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
variable {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "MTwo" => Tensor0SField (I := I₄) (M := M) (n := ∞) 2

/-- Spacetime source of the moving chart at a fixed scale. -/
def normalSpacetimeDomain (C : NormalEndChart g f) (r : ℝ) : Set (ℝ × Euc 4) :=
  {p | p.2 ≠ 0 ∧ C.start < movingHeight r p.1 (Real.log ‖p.2‖)}

theorem normalSpacetimeDomain_isOpen (C : NormalEndChart g f) (r : ℝ) :
    IsOpen (normalSpacetimeDomain C r) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨hy,hs⟩ := hp
  have hh : ContinuousAt (fun q : ℝ × Euc 4 => movingHeight r q.1 (Real.log ‖q.2‖)) p :=
    (continuousAt_const.mul (continuousAt_const.sub continuous_fst.continuousAt)).add
      (continuousAt_const.mul (((Real.continuousAt_log (norm_ne_zero_iff.mpr hy)).comp
        continuous_norm.continuousAt).comp continuous_snd.continuousAt))
  filter_upwards [continuous_snd.continuousAt.tendsto.eventually_ne hy,
    hh.tendsto (lt_mem_nhds hs)] with q hq hq'
  exact ⟨hq,hq'⟩

set_option backward.isDefEq.respectTransparency false in
theorem PullbackGerm.normal_tensor (C : NormalEndChart g f) {r t m : ℝ} (hr : 0 < r)
    {B : MTwo} {K : Set (Euc 4)} (P : PullbackGerm (normalMovingChart C r t hr)
      (scaleMetric r⁻¹ (inv_pos.mpr hr) g) (m • B) K) {y : Euc 4} (hy : y ∈ P.region)
    (u v : Euc 4) :
    normalMovingTensor C r m t B y u v = P.tensor y (vec2 (I := I₄) u v) := by
  apply Eq.trans _ (P.tensor_eq y hy (vec2 (I := I₄) (x := y) u v)).symm
  unfold normalMovingTensor
  let d := mfderiv I₄ I₄ (normalMovingMap C r t) y
  apply congrArg (fun slots => m * B (normalMovingMap C r t y) slots)
  change vec2 (I := I₄) (d u) (d v) = fun i => d (vec2 (I := I₄) (x := y) u v i)
  funext i
  fin_cases i <;> rfl

/-- Joint spacetime smoothness for the actual normalized pullback components.
The proof freezes the chart at the time of the tested point and uses its
exact change of gauge under Euclidean dilation. -/
theorem normalMovingTensor_contDiffOn [T2Space M] (C : NormalEndChart g f) {r : ℝ} (hr : 0 < r)
    (m : ℝ) (B : MTwo) (u v : Euc 4) :
    ContDiffOn ℝ ∞ (fun q : ℝ × Euc 4 => normalMovingTensor C r m q.1 B q.2 u v)
      (normalSpacetimeDomain C r) := by
  intro p hp
  obtain ⟨hy,hs⟩ := hp
  have hsrc := (normalMovingChart_source_iff C hr).mpr ⟨hy,hs⟩
  obtain ⟨P⟩ := nonempty_pullbackGerm (normalMovingChart C r p.1 hr)
    (scaleMetric r⁻¹ (inv_pos.mpr hr) g) (m • B) (isCompact_singleton (x := p.2))
    (singleton_subset_iff.mpr hsrc)
  let k (q : ℝ × Euc 4) := clockDilation r p.1 q.1
  have hk : ContDiff ℝ ∞ k :=
    (contDiff_const.mul (contDiff_fst.sub contDiff_const)).exp
  have hx : k p • p.2 ∈ P.region := by
    simpa [k,clockDilation] using P.covers (mem_singleton p.2)
  have hc := ((hk.smul contDiff_snd).continuous.continuousAt (x := p)).preimage_mem_nhds
    (P.region.isOpen.mem_nhds hx)
  apply ContDiffAt.contDiffWithinAt
  apply (((hk.pow 2).mul ((tensorComponent_contDiff P.tensor u v).comp
    (hk.smul contDiff_snd))).contDiffAt).congr_of_eventuallyEq
  filter_upwards [hc,(normalSpacetimeDomain_isOpen C r).mem_nhds (show p ∈
    normalSpacetimeDomain C r from ⟨hy,hs⟩)] with q hq hq'
  have hchart : logPolarMap r q.1 q.2 ∈ C.chart.source := by
    rw [logPolarMap_eq]
    exact C.ray_mem hq'.2 (norm_radialDirection (norm_pos_iff.mpr hq'.1))
  rw [normalMovingTensor_clock_shift C hr m p.1 q.1 B hq'.1 hchart u v]
  exact congrArg (fun z : ℝ => k q ^ 2 * z) (P.normal_tensor C hr hq u v)

/-- Every compact subset of the pre-extinction punctured spacetime is
eventually contained in the finite-scale chart sources. -/
theorem eventually_subset_normalSpacetimeDomain (C : NormalEndChart g f) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {K : Set (ℝ × Euc 4)} (hK : IsCompact K)
    (hKD : ∀ p ∈ K, p.1 < 1 ∧ p.2 ≠ 0) :
    ∀ᶠ n in atTop, K ⊆ normalSpacetimeDomain C (r n) := by
  let S : Set (ℕ × (ℝ × Euc 4)) := {q | q.2 ∈ normalSpacetimeDomain C (r q.1)}
  have hloc (p : ℝ × Euc 4) (hp : p ∈ K) : S ∈ atTop ×ˢ 𝓝 p := by
    obtain ⟨ht,hy⟩ := hKD p hp
    have h := eventually_moving_levels C (hr.comp tendsto_fst)
      (continuous_fst.continuousAt.tendsto.comp tendsto_snd)
      (continuous_snd.continuousAt.tendsto.comp tendsto_snd) ht hy
      (show 0 < 1-p.1 by linarith) (show 1-p.1 < 2-p.1 by linarith)
    filter_upwards [h] with q hq
    exact ⟨hq.2.1,hq.2.2.1⟩
  have hfull : ∀ᶠ q : ℕ × (ℝ × Euc 4) in atTop ×ˢ 𝓝ˢ K, q.2 ∈
      normalSpacetimeDomain C (r q.1) := hK.mem_prod_nhdsSet_of_forall hloc
  exact hfull.curry.mono fun _ h => h.self_of_nhdsSet

end BryantLaw
