/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.AnchoredBlowdownSlice
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalMomentCapture
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ChartCoreMassBuffer
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.HeatCenterAnchoredStage
import RicciFlow.Geometry.Metric.Convergence.CompactImageDiameter

/-! # A uniformly bounded rescaled distance from the H-center to a physical chart core -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open Bamler.MetricFlow Bamler.SmoothFlow
open scoped Topology Manifold ContDiff NNReal ENNReal
namespace BryantBlueprint.SmoothCylindricalModel
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    {g : SmoothRiemannianMetric I₄ M} {S : ClosedFlowSource.{u}}
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))}
    (hdom : Iio (0 : ℝ) ⊆ P.times)

attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact


open Bamler.MetricFlowPair DifferentialGeometry.CheegerGromovCompactness
open Metric DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩




open RicciFlow.Analysis.Heat.Evolving.Pseudolocality

namespace AnchoredBlowdownStage
variable {hdom} {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)} {l : ℕ → ℝ≥0}
  [∀ n, NeZero (l n)] {x₀ : ℕ → M} {b : P.times} {q : P.flow.Slice b}
  {d : ℕ → ℝ≥0} [∀ n, NeZero (d n)] {hd : ∀ n, 0 < (d n : ℝ)} {u : ℝ}
  {T ε : ℕ → ℝ} {order : ℕ → ℕ}
  (A : ∀ n, AnchoredBlowdownStage (g := g) hdom t p l (x₀ n) b q
    (d n) (hd n) u (T n) (ε n) (order n))
  {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  (htan : P.IsTangentFlowAlong b q (ofConjugateHeatFlowSupport μ) d) (hT : Tendsto T atTop atTop)
  (hε : Tendsto ε atTop (𝓝 0))
  (hzero : Tendsto (fun n => (d n : ℝ)) atTop (𝓝 0))

local notation "R" => physicalSequence A htan hT hε hzero

open Bamler.MetricFlow.SmoothConvergence
variable (B : PhysicalSourceSlabs (physicalSequence A htan hT hε hzero))
    {ρ : ℕ → ℕ} (hρ : StrictMono ρ) {D J : Set ℝ}
    {H : ℝ≥0} {C : Correspondence.{u, v} (fun o => (B.subsequencePairs ρ o).flow) D}
    (hS : Setting (B.subsequencePairs ρ) C J H) (K : ConvergenceChart (B.subsequencePairs ρ) C J)

attribute [local irreducible] physicalSequence


set_option maxHeartbeats 700000 in
-- The physical kernel row at a retained moving time has two supported presentations.
include hρ hS in
/-- Every fixed compact chart core with nonempty interior meets one bounded ball
about the prescribed physical heat center along the entire tail. The radius can
depend on the selected core. No common coordinates between different cores are used. -/
theorem eventually_core_meets_marked_ball
    (ht : u ∈ interior K.lim.times) {L : Set K.lim.Carrier} (hL : IsCompact L)
    (hne : (interior L).Nonempty) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hmark : ∀ n, (A n).HasMajority hdom C₀) :
    ∃ D > (0 : ℝ), ∀ᶠ n in atTop, ∃ x ∈ L,
      let k := B.index (ρ n)
      let r := sliceTime A k
      riemannianEDistOf (M := S.Space) ((R).physicalMetricFamily k r) (A k).mark
        (B.chartPointAt K n r x) < ENNReal.ofReal D := by
  let k := B.index ∘ ρ
  let r n := sliceTime A (k n)
  have hk := (B.strictMono.comp hρ).tendsto_atTop
  have hr : Tendsto r atTop (𝓝 u) := (tendsto_sliceTime A hε).comp hk
  have hu : u < 0 := by
    have hs := interior_mono K.lim.times_subset ht
    change u ∈ interior (Iic (0 : ℝ)) at hs
    simpa only [interior_Iic,mem_Iio] using hs
  obtain ⟨δ,hδ,hmass⟩ := B.eventually_chartPointAt_mass (ρ := ρ) K ht hr hS hL hne
  let V : ℝ := 2*(C₀+1)^2 + 4*((bamlerHn 4 : ℝ) * (1-u))
  have hdepth : 0 ≤ 1-u := by linarith
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  obtain ⟨D,hD,hcapture⟩ := exists_radius_inter_of_moment hV hδ
  refine ⟨D,hD,?_⟩
  filter_upwards [hmass,hr.eventually_const_lt (sub_lt_self u zero_lt_one)] with n hn hlow
  obtain ⟨hw,hcore⟩ := hn
  let i := k n
  let j := ρ n
  let v := retainedTime A htan hT hε hzero hu i
  let st : physicalWindow j := ⟨r n,hw⟩
  let ν := (B.measures j).probability st
  let z : (B.flow j).Slice st := (A i).mark
  let U : Set ((B.flow j).Slice st) := B.chartPointAt K n (r n) '' L
  have hrow := B.map_sliceIsometry_probability j v hw
  have he : ν.toMeasure =
      (((A i).slab.measure (A i).slab.rescaled (A i).stage).probability (A i).slice).toMeasure :=
    hrow.symm.trans (retainedTime_probability A htan hT hε hzero hu i)
  have hg : (R).physicalMetricFamily i (r n) = _ := retainedTime_metric A htan hT hε hzero hu i
  have hball : 1 / 2 < ν.toMeasure (riemannianClosedBallOf (M := S.Space)
      ((R).physicalMetricFamily i (r n)) z C₀) := by
    rw [he,hg]
    exact hmark i
  have hmon := B.anchored_variance_le j v hw z hC₀ hball
  have hcomp : metricVariance (Measure.dirac z) ν.toMeasure ≤ ENNReal.ofReal V := by
    refine hmon.trans ?_
    change 2 * ENNReal.ofReal (C₀+1)^2 +
      4 * ENNReal.ofReal ((bamlerHn 4 : ℝ) * -(r n)) ≤ _
    have h₂ : -(r n) ≤ 1-u := by linarith
    dsimp only [V]
    rw [ENNReal.ofReal_add (p := 2*(C₀+1)^2) (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num : 0 ≤ (2:ℝ)),
      ENNReal.ofReal_pow (by linarith : 0 ≤ C₀+1),ENNReal.ofReal_mul (by norm_num : 0 ≤ (4:ℝ))]
    norm_num only [ENNReal.ofReal_ofNat]
    exact add_le_add_right (mul_le_mul_right (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left h₂ (bamlerHn 4).coe_nonneg)) 4) _
  obtain ⟨y,hy,⟨x,hx,rfl⟩⟩ := hcapture ν.toMeasure z U hcomp hcore.le
  refine ⟨x,hx,?_⟩
  let : MetricSpace S.Space := (B.flow j).metric st
  change dist (B.chartPointAt K n (r n) x) z < D at hy
  have hd := (edist_lt_ofReal.mpr hy)
  exact (edist_comm z _).trans_lt hd

end AnchoredBlowdownStage
end BryantBlueprint.SmoothCylindricalModel
