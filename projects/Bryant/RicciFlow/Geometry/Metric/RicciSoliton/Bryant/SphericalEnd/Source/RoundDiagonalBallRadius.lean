/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.HeatCenterSteadyBands
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PolarBandBallCapture
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalChartCoreRadius
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StageCurvatureTest
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundCoveredSlice

/-! # Uniform original curvature radii on the whole marked ball at the round seed -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open Bamler.MetricFlow Bamler.SmoothFlow
open scoped Topology Manifold ContDiff NNReal ENNReal
namespace BryantBlueprint.SmoothCylindricalModel
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u v w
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
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Bamler.Structure
attribute [local irreducible] physicalSequence

include htan hT hε hzero in
/-- A round diagonal with a bounded majority mark gives a uniform two-sided curvature
radius on an entire prescribed ball of the original closed sources. Both the center
and the central time are the ones originally selected on each stage. -/
theorem exists_ball_radius_of_round_diagonal
    (hu : u < 0) (hfut : (ofConjugateHeatFlowSupport μ).flow.IsFutureContinuous)
    (hH : (ofConjugateHeatFlowSupport μ).flow.IsHConcentrated (bamlerHn 4))
    (hround : IsRoundShrinkingCylinder (ofConjugateHeatFlowSupport μ)) (q₀ : RoundLink)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hmark : ∀ n, (A n).HasMajority hdom C₀)
    (D₀ : ℝ) (hD₀ : 0 ≤ D₀) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ a > (0 : ℝ), ∀ᶠ n in atTop,
      (A (κ n)).HasBallCurvatureRadius hdom D₀ a := by
  classical
  obtain ⟨B⟩ := (R).nonempty_physicalSourceSlabs
  obtain ⟨v⟩ := (ofConjugateHeatFlowSupport μ).nonempty_slice ⟨0, mem_Iic.mpr le_rfl⟩
  obtain ⟨D⟩ := B.nonempty_radiusAtlas hH hfut v
  obtain ⟨huQ,e,he,ι,idx,hn₀,hK₀,hcov⟩ := D.exists_covered_round_slice hround hu
  let K (i : ι) := D.chart (idx i)
  let (i : ι) : Nonempty (K i).lim.Carrier := hn₀ i
  let ρ := D.index
  have hρ := D.strictMono
  have hS := D.setting
  have hK (i : ι) : u ∈ interior (K i).lim.times := hK₀ i
  let k := B.index ∘ ρ
  let r n := sliceTime A (k n)
  have hk := (B.strictMono.comp hρ).tendsto_atTop
  have hr : Tendsto r atTop (𝓝 u) := (tendsto_sliceTime A hε).comp hk
  obtain ⟨i,z,hz⟩ := hcov (q₀,0)
  let E := K i
  let χ := e ∘ E.lim.slice ⟨u,interior_subset (hK i)⟩
  have hreg := regularChart_round_slice_of_leftAccumulation E.lim
    ⟨u,interior_subset (hK i)⟩ hu (isLeftAccumulationTime_Iic hu.le) e he z
  have hloc : IsLocalDiffeomorph (𝓡 E.lim.dim) I₄ ∞ (roundPolarMap ∘ χ) :=
    isLocalDiffeomorph_comp roundPolarMap_localDiffeomorph hreg.2.1
  let U := roundBandOpen (-1) 1
  have hp : (roundPolarMap ∘ χ) z ∈ U := by
    change roundPolarMap (e ((K i).lim.slice ⟨u,interior_subset (hK i)⟩ z)) ∈ U
    rw [hz]
    exact ⟨(q₀,0),⟨mem_univ _,by norm_num,by norm_num⟩,rfl⟩
  let : LocallyCompactSpace E.lim.Carrier := ChartedSpace.locallyCompactSpace (Euc E.lim.dim) _
  obtain ⟨Z,hZ,hzZ,hZU⟩ := exists_compact_subset
    (U.isOpen.preimage hloc.contMDiff.continuous) hp
  obtain ⟨L,hL,hnear⟩ := eventually_core_meets_marked_ball A htan hT hε hzero B hρ hS E
    (hK i) hZ ⟨z,hzZ⟩ hC₀ hmark
  let t₀ : Iio (0 : ℝ) := ⟨u, hu⟩
  let h₃ := scaleMetric (-4 * u) (by linarith) (roundMetric (E := Euc 4) (n := 3))
  obtain ⟨d₀,hd₀,hdiam⟩ := exists_finite_round_link_distance_bound h₃
  let R₀ := 2 * (d₀ + 1) + L + D₀ + 1
  let b₀ := 12 * R₀ + 1
  let W₀ := d₀ + b₀ + 1
  have hR₀ : 2 * (d₀ + 1) < R₀ := by dsimp [R₀]; linarith
  have hb₀ : 12 * R₀ < b₀ := lt_add_one _
  have hb₁ : 1 < b₀ := by dsimp [b₀]; linarith
  have hW₀ : d₀ + b₀ < W₀ := lt_add_one _
  have hLW : L+D₀ ≤ 5 * R₀ := by dsimp [R₀]; linarith
  let a := W₀+1
  have ha : W₀ < a := lt_add_one _
  let W := roundBandOpen (-a) a
  have ha₁ : 1 < a := by linarith
  have hba : b₀ < a := by linarith
  have hsub {v : ℝ} (hv : v < a) : (roundBandOpen (-v) v : Set (Euc 4)) ⊆ W :=
    image_mono (Set.prod_mono Subset.rfl (fun y hy => ⟨by linarith [hy.1],by linarith [hy.2]⟩))
  obtain ⟨s,m,j,T',hT',hs,hconv,hcores⟩ := B.exists_round_physical_band_with_inner_cores hS
    hr huQ hu K hK e he hcov (a := -a) (b := a) (by linarith)
  have hinner := hcores E (hK i) Z hZ U (hsub ha₁) hZU
  let G n := (R).physicalMetricFamily (k n) (r n)
  have hn : ∀ᶠ n in atTop, ∃ y ∈ s n '' (U : Set (Euc 4)),
      riemannianEDistOf (M := S.Space) (G n) (A (k n)).mark y < ENNReal.ofReal L := by
    filter_upwards [hnear,hinner] with n hn hcore
    obtain ⟨x,hx,hclose⟩ := hn
    exact ⟨_,hcore (mem_image_of_mem _ hx),hclose⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hs
  let σ n := n + N
  have hσ : StrictMono σ := fun _ _ hj => Nat.add_lt_add_right hj N
  have hn' := eventually_ball_in_polar_middle ha t₀ (G ∘ σ) (s ∘ σ)
    (fun n => (hN (σ n) (Nat.le_add_left ..)).1)
    (fun n => (hN (σ n) (Nat.le_add_left ..)).2.1) (hconv.comp_subseq hσ)
    q₀ hd₀ hdiam one_pos hR₀ hb₀ hW₀ hLW hD₀ hL.le
    (fun n => (A (k (σ n))).mark) (hσ.tendsto_atTop.eventually hn)
  have hbnd (j' : Fin m) := D.eventually_uniform_chartPointAt_radius (K (j j')) (hK _) hu
    (T' j') (hT' j') hr (fun z _ => D.radius_pos_of_round_seed hround.roundSlices
      (AEIsometry.refl (ofConjugateHeatFlowSupport μ)) _ hu)
  choose rad hrad hp using hbnd
  have hall : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ j' : Fin m, a < rad j' := by
    apply eventually_all.mpr
    intro j'
    exact nhdsWithin_le_nhds (gt_mem_nhds (hrad j'))
  have hcap : 0 < min 1 (Real.sqrt (-u/4)) :=
    lt_min one_pos (Real.sqrt_pos.mpr (by linarith))
  have hpositive : ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a := self_mem_nhdsWithin
  obtain ⟨v,hv,hle,hsml⟩ := (hpositive.and (hall.and
    (nhdsWithin_le_nhds (gt_mem_nhds hcap)))).exists
  have hsq : v^2 ≤ -u/4 := (Real.le_sqrt (by linarith) (by linarith)).mp
    (hsml.le.trans (min_le_right ..))
  have hv₁ : v ≤ 1 := hsml.le.trans (min_le_left ..)
  have h1 : v^2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hv.le hv₁ 2
  have hα : StrictMono (k ∘ σ) := (B.strictMono.comp hρ).comp hσ
  refine ⟨k ∘ σ,hα,v,hv,?_⟩
  have hclock : Tendsto (fun n => (ρ (σ n) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hρ.comp hσ).tendsto_atTop
  have hlarge := hclock.eventually_gt_atTop (-u+3)
  have hrad' : ∀ᶠ n in atTop, ∀ j' : Fin m, ∀ x ∈ T' j', ENNReal.ofReal (rad j') <
      curvatureRadius (B.originalSolution (ρ n)) (B.chartPointAt (K (j j')) n (r n) x) (r n) :=
    eventually_all.mpr hp
  filter_upwards [hn',hσ.tendsto_atTop.eventually hrad',hlarge,
    (hr.comp hσ.tendsto_atTop).eventually_const_lt (sub_lt_self u one_pos),
    (hr.comp hσ.tendsto_atTop).eventually_lt_const (show u < u/2 by linarith)]
    with n hball hjet hdep hrl hrh
  apply stage_test_of_radius A htan hT hε hzero B (ρ (σ n)) hv
  · intro s hs
    change -(((ρ (σ n) : ℕ) : ℝ)+1) < s ∧ s ≤ 0
    change |s-r (σ n)| ≤ v^2 at hs
    simp only [Function.comp_apply] at hrl hrh
    obtain ⟨hl,hu'⟩ := abs_le.mp hs
    constructor <;> linarith only [hdep,hrl,hrh,hl,hu',h1,hsq,hu]
  · intro z hz
    obtain ⟨x,hx,hxz⟩ := hball z hz
    have hm := (hN (σ n) (Nat.le_add_left ..)).2.2
    have hmem : roundPolarMap x ∈ roundBandOpen (-a) a :=
      mem_image_of_mem _ ⟨mem_univ _,by constructor <;> linarith [hx.2.1,hx.2.2]⟩
    have hzs : z ∈ s (σ n) '' (roundBandOpen (-a) a : Set (Euc 4)) := ⟨_,hmem,hxz⟩
    obtain ⟨j',y,hy,hzy⟩ := mem_iUnion.mp (hm hzs)
    rw [← hzy]
    exact (ENNReal.ofReal_le_ofReal (hle j').le).trans_lt (hjet j' y hy)

end AnchoredBlowdownStage
end BryantBlueprint.SmoothCylindricalModel
