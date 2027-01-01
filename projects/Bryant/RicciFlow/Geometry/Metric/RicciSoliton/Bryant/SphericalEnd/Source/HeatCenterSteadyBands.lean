/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalAnchoredBandLift
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.HeatCenterCoreCapture
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PolarBandCapture

/-! # Uniformly bounded marked preimages on arbitrarily wide original steady bands -/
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
variable (B : PhysicalSourceSlabs (physicalSequence A htan hT hε hzero))
    {ρ : ℕ → ℕ} (hρ : StrictMono ρ) {D J : Set ℝ}
    {H : ℝ≥0} {C : Correspondence.{u, v} (fun o => (B.subsequencePairs ρ o).flow) D}
    (hS : Setting (B.subsequencePairs ρ) C J H)

variable [T2Space M] (ho : Tendsto order atTop atTop)

attribute [local irreducible] physicalSequence

set_option maxHeartbeats 900000 in
-- One fixed positive-mass chart core is used for every subsequent band width.
include hρ hS ho in
/-- A single uniform middle width contains a preimage of every moving heat center,
even when the width of the whole-link sheet is arbitrarily large. The fixed
positive-mass core is selected before specifying the outer width. -/
theorem exists_bounded_marked_steady_bands
    (hu : u < 0) (huQ : u ∈ (ofConjugateHeatFlowSupport μ).times)
    {ι : Type w} (K : ι → ConvergenceChart (B.subsequencePairs ρ) C J)
    [∀ i, Nonempty (K i).lim.Carrier] (hK : ∀ i, u ∈ interior (K i).lim.times)
    (e : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨u, huQ⟩ ≃ RoundCylinder)
    (he : ∀ x y, edist x y = cylinderSliceEDist ⟨u, hu⟩ (e x) (e y))
    (hcov : ∀ y, ∃ i p, e ((K i).lim.slice ⟨u, interior_subset (hK i)⟩ p) = y)
    (q₀ : RoundLink) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hmark : ∀ n, (A n).HasMajority hdom C₀) :
    ∃ b₀ > (0 : ℝ), ∃ W₀ ≥ b₀, ∀ a > W₀,
      let k := B.index ∘ ρ
      let W := roundBandOpen (-a) a
      ∃ (N : ℕ) (Φ : ℕ → W → M) (hf : ∀ n, IsLocalDiffeomorph I₄ I₄ ∞ (Φ n)),
        (∀ n, Function.Injective (Φ n)) ∧
        MetricCInfConvergenceOnCompacts
          (fun n => localPullMetric (scaleMetric ((d (k (n + N)) : ℝ) ^ 2)
            (sq_pos_of_pos (hd (k (n + N)))) g) (Φ n) (hf n))
          (roundBandMetric ⟨u, hu⟩ (-a) a) (roundBandMetric ⟨u, hu⟩ (-a) a) ∧
        ∀ᶠ n in atTop, ∃ y : W, y.val ∈ roundBandOpen (-b₀) b₀ ∧ Φ n y = x₀ (k (n + N)) := by
  classical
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
  let R₀ := 2 * (d₀ + 1) + L + 1
  let b₀ := 12 * R₀ + 1
  let W₀ := d₀ + b₀ + 1
  have hR₀ : 2 * (d₀ + 1) < R₀ := by dsimp [R₀]; linarith
  have hb₀ : 12 * R₀ < b₀ := lt_add_one _
  have hb₁ : 1 < b₀ := by dsimp [b₀]; linarith
  have hW₀ : d₀ + b₀ < W₀ := lt_add_one _
  have hLW : L ≤ 5 * R₀ := by dsimp [R₀]; linarith
  refine ⟨b₀,by linarith,W₀,by linarith,?_⟩
  intro a ha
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
  have hn' := eventually_mark_in_polar_middle ha t₀ (G ∘ σ) (s ∘ σ)
    (fun n => (hN (σ n) (Nat.le_add_left ..)).1)
    (fun n => (hN (σ n) (Nat.le_add_left ..)).2.1) (hconv.comp_subseq hσ)
    q₀ hd₀ hdiam one_pos hR₀ hb₀ hW₀ hLW hL.le
    (fun n => (A (k (σ n))).mark) (hσ.tendsto_atTop.eventually hn)
  have hm : ∀ᶠ n in atTop, (A (k n)).mark ∈ s n '' (roundBandOpen (-b₀) b₀ : Set (Euc 4)) := by
    obtain ⟨N',hN'⟩ := eventually_atTop.mp hn'
    filter_upwards [eventually_ge_atTop (N + N')] with n hbound
    obtain ⟨x,hx,heq⟩ := hN' (n-N) (by omega)
    have heσ : σ (n-N) = n := by dsimp [σ]; omega
    exact ⟨roundPolarMap x,⟨x,hx,rfl⟩,(congrArg (fun j => s j (roundPolarMap x)) heσ).symm.trans
      (heq.trans (congrArg (fun j => (A (k j)).mark) heσ))⟩
  obtain ⟨N',Φ,hf,hinj,hmetric,htransfer⟩ := lift_captured_polar_sheet A htan hT hε hzero B
    hρ hS ho hu K hK s j T' hT' hs hconv
  exact ⟨N',Φ,hf,hinj,hmetric,htransfer _ (hsub hba) hm⟩

end AnchoredBlowdownStage
end BryantBlueprint.SmoothCylindricalModel
