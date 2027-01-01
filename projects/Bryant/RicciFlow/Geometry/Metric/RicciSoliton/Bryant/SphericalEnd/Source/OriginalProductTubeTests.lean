/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OriginalProductTimeControl
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedTubeTests

/-! # Metric, compact coverage and curvature tests in the original closed flows -/
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry Bamler Bamler.MetricFlow Bamler.SmoothFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open scoped Topology ENNReal NNReal Manifold ContDiff
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
open SmoothCylindricalModel.AnchoredBlowdownStage SteadyTranslation
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩
private local instance : ConnectedSpace RoundLink := Subtype.connectedSpace
  (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank
    (by simp : 1 < Module.finrank ℝ (Euc 4))) 0 (by norm_num : 0 ≤ (1 : ℝ)))
variable {S : ClosedFlowSource.{u}} {V : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {R : PhysicalTangentSequence S V} (B : PhysicalSourceSlabs R)
    {h : SmoothRiemannianMetric (𝓡 3) RoundLink} {o : RoundLink} {u : ℝ} {clock : ℕ → ℝ}
    {mark : ℕ → S.Space}
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
local notation "g₀" => SmoothRiemannianMetric.prod (euclideanMetric (E := ℝ)) h
local notation "X" => RiemannianSlice g₀
local notation "O" => (RiemannianSlice.ofManifold g₀ (0, o))
local notation "G" => (fun j : ℕ => R.physicalMetricFamily (B.index j))
variable (E : OriginalProductCharts S h o
  (fun j => R.physicalMetricFamily (B.index j)) clock mark u)

private theorem metric_closedBall_eq_product {r : ℝ} (hr : 0 ≤ r) :
    (closedBall O r : Set X) = riemannianClosedBallOf g₀ (0, o) r := by
  ext p
  rw [mem_closedBall,dist_comm,RiemannianSlice.dist_eq]
  change _ ≤ r ↔ riemannianEDistOf _ _ _ ≤ _
  rw [← ENNReal.ofReal_le_ofReal_iff hr,ENNReal.ofReal_toReal (riemannianEDistOf_ne_top _ _ _)]
  rfl

private theorem abs_distortion_le {a b r ε L : ℝ} (ha : a ≤ 2 * r) (hL : 1 ≤ L)
    (hε : 0 ≤ ε) (hfac : (L - 1) * (2 * r) ≤ ε)
    (hab : a ≤ L * b) (hba : b ≤ L * a) : |b - a| ≤ ε := by
  have he := (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hL)).trans hfac
  apply abs_le.mpr
  constructor
  · rcases le_total a b with h | h
    · linarith only [h,hε]
    · have hb := (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hL)).trans he
      linarith only [hb,hab]
  · linarith only [hba,he]

private theorem capture_curvature_pair
    (z : ℕ → X → S.Space) (hz : ∀ n (v : X), z n v = E.chart n
      ((RiemannianSlice.ofManifold g₀).symm v))
    (C : ℕ → ℝ) (δ η : ℝ) (hη : η ≤ δ)
    (hreal : ∀ j t x y, riemannianEDistOf ((G) j t) x y =
      ENNReal.ofReal (B.originalDist j t x y))
    (hcapture : ∀ r : ℝ, 0 ≤ r → ∀ᶠ n in atTop, ∀ t : ℝ, |t-u| ≤ η →
      riemannianClosedBallOf ((G) n t) (z n O) r ⊆ z n '' closedBall O (2*(r+1)))
    (hcurv : ∀ j, ∀ r : ℝ, 0 ≤ r → ∀ᶠ n in atTop,
      ∀ q ∈ riemannianClosedBallOf g₀ (0,o) r, ∀ w : ℝ, |w-u| ≤ δ →
        curvDerivNorm j ((G) n w) (E.chart n q) ≤ C j) (A : ℝ) :
    ∀ᶠ n in atTop, ∀ t : ℝ, |t-u| ≤ η → ∀ y : S.Space,
      B.originalDist n t (z n O) y ≤ A → ∀ w : ℝ, |w-u| ≤ η →
        curvDerivNorm 0 ((G) n w) y ≤ C 0 ∧ curvDerivNorm 1 ((G) n w) y ≤ C 1 := by
  let r := max A 0
  have hr' : 0 ≤ r := le_max_right ..
  let D := 2*(r+1)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  filter_upwards [hcapture r hr',hcurv 0 D hD,hcurv 1 D hD] with n hn h₀ h₁
  intro t ht y hy w hw
  have hmem : y ∈ riemannianClosedBallOf ((G) n t) (z n O) r := by
    change riemannianEDistOf _ _ _ ≤ _
    rw [hreal]
    exact ENNReal.ofReal_le_ofReal (hy.trans (le_max_left ..))
  obtain ⟨v,hv,hvy⟩ := hn t ht hmem
  let q := (RiemannianSlice.ofManifold g₀).symm v
  have hq : q ∈ riemannianClosedBallOf g₀ (0,o) D := by
    rw [metric_closedBall_eq_product (h := h) (o := o) hD] at hv
    exact hv
  have htime : |w-u| ≤ δ := hw.trans hη
  have h₀' := h₀ q hq w htime
  have h₁' := h₁ q hq w htime
  have hlabel : E.chart n q = y := (hz n v).symm.trans hvy
  rw [hlabel] at h₀' h₁'
  exact And.intro h₀' h₁'

set_option maxHeartbeats 1200000 in
-- The four physical estimates retain the same metric and labels at every slice.
/-- The intrinsic product marking supplies the original ambient distance tests at
all approaching times, the compact cover of the earlier majority ball, and uniform
curvature bounds on every bounded ambient ball. -/
theorem exists_original_tube_tests_of_charts (hu : u < 0) (hs : Tendsto clock atTop (𝓝 u))
    (Rmaj : ℝ) :
    ∃ η > (0 : ℝ), B.OriginalTubeTests O u η
      (fun j p => E.chart j ((RiemannianSlice.ofManifold g₀).symm p))
      (fun j => riemannianClosedBallOf ((G) j (clock j)) (mark j) Rmaj) := by
  classical
  let : PathConnectedSpace S.Space := S.pathConnectedSpace (R.time 0) (R.pole 0)
  have hflow (a b : ℝ) (hb : b < 0) :
      ∀ᶠ n in atTop, RicciFlow.Geometry.Flow.IsRicciFlowOn ((G) n) (Icc a b) := by
    filter_upwards [eventually_subset_physicalWindow a b (fun _ h => h.2.trans hb.le)] with n hn
    exact (B.ricci n).mono hn
  obtain ⟨δ,hδ,C,hcurv⟩ := E.curvature
  have hwindow := E.exists_quadratic_window hu hs hflow
  obtain ⟨τ,hτ,hr⟩ := hwindow 2 (by norm_num)
  let η := min δ τ
  have hη : 0 < η := lt_min hδ hτ
  let z := fun (j : ℕ) (p : X) => E.chart j ((RiemannianSlice.ofManifold g₀).symm p)
  have hreal (j : ℕ) (t : ℝ) (x y : S.Space) :
      riemannianEDistOf ((G) j t) x y = ENNReal.ofReal (B.originalDist j t x y) :=
    (ENNReal.ofReal_toReal (riemannianEDistOf_ne_top _ _ _)).symm
  have hdist (L : ℝ) (hL : 1 < L) :
      ∃ θ > (0 : ℝ), ∀ r : ℝ, 0 ≤ r → ∀ᶠ n in atTop,
        ∀ t : ℝ, |t-u| ≤ θ → ∀ x ∈ closedBall O r, ∀ y ∈ closedBall O r,
          dist x y ≤ L * B.originalDist n t (z n x) (z n y) ∧
            B.originalDist n t (z n x) (z n y) ≤ L * dist x y := by
    obtain ⟨θ,hθ,hθq⟩ := hwindow L hL
    refine ⟨θ,hθ,?_⟩
    intro r hrr
    filter_upwards [hθq (3*r+1) (by positivity)] with n hn
    intro t ht x hx y hy
    rw [metric_closedBall_eq_product hrr] at hx hy
    exact ambient_distance_comparison_on_ball g₀ ((G) n t) (E.chart n) (0,o) hrr
      (one_pos.trans hL) (isCompact_axial_product_ball h) hn.1 (hn.2 t ht) hx hy
  have hrough (r : ℝ) (hrr : 0 ≤ r) : ∀ᶠ n in atTop, ∀ t : ℝ, |t-u| ≤ η →
      ∀ x ∈ closedBall O r, ∀ y ∈ closedBall O r,
        B.originalDist n t (z n x) (z n y) ≤ 2*dist x y := by
    filter_upwards [hr (3*r+1) (by positivity)] with n hn
    intro t ht x hx y hy
    rw [metric_closedBall_eq_product hrr] at hx hy
    exact (ambient_distance_comparison_on_ball g₀ ((G) n t) (E.chart n) (0,o) hrr
      (by norm_num : 0 < (2:ℝ)) (isCompact_axial_product_ball h) hn.1
      (hn.2 t (ht.trans (min_le_right ..))) hx hy).2
  have hcapture (r : ℝ) (hrr : 0 ≤ r) :
      ∀ᶠ n in atTop, ∀ t : ℝ, |t-u| ≤ η →
        riemannianClosedBallOf ((G) n t) (z n O) r ⊆
          z n '' closedBall O (2*(r+1)) := by
    let D := 2*(r+1)
    have hD : 0 < D := by dsimp [D]; linarith
    filter_upwards [hr D hD.le] with n hn
    intro t ht y hy
    have hcap :=
      DifferentialGeometry.PartialDiffeomorph.ball_subset_image_closedBall_of_metric_lower
      g₀ ((G) n t) (E.chart n) (0,o) hD (by norm_num : 0 < (2:ℝ))
      (isCompact_axial_product_ball h _ _) hn.1
      (fun x hx v => (hn.2 t (ht.trans (min_le_right ..)) x hx v).1)
    obtain ⟨x,hx,hxy⟩ := hcap (hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hrr).mpr
      (by dsimp [D]; linarith)))
    refine ⟨(RiemannianSlice.ofManifold g₀) x,?_,hxy⟩
    rw [metric_closedBall_eq_product hD.le]
    exact hx
  refine ⟨η,hη,?_⟩
  constructor
  · intro t ht r ε he
    let r' := max r 0
    have hr' : 0 ≤ r' := le_max_right ..
    let L := 1 + ε/(2*r'+1)
    have hL : 1 < L := lt_add_of_pos_right _ (div_pos he (by positivity))
    have hf : (L-1)*(2*r') ≤ ε := by
      dsimp only [L]
      rw [add_sub_cancel_left]
      have hle : 2*r' ≤ 2*r'+1 := by linarith
      exact (mul_le_mul_of_nonneg_left hle (div_nonneg he.le (by positivity))).trans_eq
        (div_mul_cancel₀ _ (by positivity))
    obtain ⟨θ,hθ,h⟩ := hdist L hL
    filter_upwards [Metric.tendsto_nhds.mp ht θ hθ] with k hk
    filter_upwards [h r' hr'] with n hn
    intro x hx y hy
    have hx' := closedBall_subset_closedBall (le_max_left r 0) hx
    have hy' := closedBall_subset_closedBall (le_max_left r 0) hy
    obtain ⟨h₁,h₂⟩ := hn (t k) (show |t k-u| ≤ θ from hk.le) x hx' y hy'
    have hxy := dist_triangle x O y
    have hy₀ := mem_closedBall.mp hy'
    rw [dist_comm y O] at hy₀
    exact abs_distortion_le (by linarith [mem_closedBall.mp hx']) hL.le he.le hf h₁ h₂
  · intro r
    let r' := max r 0
    have hr' : 0 ≤ r' := le_max_right ..
    refine ⟨2*r',?_⟩
    filter_upwards [hrough r' hr'] with n hn
    intro t ht q hq
    have hq' := closedBall_subset_closedBall (le_max_left r 0) hq
    have h := hn t ht O (mem_closedBall_self hr') q hq'
    exact h.trans (mul_le_mul_of_nonneg_left
      (by simpa only [dist_comm O] using mem_closedBall.mp hq') (by norm_num))
  · intro q hq
    let r := max 0 Rmaj
    let D := 2*(r+1)
    have hr₀ : 0 ≤ r := le_max_left ..
    have hD : 0 ≤ D := by dsimp [D]; positivity
    let K := closedBall O D
    have hK : IsCompact K := by
      rw [show K = riemannianClosedBallOf g₀ (0,o) D from metric_closedBall_eq_product hD]
      exact isCompact_axial_product_ball h _ _
    obtain ⟨F,hF₁,hF₂,hcov⟩ := hK.elim_finite_subcover_image
      (b := K) (c := fun p => ball p (q/3)) (fun _ _ => isOpen_ball)
      (fun y hy => mem_iUnion₂.mpr ⟨y,hy,mem_ball_self (by positivity)⟩)
    refine ⟨hF₂.toFinset,?_⟩
    filter_upwards [hcapture r hr₀,hrough D hD,E.marked,Metric.tendsto_nhds.mp hs η hη]
      with n hn hd hm hsn
    intro t ht y hy
    have hmem : y ∈ riemannianClosedBallOf ((G) n (clock n)) (z n O) r := by
      change riemannianEDistOf _ (E.chart n (0,o)) _ ≤ _
      rw [hm]
      exact hy.trans (ENNReal.ofReal_le_ofReal (le_max_right ..))
    obtain ⟨v,hv,hvy⟩ := hn (clock n) (show |clock n-u| ≤ η from hsn.le) hmem
    obtain ⟨p,hp,hvp⟩ := mem_iUnion₂.mp (hcov hv)
    refine mem_iUnion₂.mpr ⟨p,hF₂.mem_toFinset.mpr hp,?_⟩
    change riemannianEDistOf _ (z n p) y < _
    rw [← hvy,hreal, ENNReal.ofReal_lt_ofReal_iff hq]
    have hh := hd t ht p (hF₁ hp) v hv
    have hdv := mem_ball.mp hvp
    rw [dist_comm] at hdv
    linarith
  · exact ⟨C 0,C 1,capture_curvature_pair B E z (fun _ _ => rfl) C δ η
      (min_le_left ..) hreal hcapture hcurv⟩

end BryantBlueprint.PhysicalSourceSlabs
