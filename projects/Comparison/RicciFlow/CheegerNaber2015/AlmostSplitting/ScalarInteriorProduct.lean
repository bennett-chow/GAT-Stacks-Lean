/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.ScalarProductDensity
import RicciFlow.CheegerNaber2015.AlmostSplitting.ScalarProductDistortion

/-!
# Finite interior scalar almost splitting with the actual original level

On a fixed interior ball the original centered scalar coordinate and an
actual level projection give a based Gromov–Hausdorff approximation.
The input buffer factor 120 is fixed independently of the target tolerance.
-/

noncomputable section

open Set Metric Manifold WithLp Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers

local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u

/-- The exact centered scalar level inside the source domain. Outside values of
the globally represented scalar function do not enter this transverse metric. -/
def scalarLevelInBall {M : Type*} (U : Set M) (f : M → ℝ) (p : M) : Set M :=
  {y | y ∈ U ∧ f y = f p}

/-- Finite-radius scalar almost splitting using the literal original centered
coordinate, the induced distance on its true level, and a uniform fixed input
buffer. The map fixes level points and approximates the whole buffered product ball. -/
theorem exists_pos_scalar_fixed_buffer_product_tolerance
    (n : ℕ) (hn : 2 ≤ n) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 n) M) (_hg : RiemannianMetricComplete g) (p : M),
      RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ) * δ) →
      ∀ {k : ℕ} {u : Fin k → M → ℝ}, IsComponentSplittingOnBall g u p (120 * R) δ →
      ∀ j : Fin k,
        letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
        letI : PseudoMetricSpace M := g.toPseudoMetricSpace
        let T := scalarLevelInBall (riemannianBallOf g p (120 * R)) (u j) p
        ∃ hp : p ∈ T, ∃ π : ball p R → T,
          (∀ x, u j x.val = u j p → (π x).val = x.val) ∧
          let F := fun x : ball p R => toLp 2 (u j x.val - u j p, π x)
          F ⟨p, mem_ball_self hR⟩ = toLp 2 (0, ⟨p, hp⟩) ∧
          (∀ x y, |dist (F x) (F y) - dist x.val y.val| ≤ ε) ∧
          ∀ q ∈ ball (toLp 2 (0, (⟨p, hp⟩ : T))) (R - ε), ∃ x, dist (F x) q ≤ ε := by
  let budget (s : ℝ) := Real.sqrt (2 * s * (2 * R + 2 * s)) + s
  have hb : Continuous budget := by dsimp [budget]; fun_prop
  have hzero : budget 0 = 0 := by norm_num [budget]
  obtain ⟨a, ha, hsmall⟩ := Metric.eventually_nhds_iff.mp
    (hb.continuousAt.tendsto.eventually (gt_mem_nhds (by rwa [hzero] : budget 0 < ε)))
  let η := min R (a / 2)
  have hη : 0 < η := lt_min hR (by positivity)
  have hηR : η ≤ R := min_le_left ..
  have hηa : η < a := (min_le_right ..).trans_lt (by linarith)
  have he := (hsmall (y := η) (by simpa [Real.dist_eq, abs_of_pos hη] using hηa)).le
  have hηε : η ≤ ε := (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans he
  obtain ⟨θ, hθ, hθ1, hprod⟩ := exists_pos_scalar_product_distortion_tolerance.{u} n hn
    (by positivity : 0 < 3 * R) hη
  obtain ⟨τ, hτ, _, hlift⟩ := exists_pos_interior_scalar_level_tolerance.{u} n (by omega) hR hR.le
    (by linarith : R + R < 120 * R) hη
  let δ := min θ τ
  have hd : 0 < δ := lt_min hθ hτ
  have hdθ : δ ≤ θ := min_le_left ..
  have hdτ : δ ≤ τ := min_le_right ..
  have hd1 := hdθ.trans hθ1
  refine ⟨δ, hd, hd1, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic k u hu j
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let T := scalarLevelInBall (riemannianBallOf g p (120 * R)) (u j) p
  have hp : p ∈ T := by
    refine ⟨?_, rfl⟩
    change riemannianEDistOf g p p < ENNReal.ofReal (120 * R)
    rw [riemannianEDistOf_self, ENNReal.ofReal_pos]; positivity
  have hweak : RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ)) := by
    simpa using RicciBoundedBelow.mono_deficit hd1 hRic
  obtain ⟨proj, hfix, _, hdist⟩ := hprod M g hg p (RicciBoundedBelow.mono_deficit hdθ hRic)
    (by convert hu.mono hdθ using 1; ring) j
  have hclosed (t : ℝ) (ht : 0 ≤ t) : riemannianClosedBallOf g p t = closedBall p t := by
    ext y
    change edist p y ≤ ENNReal.ofReal t ↔ dist y p ≤ t
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff ht, dist_comm]
  let inc (x : closedBall p (3 * R)) : riemannianClosedBallOf g p (3 * R) :=
    ⟨x.val, by rw [hclosed _ (by positivity)]; exact x.property⟩
  let π (x : closedBall p (3 * R)) : T := ⟨(proj (inc x)).val,
    riemannianBallOf_mono _ _ (by linarith : 2 * (3 * R) ≤ 120 * R) (proj (inc x)).property.1,
    (proj (inc x)).property.2⟩
  let f (x : M) := u j x - u j p
  let F (x : closedBall p (3 * R)) := toLp 2 (f x.val, π x)
  have hf (x : closedBall p (3 * R)) (hx : x.val ∈ T) : π x = ⟨x.val, hx⟩ :=
    Subtype.ext (hfix (inc x) hx.2)
  have herr (x y : closedBall p (3 * R)) : |dist x.val y.val - dist (F x) (F y)| ≤ η := by
    have hh := hdist (inc x) (inc y)
    have he := prod_dist_sq_eq_of_L2 (F x) (F y)
    change dist (F x) (F y) ^ 2 = dist (f x.val) (f y.val) ^ 2 + dist (π x).val (π y).val ^ 2 at he
    rw [Real.dist_eq, sq_abs, show f x.val - f y.val = u j x.val - u j y.val from
      sub_sub_sub_cancel_right ..] at he
    rw [← Real.sqrt_sq (dist_nonneg (x := F x) (y := F y)), he]
    exact hh
  let incR (x : ball p R) : closedBall p (3 * R) := ⟨x.val,
    ball_subset_closedBall (ball_subset_ball (show R ≤ 3 * R by linarith) x.property)⟩
  refine ⟨hp, fun x => π (incR x), fun x hx => hfix (inc (incR x)) hx, ?_, ?_, ?_⟩
  · dsimp only
    rw [sub_self, hf _ hp]
  · intro x y
    rw [abs_sub_comm]
    exact (herr (incR x) (incR y)).trans hηε
  · intro q hq
    apply exists_mem_ball_near_product_of_scalar_lifting p f hp
      (fun y hy => sub_eq_zero.mpr hy.2) hR hη.le hηR he π hf herr _ q hq
    intro y hy hyR t ht
    obtain ⟨z, _, hz, hdz⟩ := hlift M g hg p hweak (hu.mono hdτ) j y
      (by rw [hclosed R hR.le]; exact ball_subset_closedBall hyR) (t + u j p)
      (by simpa [hy.2] using ht)
    refine ⟨z, by dsimp [f]; linarith, ?_⟩
    change (riemannianEDistOf g z y).toReal ≤ |t| + η
    rw [riemannianEDistOf_comm]; simpa [hy.2] using hdz

end DifferentialGeometry
