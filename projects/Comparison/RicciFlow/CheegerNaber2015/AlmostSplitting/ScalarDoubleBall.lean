/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.ScalarCoreApproximation
import RicciFlow.CheegerNaber2015.AlmostSplitting.ScalarOuterShell

/-!
# Cheeger–Naber Lemma 1.21(1), scalar target on the original doubled ball

The approximation preserves the centered harmonic coordinate and takes its
transverse component in the actual centered fiber of the source map. The source
is the full open single ball, and product-ball coverage uses the usual additive
boundary allowance for pointed metric approximations.
-/

noncomputable section

open Set Metric Manifold WithLp
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers

universe u
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

namespace ScalarSplittingObservation

/-- Finite scalar approximation on an original doubled observation ball,
with basedness, exact level retraction, distortion, and product-ball density. -/
theorem exists_pos_double_ball_approximation (n : ℕ) (hn : 2 ≤ n) {R ε : ℝ}
    (hR : 0 < R) (hε : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ∀ {δ : ℝ}, δ ≤ θ →
      ∀ b : ScalarSplittingObservation.{u} n (2 * R) δ,
      ∃ hp : b.center ∈ b.sourceLevel, ∃ ψ : ball b.center R → b.sourceLevel,
        (∀ x, b.centered x.val = 0 → (ψ x).val = x.val) ∧
        let F := fun x : ball b.center R => toLp 2 (b.centered x.val, ψ x)
        F ⟨b.center, mem_ball_self hR⟩ = toLp 2 (0, ⟨b.center, hp⟩) ∧
        (∀ x y, |dist (F x) (F y) - dist x.val y.val| ≤ ε) ∧
        ∀ q ∈ ball (toLp 2 (0, (⟨b.center,hp⟩ : b.sourceLevel))) (R - ε),
          ∃ x, dist (F x) q ≤ ε := by
  classical
  let κ := min (R / 8) (ε / 32)
  let P := R - κ
  let Q := R - 2 * κ
  have hκ : 0 < κ := lt_min (by positivity) (by positivity)
  have hκR : κ ≤ R / 8 := min_le_left ..
  have hκε : κ ≤ ε / 32 := min_le_right ..
  have hQ : 0 < Q := by dsimp [Q]; linarith
  have hQP : Q < P := by dsimp [Q,P]; linarith
  have hPR : P < R := sub_lt_self _ hκ
  have hP := hQ.trans hQP
  let η := min κ (κ ^ 2 / (4 * (R + κ)))
  have hη : 0 < η := lt_min hκ (by positivity)
  have hηκ : η ≤ κ := min_le_left ..
  have hbudget : Real.sqrt (2 * η * (2 * R + 2 * η)) ≤ κ := by
    apply (Real.sqrt_le_iff.mpr ⟨hκ.le,?_⟩)
    have hh := (le_div_iff₀ (by positivity : 0 < 4 * (R + κ))).mp
      (show η ≤ κ ^ 2 / (4 * (R + κ)) from min_le_right ..)
    nlinarith [mul_le_mul_of_nonneg_left hηκ hη.le]
  obtain ⟨d,hd,hproj⟩ := exists_pos_core_projection.{u} n hn hR hPR hη
  obtain ⟨l,hl,hlift⟩ := exists_pos_core_level_lift.{u} n hn hQ hQP hPR hη
  let θ := min 1 (min d l)
  have hθ1 : θ ≤ 1 := min_le_left ..
  refine ⟨θ, lt_min zero_lt_one (lt_min hd hl), hθ1, ?_⟩
  intro δ hδ b
  have hδd := hδ.trans ((min_le_right 1 (min d l)).trans (min_le_left ..))
  have hδl := hδ.trans ((min_le_right 1 (min d l)).trans (min_le_right ..))
  have hδ1 := hδ.trans hθ1
  obtain ⟨π,hfix,htravel,hdist⟩ := hproj hδd b
  obtain ⟨ρ,hρ,hρd⟩ := exists_radial_core_retraction b.center hP.le
    (b.exists_segment (by omega) b.center) (R := R)
  have hRκ : max (R - P) 0 = κ := by
    rw [max_eq_left (by linarith : 0 ≤ R - P)]; dsimp [P]; ring
  have hρd' (x : ball b.center R) : dist x.val (ρ x).val ≤ κ := hRκ ▸ hρd x
  have hρv (x : ball b.center R) : |b.centered x.val - b.centered (ρ x).val| ≤ 2 * κ := by
    have he : dist b.center (ρ x).val ≤ P := by rw [dist_comm]; exact (ρ x).property
    have hd' : dist (ρ x).val x.val ≤ κ := by rw [dist_comm]; exact hρd' x
    have hh := b.abs_centered_sub_le_of_room (by omega) (ρ x).val x.val
      (by dsimp [P] at he; linarith)
    have hmul := mul_nonneg (dist_nonneg (x := (ρ x).val) (y := x.val)) (sub_nonneg.mpr hδ1)
    exact hh.trans (by nlinarith)
  have hmem (x : b.M) (hx : x ∈ ball b.center R) (hf : b.centered x = 0) :
      x ∈ b.sourceLevel := ⟨b.mem_riemannianBall_iff.mpr (hx.trans (by linarith : R < 2 * R)),
      sub_eq_zero.mp hf⟩
  obtain ⟨ψ,hψ,hcore,hψd⟩ := exists_scalar_extension_to_ball b.center b.centered hκ.le hη.le
    hmem π hfix htravel hdist ρ hρ hρd' hρv
  let o : ball b.center R := ⟨b.center, mem_ball_self hR⟩
  let hp := hmem b.center (mem_ball_self hR) b.centered_center
  let b₀ : WithLp 2 (ℝ × b.sourceLevel) := toLp 2 (0, ⟨b.center,hp⟩)
  let F (x : ball b.center R) := toLp 2 (b.centered x.val, ψ x)
  refine ⟨hp,ψ,hψ,?_,fun x y => (hψd x y).trans (by linarith),?_⟩
  · have he : ψ o = ⟨b.center,hp⟩ := Subtype.ext (hψ o b.centered_center)
    change toLp 2 (b.centered b.center, ψ o) = _
    rw [he, centered_center]
  intro q hq
  change dist q b₀ < R - ε at hq
  have hqQ : dist q b₀ ≤ Q := by dsimp [Q]; linarith
  have hqa : |q.fst| ≤ R := by
    have hh := dist_fst_le q b₀
    change dist q.fst 0 ≤ _ at hh
    rw [Real.dist_eq, sub_zero] at hh
    linarith
  have hqy : dist q.snd.val b.center ≤ P :=
    (dist_snd_le q b₀).trans (hqQ.trans hQP.le)
  have hsq := prod_dist_sq_eq_of_L2 q b₀
  change dist q b₀ ^ 2 = dist q.fst 0 ^ 2 + dist q.snd.val b.center ^ 2 at hsq
  rw [Real.dist_eq, sub_zero, sq_abs] at hsq
  obtain ⟨x,hx,hxa,hxy⟩ := hlift hδl b q.snd q.fst
    (hsq ▸ (sq_le_sq₀ dist_nonneg hQ.le).mpr hqQ)
  let X₀ : closedBall b.center P := ⟨x,hx⟩
  let Y₀ : closedBall b.center P := ⟨q.snd.val,hqy⟩
  let X₁ : ball b.center R := ⟨x,hx.trans_lt hPR⟩
  have hFy : π Y₀ = q.snd := Subtype.ext (hfix Y₀ (sourceLevel_centered_eq_zero q.snd))
  have hFx : F X₁ = toLp 2 (q.fst, π X₀) := by
    change toLp 2 (b.centered x, ψ X₁) = _
    rw [hxa, hcore X₁ hx]
  have hh := (abs_le.mp (hdist X₀ Y₀)).2
  change dist (toLp 2 (b.centered x, π X₀)) (toLp 2 (b.centered q.snd.val, π Y₀)) -
    dist x q.snd.val ≤ η at hh
  rw [hxa, hFy, sourceLevel_centered_eq_zero q.snd] at hh
  have hnear := dist_transverse_le_of_calibrated_product_lift q.fst (π X₀) q.snd hη.le hqa
    (by linarith)
  have hdistq : dist (F X₁) q = dist (π X₀) q.snd := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [hFx, prod_dist_sq_eq_of_L2]
    simp
  exact ⟨X₁,hdistq ▸ hnear.trans (hbudget.trans (by linarith))⟩

end ScalarSplittingObservation

/-- Cheeger–Naber Lemma 1.21(1) in scalar target rank, or for any one
component of a higher-rank splitting. The source is exactly B₂R and the
transverse target carries the induced distance on the actual centered level. -/
theorem exists_pos_scalar_product_approximation (n : ℕ) (hn : 2 ≤ n) {R ε : ℝ}
    (hR : 0 < R) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 n) M) (_hg : RiemannianMetricComplete g) (p : M),
      RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ) * δ) →
      ∀ {k : ℕ} {u : Fin k → M → ℝ}, IsComponentSplittingOnBall g u p (2 * R) δ →
      ∀ j : Fin k,
        letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
        letI : PseudoMetricSpace M := g.toPseudoMetricSpace
        let T := scalarLevelInBall (riemannianBallOf g p (2 * R)) (u j) p
        ∃ hp : p ∈ T, ∃ ψ : ball p R → T,
          (∀ x, u j x.val = u j p → (ψ x).val = x.val) ∧
          let F := fun x : ball p R => toLp 2 (u j x.val - u j p, ψ x)
          F ⟨p, mem_ball_self hR⟩ = toLp 2 (0, ⟨p,hp⟩) ∧
          (∀ x y, |dist (F x) (F y) - dist x.val y.val| ≤ ε) ∧
          ∀ q ∈ ball (toLp 2 (0, (⟨p,hp⟩ : T))) (R - ε), ∃ x, dist (F x) q ≤ ε := by
  obtain ⟨δ,hd,hd1,H⟩ := ScalarSplittingObservation.exists_pos_double_ball_approximation.{u}
    n hn hR hε
  refine ⟨δ,hd,hd1,?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic k u hu j
  let b : ScalarSplittingObservation n (2 * R) δ :=
    { M := M, metric := g, complete := hg, center := p, rank := k, tuple := u, component := j,
      ricci := hRic, splitting := hu }
  obtain ⟨hp,ψ,hfix,hbase,hdist,hdense⟩ := H le_rfl b
  exact ⟨hp,ψ, fun x hx => hfix x (sub_eq_zero.mpr hx), hbase, hdist, hdense⟩

end DifferentialGeometry
