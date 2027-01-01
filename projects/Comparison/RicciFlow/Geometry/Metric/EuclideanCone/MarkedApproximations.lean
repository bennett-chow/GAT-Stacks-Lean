/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.EuclideanCone.LinkConvergence
import RicciFlow.Geometry.Metric.LocalCorrespondences

/-! Lifting link approximations to based and recentered correspondences on split cones. -/

noncomputable section

open Set WithLp Filter GromovHausdorff
open scoped Topology

namespace Metric.SplitCone

variable {k : ℕ} {Z W : Type*} [MetricSpace Z] [MetricSpace W]

/-- A dense finite-distortion link map lifts to a correspondence on genuine closed cone balls. -/
def linkCorrespondence (k : ℕ) (f : Z → W) {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (hd : ∀ a b, |dist (f a) (f b) - dist a b| ≤ δ)
    (hn : ∀ b, ∃ a, dist (f a) b ≤ δ) :
    BallCorrespondence (vertex : SplitCone k Z) (vertex : SplitCone k W) R (3 * (R * δ)) where
  rel x y := dist x vertex ≤ R ∧ dist y vertex ≤ R ∧ dist (mapLink f x) y ≤ R * δ
  center := ⟨(dist_self _).le.trans hR, (dist_self _).le.trans hR,
    (dist_self _).le.trans (mul_nonneg hR hδ)⟩
  distortion := by
    rintro x a y b ⟨_, _, hxa⟩ ⟨hy, _, hyb⟩
    have h₁ := abs_dist_mapLink_sub_le f hδ hd x y
    have h₂ := dist_dist_dist_le (mapLink f x) (mapLink f y) a b
    rw [Real.dist_eq] at h₂
    have h₃ := mul_le_mul_of_nonneg_right hy hδ
    have h₄ := abs_le.mp h₁
    have h₅ := abs_le.mp h₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  cover_left x hx := ⟨mapLink f x, hx, (dist_mapLink_vertex f x).trans_le hx,
    (dist_self _).le.trans (mul_nonneg hR hδ)⟩
  cover_right y hy := by
    obtain ⟨x, hx, hxy⟩ := exists_mapLink_near f hδ hn y
    exact ⟨x, hx.trans_le hy, hy, hxy.trans (mul_le_mul_of_nonneg_right hy hδ)⟩

/-- The graph lies in the correspondence on its entire source ball. -/
theorem linkCorrespondence_graph (k : ℕ) (f : Z → W) {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (hd : ∀ a b, |dist (f a) (f b) - dist a b| ≤ δ) (hn : ∀ b, ∃ a, dist (f a) b ≤ δ)
    {x : SplitCone k Z} (hx : dist x vertex ≤ R) :
    (linkCorrespondence k f hδ hR hd hn).rel x (mapLink f x) :=
  ⟨hx, (dist_mapLink_vertex f x).trans_le hx, (dist_self _).le.trans (mul_nonneg hR hδ)⟩

/-- For varying nonempty compact links converging in GH distance there are radial, exact-basepoint
approximations on every ball. Their angular errors tend to zero on the original sequence. -/
theorem exists_approximations_of_link_convergence (Z : ℕ → Type*) (W : Type*)
    [∀ i, MetricSpace (Z i)] [∀ i, CompactSpace (Z i)] [∀ i, Nonempty (Z i)]
    [MetricSpace W] [CompactSpace W] [Nonempty W]
    (h : Tendsto (fun i => ghDist (Z i) W) atTop (𝓝 0)) :
    ∃ (δ : ℕ → ℝ) (f : ∀ i, Z i → W), (∀ i, 0 ≤ δ i) ∧ Tendsto δ atTop (𝓝 0) ∧
      (∀ i a b, |dist (f i a) (f i b) - dist a b| ≤ δ i) ∧
      ∀ i b, ∃ a, dist (f i a) b ≤ δ i := by
  let u (i : ℕ) : ℝ := ghDist (Z i) W + 1 / ((i : ℝ) + 1)
  have hu : Tendsto u atTop (𝓝 0) := by
    simpa only [u, add_zero] using h.add tendsto_one_div_add_atTop_nhds_zero_nat
  have he (i : ℕ) : ghDist (Z i) W < u i := by
    dsimp [u]; exact lt_add_of_pos_right _ (by positivity)
  choose f hf hden using fun i => exists_approximation_of_ghDist_lt (he i)
  exact ⟨fun i => 2 * u i, f, fun i => mul_nonneg (by norm_num) (dist_nonneg.trans (he i).le),
    by simpa only [mul_zero] using hu.const_mul 2, hf, hden⟩

/-- A rank-zero split cone can be used as a pure cone with its specified tip. -/
def zeroIsometry (W : Type*) [MetricSpace W] : SplitCone 0 W ≃ᵢ EuclideanCone W where
  toFun x := x.snd
  invFun y := toLp 2 (0, y)
  left_inv x := by
    apply WithLp.ofLp_injective
    exact Prod.ext (Subsingleton.elim _ _) rfl
  right_inv _ := rfl
  isometry_toFun := by
    apply Isometry.of_dist_eq
    intro x y
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [prod_dist_sq_eq_of_L2, Subsingleton.elim x.fst y.fst, dist_self]
    simp

end Metric.SplitCone
