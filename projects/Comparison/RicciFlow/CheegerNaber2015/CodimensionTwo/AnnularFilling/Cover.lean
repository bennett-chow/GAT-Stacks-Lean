import RicciFlow.CheegerNaber2015.CodimensionTwo.AnnularFilling.CylinderEstimate
import RicciFlow.CheegerNaber2015.CodimensionTwo.AnnularFilling.Window

/-! Coverage of the original low joint levels by the finite smooth annular embedding. -/
noncomputable section
open Set Metric
namespace Metric.SplitCone
variable {k : ℕ} {Z X : Type*} [MetricSpace Z] [CompactSpace Z] [MetricSpace X]
local notation:max "Param" k:arg => (EuclideanSpace ℝ (Fin k) × ℝ)
local notation:max "center" k:arg => ((0, 1) : Param k)
variable {p : X} {A : X → SplitCone k Z} {P : X → (Param k)} {ψ : (Param k) × Z → X}

theorem coarse_window_subset_cylinder (h₀ : A p = vertex)
    (hd : ∀ x ∈ closedBall p 2, ∀ y ∈ closedBall p 2, |dist (A x) (A y) - dist x y| ≤ 1 / 10000)
    (hP : ∀ x ∈ closedBall p 2, dist (P x) (levelParameters (k := k) (Z := Z) (A x)) ≤ 1 / 1000)
    (hb : ∀ x, (P x).2 = dist x p ^ 2)
    (hB : ∀ a ∈ closedBall (center k) (1 / 4) ×ˢ (univ : Set Z), ψ a ∈ closedBall p 2)
    (hA : ∀ a ∈ closedBall (center k) (1 / 4) ×ˢ (univ : Set Z),
      dist (A (ψ a)) (annularCoordinates (k := k) (Z := Z) a) ≤ 1 / 10000)
    (hψ : ContinuousOn ψ (closedBall (center k) (1 / 4) ×ˢ (univ : Set Z)))
    (ho : IsOpen (ψ '' (ball (center k) (1 / 8) ×ˢ (univ : Set Z))))
    (hconn : ∀ x : X, IsPreconnected (ball x (1 / 1000))) :
    P ⁻¹' ball (center k) (1 / 16) ⊆ ψ '' (closedBall (center k) (1 / 8) ×ˢ (univ : Set Z)) := by
  intro x hx
  have hxP := mem_ball.mp hx
  have hx₂ : dist x p ^ 2 - 1 ≤ dist (P x) (center k) := by
    have h : dist (P x).2 1 ≤ dist (P x) (center k) := le_max_right _ _
    rw [hb, Real.dist_eq] at h
    exact (le_abs_self _).trans h
  have hxp : dist x p < 6 / 5 := by nlinarith [(dist_nonneg (x := x) (y := p))]
  have hxB : x ∈ closedBall p 2 := mem_closedBall.mpr (by linarith)
  have hPx := hP x hxB
  let V₀ := ball (center k) (1 / 8 : ℝ)
  have hi : V₀ ⊆ closedBall (center k) (1 / 4) := ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by norm_num))
  have hxv : levelParameters (k := k) (Z := Z) (A x) ∈ V₀ := mem_ball.mpr (by
    rw [dist_comm] at hPx
    linarith [dist_triangle (levelParameters (k := k) (Z := Z) (A x)) (P x) (center k)])
  obtain ⟨a, ha, he⟩ := (bijOn_annularCoordinates (Z := Z) V₀
    (fun t ht => parameter_norm_sq_lt_height (hi ht))).surjOn hxv
  have ha' : a ∈ closedBall (center k) (1 / 4) ×ˢ (univ : Set Z) := ⟨hi ha.1, ha.2⟩
  have haB := hB a ha'
  have hnear := hA a ha'
  rw [he] at hnear
  have hg := (abs_le.mp (hd (ψ a) haB x hxB)).1
  let T := ball x (1 / 1000 : ℝ)
  have hs : (T ∩ ψ '' (V₀ ×ˢ (univ : Set Z))).Nonempty :=
    ⟨ψ a, mem_ball.mpr (by linarith), a, ha, rfl⟩
  have hsmall : closedBall (center k) (1 / 8 : ℝ) ×ˢ (univ : Set Z) ⊆
      closedBall (center k) (1 / 4) ×ˢ univ :=
    prod_mono_left (closedBall_subset_closedBall (by norm_num))
  have H := subset_open_cylinder_of_connected_window (hψ.mono hsmall) ho
    (fun a ha => dist_coarse_parameters_on_cylinder h₀ hd hP hB hA a (hsmall ha)) (hconn x) hs (by
      intro y hy
      have hyx := mem_ball.mp hy
      have hyB : y ∈ closedBall p 2 := mem_closedBall.mpr (by linarith [dist_triangle y x p])
      have hxA := comparison_dist_vertex (A := A) (p := p) h₀ hd hxB
      have hyA := comparison_dist_vertex (A := A) (p := p) h₀ hd hyB
      have hh := dist_levelParameters_le_of_bounded (A y) (A x) (by linarith) (by linarith)
      have hd' := (abs_le.mp (hd y hyB x hxB)).2
      linarith [hP y hyB, dist_triangle (P y) (levelParameters (k := k) (Z := Z) (A y)) (center k),
        dist_triangle (levelParameters (A y)) (levelParameters (A x)) (center k),
        dist_triangle (levelParameters (A x)) (P x) (center k),
        dist_comm (P x) (levelParameters (A x))])
  exact image_mono (prod_mono_left ball_subset_closedBall) (H (mem_ball_self (by norm_num)))

end Metric.SplitCone
