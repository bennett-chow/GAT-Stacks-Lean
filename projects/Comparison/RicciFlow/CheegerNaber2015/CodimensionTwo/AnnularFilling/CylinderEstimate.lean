import RicciFlow.CheegerNaber2015.CodimensionTwo.AnnularFilling.Parameters
import RicciFlow.CheegerNaber2015.CodimensionTwo.AnnularFilling.Window

/-! Coverage of the original low joint levels by the finite smooth annular embedding. -/
noncomputable section
open Set Metric
namespace Metric.SplitCone
variable {k : ℕ} {Z X : Type*} [MetricSpace Z] [MetricSpace X]
local notation:max "Param" k:arg => (EuclideanSpace ℝ (Fin k) × ℝ)
local notation:max "center" k:arg => ((0, 1) : Param k)
variable {p : X} {A : X → SplitCone k Z} {P : X → (Param k)} {ψ : (Param k) × Z → X}

theorem comparison_dist_vertex (h₀ : A p = vertex)
    (hd : ∀ x ∈ closedBall p 2, ∀ y ∈ closedBall p 2, |dist (A x) (A y) - dist x y| ≤ 1 / 10000)
    {x : X} (hx : x ∈ closedBall p 2) : dist (A x) vertex ≤ 2 + 1 / 10000 := by
  have h := (abs_le.mp (hd x hx p (mem_closedBall_self (by norm_num)))).2
  rw [h₀] at h
  linarith [mem_closedBall.mp hx]

theorem dist_coarse_parameters_on_cylinder (h₀ : A p = vertex)
    (hd : ∀ x ∈ closedBall p 2, ∀ y ∈ closedBall p 2, |dist (A x) (A y) - dist x y| ≤ 1 / 10000)
    (hP : ∀ x ∈ closedBall p 2, dist (P x) (levelParameters (k := k) (Z := Z) (A x)) ≤ 1 / 1000)
    (hB : ∀ a ∈ closedBall (center k) (1 / 4) ×ˢ (univ : Set Z), ψ a ∈ closedBall p 2)
    (hA : ∀ a ∈ closedBall (center k) (1 / 4) ×ˢ (univ : Set Z),
      dist (A (ψ a)) (annularCoordinates (k := k) (Z := Z) a) ≤ 1 / 10000)
    (a : (Param k) × Z) (ha : a ∈ closedBall (center k) (1 / 4) ×ˢ (univ : Set Z)) :
    dist (P (ψ a)) a.1 ≤ 1 / 500 := by
  let y : SplitCone k Z := A (ψ a)
  let z : SplitCone k Z := annularCoordinates a
  have hy : dist y vertex ≤ 2 + 1 / 10000 := comparison_dist_vertex h₀ hd (hB a ha)
  have hyz : dist y z ≤ 1 / 10000 := hA a ha
  have hz : dist z vertex ≤ 3 := by
    have htri := dist_triangle z y vertex
    rw [dist_comm z y] at htri
    linarith only [htri, hyz, hy]
  have h : dist (levelParameters y) (levelParameters z) ≤ 6 * dist y z :=
    dist_levelParameters_le_of_bounded y z (by linarith only [hy]) hz
  have heq : levelParameters z = a.1 :=
    levelParameters_annularCoordinates a.1 a.2 (parameter_norm_sq_lt_height ha.1).le
  rw [heq] at h
  have hh : dist (P (ψ a)) (levelParameters y) ≤ 1 / 1000 := hP _ (hB a ha)
  linarith only [hh, h, hyz, dist_triangle (P (ψ a)) (levelParameters y) a.1]

end Metric.SplitCone
