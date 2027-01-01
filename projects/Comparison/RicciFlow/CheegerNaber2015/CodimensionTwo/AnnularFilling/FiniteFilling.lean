import RicciFlow.CheegerNaber2015.CodimensionTwo.AnnularFilling.Cover
import RicciFlow.CheegerNaber2015.CodimensionTwo.AnnularFilling.Collar

/-! The projective link cannot occur with an accurate smooth compact annular embedding. -/
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
variable {k : ℕ} {E H M Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [MetricSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M] [ProperSpace M]
  [MetricSpace Z] [CompactSpace Z]
local notation:max "Axes" k:arg => EuclideanSpace ℝ (Fin k)
local notation:max "Param" k:arg => (Axes k × ℝ)
local notation:max "center" k:arg => ((0, 1) : Param k)

/-- The coarse comparison on the original two-ball and a single smooth annular coordinate
embedding imply projective-plane exclusion. The joint sublevel, its regular value, and
coverage of the full original level are obtained in the proof. -/
theorem not_projectivePlane_of_splitCone_annular_embedding
    (hn : Module.finrank ℝ E = k + 3) {p : M} (A : M → SplitCone k Z) (h₀ : A p = SplitCone.vertex)
    (hd : ∀ x ∈ closedBall p 2, ∀ y ∈ closedBall p 2, |dist (A x) (A y) - dist x y| ≤ 1 / 10000)
    (ψ : Param k × Z → M) (Q : M → Param k)
    (hB : ∀ a ∈ closedBall (center k) (1 / 4) ×ˢ (univ : Set Z), ψ a ∈ closedBall p 2)
    (hA : ∀ a ∈ closedBall (center k) (1 / 4) ×ˢ (univ : Set Z),
      dist (A (ψ a)) (SplitCone.annularCoordinates a) ≤ 1 / 10000)
    (hψ : ContinuousOn ψ (closedBall (center k) (1 / 4) ×ˢ (univ : Set Z)))
    (hi : InjOn ψ (closedBall (center k) (1 / 4) ×ˢ (univ : Set Z)))
    (ho : ∀ r ∈ Ioc (0 : ℝ) (1 / 4), IsOpen (ψ '' (ball (center k) r ×ˢ (univ : Set Z))))
    (hQ : ContMDiffOn I 𝓘(ℝ, Param k) ∞ Q (ψ '' (ball (center k) (1 / 4) ×ˢ (univ : Set Z))))
    (hproj : ∀ a ∈ closedBall (center k) (1 / 4) ×ˢ (univ : Set Z), Q (ψ a) = a.1)
    (hconn : ∀ x : M, IsPreconnected (ball x (1 / 1000))) :
    ¬ Nonempty (Z ≃ₜ Projectivization ℝ (EuclideanSpace ℝ (Fin 3))) := by
  obtain ⟨u, hu, hP⟩ := exists_smooth_axis_with_coarse_squaredDistance (I := I) A h₀ hd
  let P (x : M) := (u x, dist x p ^ 2)
  have hPc : Continuous P := hu.continuous.prodMk ((continuous_id.dist continuous_const).pow 2)
  have hb : ∀ x, (P x).2 = dist x p ^ 2 := fun _ => rfl
  have hw := SplitCone.coarse_window_subset_cylinder (P := P) h₀ hd hP hb hB hA hψ
    (ho (1 / 8) (by constructor <;> norm_num)) hconn
  have hsmall : closedBall (center k) (1 / 8 : ℝ) ×ˢ (univ : Set Z) ⊆
      closedBall (center k) (1 / 4) ×ˢ univ :=
    prod_mono_left (closedBall_subset_closedBall (by norm_num))
  apply not_projectivePlane_of_coarse_collared_filling
    (P := P) (Q := Q) (ψ := ψ) (c := center k) (r := 1 / 8) (s := 1 / 16) (ε := 1 / 100)
    (by simpa using hn) (volume : Measure (Axes k)) (by norm_num) (by norm_num) (by norm_num)
    (hψ.mono hsmall) (hi.mono hsmall) (fun a ha => hproj a (hsmall ha)) (ho _ (by norm_num))
    (image_mono (prod_mono_left (closedBall_subset_ball (by norm_num)))) hQ ?_ ?_ hw
    (isCompact_closedBall p 2) ?_
  · rintro _ ⟨a, ha, rfl⟩
    have ha' := (prod_mono_left ball_subset_closedBall) ha
    rw [hproj a ha', dist_comm]
    linarith [SplitCone.dist_coarse_parameters_on_cylinder (P := P) h₀ hd hP hB hA a ha']
  · intro x
    exact ((continuous_const.dist hPc).continuousAt.eventually_lt continuousAt_const
      (by norm_num))
  · intro x _ hb'
    change dist x p ^ 2 ≤ 1 + 1 / 16 at hb'
    exact mem_closedBall.mpr (by nlinarith)

end DifferentialGeometry
