import RicciFlow.CheegerNaber2015.CodimensionTwo.EmbeddedSequence.Uniform
import RicciFlow.CheegerNaber2015.Slicing.ImageVolume

/-! Separation of the entire boundary for the centered replacement coordinates. -/
noncomputable section
open Set Metric Filter Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} [NeZero (Module.finrank ℝ (Euc n))] {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
  [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
  {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)}
  {Φ : ∀ i, PartialDiffeomorph (𝓡 n) (𝓡 n) (Euc n) (M i) ∞}
  {w : ∀ i, Fin n → M i → ℝ} {v : ℕ → Fin n → Euc n → ℝ}

theorem uniform_tuple_in_embedded_disk (H : IsDiskReplacementSequence g Φ id w v)
    (hc : ∀ i, RiemannianMetricComplete (g i))
    (hl : ∀ i, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ z ∈ closedBall 0 (6 / 5 : ℝ), ‖euclideanTuple (w i) (Φ i z) - z‖ < ε := by
  let b := ε / ((n:ℝ)+1)
  have hb : 0 < b := div_pos hε (by positivity)
  have hcoord : ∀ᶠ i in atTop, ∀ j, ∀ z ∈ closedBall 0 (6 / 5 : ℝ),
      dist (z j) (w i j (Φ i z)) < b := eventually_all.mpr fun j =>
    Metric.tendstoUniformlyOn_iff.mp (H.uniform hc hl j) b hb
  filter_upwards [hcoord] with i hi
  intro z hz
  let y := euclideanTuple (w i) (Φ i z) - z
  let B := EuclideanSpace.basisFun (Fin n) ℝ
  calc
    ‖y‖ = ‖∑ j, y j • B j‖ := (congrArg norm (B.toBasis.sum_repr y)).symm
    _ ≤ ∑ j, ‖y j • B j‖ := norm_sum_le ..
    _ ≤ ∑ _ : Fin n, b := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul, B.orthonormal.norm_eq_one, mul_one]
      change |w i j (Φ i z) - z j| ≤ b
      simpa only [Real.dist_eq, abs_sub_comm] using (hi j z hz).le
    _ = n*b := by simp
    _ < ε := by dsimp [b]; rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith

omit [NeZero (Module.finrank ℝ (Euc n))] [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
  [∀ i, T2Space (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)] in
theorem interior_of_centered_tuple_in_unit_ball
    (p : ∀ i, M i) (ht : ∀ i, p i ∈ (Φ i).target)
    (hnear : ∀ i, ‖(Φ i).symm (p i)‖ < 1 / 100) (hs : ∀ i, ball 0 (4 / 3 : ℝ) ⊆ (Φ i).source)
    (i : ℕ) (happrox : ∀ z ∈ closedBall 0 (6 / 5 : ℝ),
      ‖euclideanTuple (w i) (Φ i z) - z‖ < 1 / 100) :
    let K := Φ i '' closedBall 0 (11 / 10 : ℝ)
    p i ∈ K ∧ ∀ x ∈ K, euclideanTuple (fun j y => w i j y - w i j (p i)) x ∈ ball 0 1 →
      x ∈ interior K := by
  let q := (Φ i).symm (p i)
  have hq : ‖q‖ < 1 / 100 := hnear i
  have hqp : Φ i q = p i := (Φ i).right_inv' (ht i)
  have hq' : q ∈ closedBall (0 : Euc n) (11 / 10) :=
    mem_closedBall_zero_iff.mpr (by linarith)
  refine ⟨⟨q,hq',hqp⟩, ?_⟩
  rintro _ ⟨z,hz,rfl⟩ hunit
  have hopen : IsOpen (Φ i '' ball 0 (11 / 10 : ℝ)) :=
    (Φ i).toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball
      ((ball_subset_ball (by norm_num)).trans (hs i))
  apply interior_maximal (image_mono ball_subset_closedBall) hopen
  refine ⟨z,mem_ball_zero_iff.mpr ?_,rfl⟩
  let u := euclideanTuple (w i)
  have hp := happrox q (closedBall_subset_closedBall (by norm_num) hq')
  have hval := happrox z (closedBall_subset_closedBall (by norm_num) hz)
  have hval₀ : ‖u (p i) - q‖ < 1 / 100 := hqp ▸ hp
  have hdiff : ‖u (Φ i z) - u (p i)‖ < 1 := mem_ball_zero_iff.mp hunit
  have hnorm : ‖u (p i)‖ ≤ ‖u (p i) - q‖ + ‖q‖ := by simpa using norm_add_le (u (p i)-q) q
  have hd : ‖u (Φ i z)‖ ≤ ‖u (Φ i z)-u (p i)‖ + ‖u (p i)‖ := by
    simpa using norm_add_le (u (Φ i z)-u (p i)) (u (p i))
  have hzin : ‖z‖ ≤ ‖u (Φ i z)-z‖ + ‖u (Φ i z)‖ := by
    simpa only [sub_add_cancel,norm_sub_rev] using norm_add_le (z-u (Φ i z)) (u (Φ i z))
  linarith

end DifferentialGeometry.HarmonicRadius
