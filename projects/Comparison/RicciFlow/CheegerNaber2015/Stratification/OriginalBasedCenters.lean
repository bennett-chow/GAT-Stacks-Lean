/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.BasedConeBalls
import RicciFlow.CheegerNaber2015.Stratification.ScaleBallMaps

/-! Higher-rank cone charts with both original centers and the output center retained. -/

noncomputable section

open Set Filter
open scoped Topology NNReal

universe u

namespace Metric

theorem IsBasedBallApproximation.mono {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {x : X} {y : Y} {R ε η : ℝ} {hR : 0 ≤ R} {f : closedBall x R → closedBall y R}
    (h : IsBasedBallApproximation hR f ε) (he : ε ≤ η) : IsBasedBallApproximation hR f η where
  center := h.center.trans he
  distortion a b := (h.distortion a b).trans he
  dense y := (h.dense y).imp fun _ hxy => hxy.trans he

/-- Change the source model by an exact marked isometry, preserving the full error. -/
theorem IsBasedBallApproximation.changeSource {A B X : Type*} [MetricSpace A] [MetricSpace B]
    [MetricSpace X] {a : A} {b : B} {x : X} {R δ : ℝ} {hR : 0 ≤ R}
    {f : closedBall a R → closedBall x R} (h : IsBasedBallApproximation hR f δ) (e : A ≃ᵢ B)
    (he : e a = b) : ∃ g : closedBall b R → closedBall x R, IsBasedBallApproximation hR g δ := by
  subst b
  let j (z : closedBall (e a) R) : closedBall a R :=
    ⟨e.symm z, by rw [mem_closedBall, ← e.dist_eq, e.apply_symm_apply]; exact z.property⟩
  refine ⟨f ∘ j, ?_, ?_, ?_⟩
  · have hj : j ⟨e a, mem_closedBall_self hR⟩ = ⟨a, mem_closedBall_self hR⟩ :=
      Subtype.ext (e.symm_apply_apply _)
    simpa only [Function.comp_apply, hj] using h.center
  · intro z w
    have H := h.distortion (j z) (j w)
    have heq : dist (j z) (j w) = dist z w := e.symm.dist_eq _ _
    rwa [heq] at H
  · intro y
    obtain ⟨z, hz⟩ := h.dense y
    let w : closedBall (e a) R := ⟨e z, (e.dist_eq _ _).trans_le z.property⟩
    have hj : j w = z := Subtype.ext (e.symm_apply_apply _)
    exact ⟨w, by simpa only [Function.comp_apply, hj] using hz⟩

/-- A compact-link cone chart of the declared rank on the actual closed ball.
Center displacement, distance distortion and density have an absolute error at most εR. -/
def HasBasedConeChart {M : Type u} [MetricSpace M] (k : ℕ) (ε : ℝ) (R : ℝ≥0) (p : M) : Prop :=
  ∃ (W : Type u) (_ : MetricSpace W) (_ : CompactSpace W)
    (f : closedBall (SplitCone.vertex : SplitCone k W) R → closedBall p R),
      IsBasedBallApproximation R.property f (ε * R)

/-- Small-universe links extracted by GH compactness provide charts in the manifold universe. -/
theorem hasBasedConeChart_of_small_link {M : Type u} [MetricSpace M] {k : ℕ} {ε : ℝ}
    {R : ℝ≥0} {p : M} {W : Type} [MetricSpace W] [CompactSpace W]
    {f : closedBall (SplitCone.vertex : SplitCone k W) R → closedBall p R}
    (h : IsBasedBallApproximation R.property f (ε * R)) : HasBasedConeChart k ε R p := by
  obtain ⟨g, hg⟩ := h.changeSource (SplitCone.liftLinkIsometry.{u} k W)
    (rfl : SplitCone.liftLinkIsometry.{u} k W SplitCone.vertex = SplitCone.vertex)
  exact ⟨ULift.{u} W, inferInstance, inferInstance, g, hg⟩

/-- As the input errors vanish, a single higher-rank model supplies arbitrarily precise
based maps on the original unit balls along one subsequence. -/
theorem SplitCone.exists_based_higher_model_on_original_unit_balls {k : ℕ} {A B M : ℕ → Type*}
    [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, MetricSpace (B i)] [∀ i, CompactSpace (B i)]
    [∀ i, MetricSpace (M i)] {p q : ∀ i, M i} {L τ : ℝ}
    (hL : 2 < L) (hτ : 0 < τ) (hpq : ∀ i, dist (q i) (p i) ≤ 1) (hm : UniformBallNets p 3)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (F : ∀ i, BallCorrespondence (vertex : SplitCone k (A i)) (p i) L (δ i))
    (G : ∀ i, BallCorrespondence (q i) (vertex : SplitCone 0 (B i)) L (δ i))
    (hoff : ∀ i a y, (F i).rel (axis a) y → τ ≤ dist y (q i)) :
    ∃ (φ : ℕ → ℕ) (W : Type) (_ : MetricSpace W) (_ : CompactSpace W), StrictMono φ ∧
      ∀ ψ > 0, ∀ᶠ i in atTop, ∃ f : closedBall (vertex : SplitCone (k + 1) W) 1 →
        closedBall (p (φ i)) 1, IsBasedBallApproximation zero_le_one f ψ := by
  obtain ⟨φ, W, mW, cW, hφ, hp, _⟩ := exists_pointed_higher_model_from_two_centers hL hτ hpq hm
    hδ F G hoff
  refine ⟨φ, W, mW, cW, hφ, ?_⟩
  intro ψ hψ
  let η := min (ψ / 12) (1 / 8)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hηψ : η ≤ ψ / 12 := min_le_left _ _
  have hη₈ : η ≤ 1 / 8 := min_le_right _ _
  filter_upwards [hp.eventually_ballCorrespondence (by norm_num : (0 : ℝ) ≤ 2) hη,
    (hδ.comp hφ.tendsto_atTop).eventually_lt_const hη] with i hi hδi
  change δ (φ i) < η at hδi
  let C := hi.some.symm.compOn (F (φ i)) (by norm_num : (3 / 2 : ℝ) ≤ 2)
    (by linarith) (by linarith) (by linarith)
  obtain ⟨f, hf⟩ := C.exists_based_ballMap zero_le_one (by norm_num) (by linarith) (by linarith)
    (fun x => ⟨coneDilations.radialPath x, coneDilations.dist_radialPath x⟩)
  exact ⟨f, hf.mono (by linarith)⟩

end Metric
