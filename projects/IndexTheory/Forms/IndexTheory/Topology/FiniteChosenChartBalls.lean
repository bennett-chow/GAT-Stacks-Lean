import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! # Small disjoint balls in prescribed charts around finitely many points -/
noncomputable section
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]

/-- The chosen charts are retained while their buffered balls are shrunk into
prescribed neighborhoods, below prescribed radius bounds, and made disjoint. -/
theorem exists_pairwise_disjoint_chosen_chart_closedBalls
    {A : Set M} (hA : A.Finite)
    (c : A → PartialDiffeomorph 𝓘(ℝ,E) I E M ∞)
    (hsource : ∀ p, (0 : E) ∈ (c p).source) (hcenter : ∀ p, c p 0 = p.val)
    (R : A → ℝ) (hR : ∀ p, 0 < R p)
    (W : A → Set M) (hW : ∀ p, W p ∈ 𝓝 p.val) :
    ∃ r : A → ℝ, (∀ p, 0 < r p ∧ r p < R p) ∧
      (∀ p, closedBall (0 : E) (2 * r p) ⊆ (c p).source) ∧
      (∀ p, (c p) '' closedBall (0 : E) (2 * r p) ⊆ W p) ∧
      Pairwise (fun p q : A => Disjoint
        ((c p) '' closedBall (0 : E) (2 * r p))
        ((c q) '' closedBall (0 : E) (2 * r q))) := by
  obtain ⟨U,hU,hdis⟩ := hA.t2_separation
  have hlocal (p : A) : ∃ ε : ℝ, 0 < ε ∧
      closedBall (0 : E) ε ⊆ (c p).source ∩ (c p) ⁻¹' (W p ∩ U p.val) := by
    have hc := (c p).contMDiffOn_toFun.continuousOn.continuousAt
      ((c p).open_source.mem_nhds (hsource p))
    have hw : W p ∩ U p.val ∈ 𝓝 (c p 0) := by
      rw [hcenter p]
      exact inter_mem (hW p) ((hU p.val).2.mem_nhds (hU p.val).1)
    exact nhds_basis_closedBall.mem_iff.mp
      (inter_mem ((c p).open_source.mem_nhds (hsource p)) (hc.preimage_mem_nhds hw))
  choose ε hε hεsub using hlocal
  let r : A → ℝ := fun p => min (ε p / 4) (R p / 2)
  have hr (p : A) : 0 < r p ∧ r p < R p := by
    refine ⟨lt_min (div_pos (hε p) (by norm_num)) (half_pos (hR p)),?_⟩
    exact (min_le_right _ _).trans_lt (half_lt_self (hR p))
  have hsmall (p : A) : 2 * r p ≤ ε p := by
    have h := min_le_left (ε p / 4) (R p / 2)
    dsimp only [r]
    linarith [hε p]
  have hsub (p : A) : closedBall (0 : E) (2 * r p) ⊆
      (c p).source ∩ (c p) ⁻¹' (W p ∩ U p.val) :=
    (closedBall_subset_closedBall (hsmall p)).trans (hεsub p)
  refine ⟨r,hr,fun p y hy => (hsub p hy).1,?_,?_⟩
  · rintro p y ⟨x,hx,rfl⟩
    exact (hsub p hx).2.1
  · intro p q hpq
    apply (hdis p.property q.property (fun h => hpq (Subtype.ext h))).mono
    · rintro y ⟨x,hx,rfl⟩
      exact (hsub p hx).2.2
    · rintro y ⟨x,hx,rfl⟩
      exact (hsub q hx).2.2

end DifferentialGeometry.Topology
