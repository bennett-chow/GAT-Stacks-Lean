import RicciFlow.CheegerNaber2015.RegularConvergence.ScalarConvergence
import RicciFlow.CheegerNaber2015.HarmonicRadius.Compactness.Coefficients

/-! Compactness of actual first jets on a common closed coordinate window. -/
noncomputable section
open Set Metric Filter Manifold Function
open scoped ContDiff Manifold Topology NNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.HarmonicRadius DifferentialGeometry.Analysis

/-- Uniform first and second derivative bounds give a convergent subsequence of actual first
jets in the compact-open topology on a closed interior window. -/
theorem exists_uniform_firstJet_subseq {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {r s : ℝ} (hsr : s < r) (f : ℕ → E → V)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (ball 0 r)) {B D H : ℝ}
    (h₀ : ∀ i x, x ∈ closedBall (0 : E) s → ‖f i x‖ ≤ B)
    (h₁ : ∀ i x, x ∈ ball (0 : E) r → ‖fderiv ℝ (f i) x‖ ≤ D)
    (h₂ : ∀ i x, x ∈ ball (0 : E) r → ‖fderiv ℝ (fderiv ℝ (f i)) x‖ ≤ H) :
    ∃ (σ : ℕ → ℕ) (G : closedBall (0 : E) s → V × (E →L[ℝ] V)), StrictMono σ ∧
      Continuous G ∧ TendstoUniformly
        (fun i (z : closedBall (0 : E) s) => (f (σ i) z,fderiv ℝ (f (σ i)) z.val)) G atTop := by
  let K := closedBall (0 : E) s
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hK : K ⊆ ball 0 r := closedBall_subset_ball hsr
  let C := max D.toNNReal H.toNNReal
  let J (i : ℕ) (z : K) := (f i z,fderiv ℝ (f i) z.val)
  have hLip (i : ℕ) : LipschitzWith C (J i) := by
    have hf' (z : E) (hz : z ∈ K) := (hf i).contDiffAt (isOpen_ball.mem_nhds (hK hz))
    have h₁' : LipschitzOnWith D.toNNReal (f i) K :=
      (convex_closedBall _ _).lipschitzOnWith_of_nnnorm_fderiv_le
        (fun z hz => (hf' z hz).differentiableAt (by simp))
        (fun z hz => by exact_mod_cast (h₁ i z (hK hz)).trans (Real.le_coe_toNNReal D))
    have h₂' : LipschitzOnWith H.toNNReal (fderiv ℝ (f i)) K :=
      (convex_closedBall _ _).lipschitzOnWith_of_nnnorm_fderiv_le
        (fun z hz => ((hf' z hz).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero)
        (fun z hz => by exact_mod_cast (h₂ i z (hK hz)).trans (Real.le_coe_toNNReal H))
    apply LipschitzWith.of_dist_le_mul
    intro z w
    change max (dist (f i z) (f i w)) (dist (fderiv ℝ (f i) z.val) (fderiv ℝ (f i) w.val)) ≤ _
    exact max_le ((h₁'.weaken (le_max_left ..)).dist_le_mul _ z.property _ w.property)
      ((h₂'.weaken (le_max_right ..)).dist_le_mul _ z.property _ w.property)
  let F (i : ℕ) : C(K,V × (E →L[ℝ] V)) := ⟨J i,(hLip i).continuous⟩
  have hEq : Equicontinuous (fun i => (F i : K → V × (E →L[ℝ] V))) := by
    intro z
    apply Metric.equicontinuousAt_iff.mpr
    intro ε hε
    refine ⟨ε/((C : ℝ)+1),div_pos hε (by positivity),?_⟩
    intro w hw i
    have hh := (hLip i).dist_le_mul z w
    have hd := (lt_div_iff₀ (by positivity : 0 < (C : ℝ)+1)).mp hw
    change dist (J i z) (J i w) < ε
    rw [dist_comm w z] at hd
    nlinarith [dist_nonneg (x := w) (y := z)]
  obtain ⟨σ,G,hσ,hconv⟩ := arzela_ascoli_subseq_tendsto_of_pointwise_compact F hEq
    (fun z => ⟨closedBall 0 (max B D),isCompact_closedBall _ _,Eventually.of_forall fun i => by
      rw [mem_closedBall_zero_iff]
      exact max_le (le_trans (h₀ i z z.property) (le_max_left ..))
        (le_trans (h₁ i z (hK z.property)) (le_max_right ..))⟩)
  refine ⟨σ,G,hσ,G.continuous,?_⟩
  exact tendstoUniformlyOn_univ.mp
    ((ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hconv) univ isCompact_univ)

end DifferentialGeometry.FourManifold
