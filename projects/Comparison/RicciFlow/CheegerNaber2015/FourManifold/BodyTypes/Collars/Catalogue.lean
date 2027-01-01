import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.Collars.MarkedDiffeomorph
import DifferentialGeometry.Analysis.Calculus.Compactness.PointwiseCompact

/-! Finite smooth diffeomorphism catalogues for regular marked cuts on a fixed compact body. -/
noncomputable section
open Set Manifold Metric
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Analysis DifferentialGeometry.Topology.Morse
variable {m : ℕ} {H M : Type} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ (MorseModel (m + 1)) H) [I.Boundaryless] [IsManifold I ∞ M]
variable {J A : Type*}

/-- Values and the true directional derivatives used to specify transverse boundary markings. -/
def sublevelDirectionalJet (W : J → (x : M) → TangentSpace I x) (f : M → ℝ)
    (x : M) : Option J → ℝ
  | none => f x
  | some j => mfderiv I 𝓘(ℝ, ℝ) f x (W j x)

/-- Uniform transversality and compactness of directional first jets give finitely many actual
marked smooth sublevel diffeomorphism types on a compact reference manifold. Each representative
is one of the given sublevels. -/
theorem exists_finite_relative_sublevel_catalogue [T2Space M] [CompactSpace M] [Fintype J]
    (W : J → (x : M) → TangentSpace I x) (f : A → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f i))
    (heq : Equicontinuous (fun i => sublevelDirectionalJet I W (f i)))
    (hB : ∀ x, ∃ B : ℝ, ∀ i, ‖sublevelDirectionalJet I W (f i) x‖ ≤ B)
    {a d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (htr : ∀ i x, |f i x| ≤ 3 * a → ∃ j, d ≤ sublevelDirectionalJet I W (f i) x (some j))
    {D : Set M} (hD : IsClosed D) (hsep : ∀ i x, x ∈ D → 3 * a < |f i x|) :
    ∃ T : Finset A, ∀ i, ∃ j ∈ T, HasRelativeSublevelDiffeomorph I D (f j) (f i) := by
  classical
  let F (i : A) : C(M, Option J → ℝ) := ⟨sublevelDirectionalJet I W (f i),
    continuous_iff_continuousAt.mpr fun x => (heq x).continuousAt i⟩
  have hK := arzela_ascoli_isCompact_closure_of_pointwise_compact F heq (fun x => by
    obtain ⟨B,hB⟩ := hB x
    exact ⟨closedBall 0 B,isCompact_closedBall _ _,fun i => mem_closedBall_zero_iff.mpr (hB i)⟩)
  obtain ⟨T,hT,hfin,hcov⟩ := exists_finite_cover_balls_of_isCompact_closure hK (lt_min ha hd)
  let := hfin.fintype
  choose k hk using fun t : T => hT t.property
  refine ⟨Finset.univ.image k,fun i => ?_⟩
  obtain ⟨t,hh⟩ := mem_iUnion.mp (hcov (mem_range_self i))
  obtain ⟨ht,hclose⟩ := mem_iUnion.mp hh
  let j := k ⟨t,ht⟩
  have hc : dist (F i) (F j) < min a d := by simpa only [j,hk] using mem_ball.mp hclose
  have hrow (x : M) (l : Option J) : |F i x l - F j x l| < min a d := by
    rw [← Real.dist_eq]
    exact ((dist_le_pi_dist (F i x) (F j x) l).trans
      (ContinuousMap.dist_apply_le_dist x)).trans_lt hc
  refine ⟨j,Finset.mem_image_of_mem _ (Finset.mem_univ _),
    relativeSublevelDiffeomorph_of_close I (hf j) (hf i) ha
      (fun x => (hrow x none).le.trans (min_le_left ..)) ?_ ?_ hD (hsep j)⟩
  · exact (isClosed_le (hf j).continuous.abs continuous_const).isCompact
  · intro x hx
    obtain ⟨l,hl⟩ := htr j x hx
    refine ⟨W l x,hd.trans_le hl,?_⟩
    have hb := (abs_lt.mp ((hrow x (some l)).trans_le (min_le_right ..))).1
    change -d < (sublevelDirectionalJet I W (f i) x (some l)) -
      sublevelDirectionalJet I W (f j) x (some l) at hb
    change 0 < sublevelDirectionalJet I W (f i) x (some l)
    linarith

end DifferentialGeometry.FourManifold
