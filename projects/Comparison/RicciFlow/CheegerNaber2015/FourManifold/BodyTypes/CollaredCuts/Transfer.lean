import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.CollaredCuts.Matched
import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.AngularTransport.Sequence

/-! A marked ambient transfer captures and identifies the whole compact geometric cut. -/
noncomputable section
open Set Filter Metric Manifold Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
variable {M N : Type} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
    [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [TopologicalSpace N] [ChartedSpace V N]
    [IsManifold (𝓡 4) ∞ N] [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N]
    {g : SmoothRiemannianMetric (𝓡 4) M} {g' : SmoothRiemannianMetric (𝓡 4) N}
    {J : Type} [Fintype J]

theorem marked_body_transfer_identifies_cut (h : J → MarkedBodyEnd g) (k : J → MarkedBodyEnd g')
    (hl : ∀ j, (h j).level = 3 / 2) (hl' : ∀ j, (k j).level = 3 / 2)
    (hs : Pairwise fun i j => Disjoint (h i).endRegion (h j).endRegion)
    (hs' : Pairwise fun i j => Disjoint (k i).endRegion (k j).endRegion)
    (hside : ∀ j, (h j).side = (k j).side) (D : (j : J) → (h j).Q.Q ≃ (k j).Q.Q)
    (T : M → N) (F : N ≃ₘ⟮𝓡 4, 𝓡 4⟯ N) (U : TopologicalSpace.Opens M)
    (hinj : InjOn T U) (hcont : ContinuousOn T U)
    (hD : ∀ y, (∀ j, y ∉ (k j).embedding '' roundShell (k j).Q (191 / 128) (193 / 128)) → F y = y)
    (hT : ∀ j q, q ∈ roundShell (h j).Q (383 / 256) (385 / 256) →
      F (T ((h j).embedding q)) = (k j).embedding (q.1, D j q.2)) :
    let f := jointBodyCut fun j => (h j).face
    let f' := jointBodyCut fun j => (k j).face
    (∀ x, f x ≤ 1 / 16 → x ∈ U) → (∀ y, f' y ≤ 1 / 16 → y ∈ T '' U) →
    (∀ x ∈ U, |f' (T x)-f x| < 1 / 128) →
    (∀ x ∈ U, f x ≤ 0 ↔ f' (F (T x)) ≤ 0) ∧
      (∀ x ∈ U, f x = 0 ↔ f' (F (T x)) = 0) ∧
      ∀ y, f' y ≤ 0 → y ∈ (F ∘ T) '' U := by
  intro f f' hsource htarget hclose
  let P := F ∘ T
  have hU (j : J) : (h j).embedding '' roundShell (h j).Q (95/64) (97/64) ⊆ U :=
    fun y hy => hsource y (central_shell_inside_buffer h hl hs j hy)
  have hP : InjOn P U := fun _ hx _ hy he => hinj hx hy (F.injective he)
  have hzero := joint_zero_iff_of_matched_collars h k hl hl' hs hs' D P hU hP hT
  have hsign : ∀ x : U, f x.val ≤ 0 ↔ f' (P x.val) ≤ 0 := by
    apply sublevel_iff_of_matched_zero_collars
    · exact (contMDiff_jointBodyCut (fun j => (h j).smooth_face)).continuous.comp
        continuous_subtype_val
    · exact (contMDiff_jointBodyCut (fun j => (k j).smooth_face)).continuous.comp
        (F.continuous.comp (continuousOn_iff_continuous_domRestrict.mp hcont))
    · exact fun x => hzero x.val x.property
    · intro x hx
      have he := central_joint_germ_of_matched_collars h k hl hl' hs hs' hside (fun j => D j) P
        hT x.val hx
      filter_upwards [he.comp_tendsto (continuous_subtype_val.continuousAt (x := x))] with y hy
      exact congrArg (fun t : ℝ => t ≤ 0) hy |>.to_iff
    · intro x
      by_cases hx : |f x.val| ≤ 1/16
      · exact Or.inr (central_joint_exists_preconnected_to_zero h hl hs U hU x hx)
      left
      have h₀ : ∀ j, T x.val ∉ (k j).embedding '' roundShell (k j).Q (191/128) (193/128) := by
        intro j hj
        apply hx
        have hb := abs_joint_cut_le_on_correction_support k hl' hs' j _ hj
        change |f' (T x.val)| ≤ 1/32 at hb
        have he := abs_sub_le (f x.val) (f' (T x.val)) 0
        rw [sub_zero,sub_zero,abs_sub_comm] at he
        linarith [hclose x.val x.property]
      change f x.val ≤ 0 ↔ f' (F (T x.val)) ≤ 0
      rw [hD _ h₀]
      rcases le_total (f x.val) 0 with hn|hp
      · rw [abs_of_nonpos hn] at hx
        exact iff_of_true hn (by linarith [(abs_lt.mp (hclose x.val x.property)).2])
      · rw [abs_of_nonneg hp] at hx
        exact iff_of_false (by linarith) (by linarith [(abs_lt.mp (hclose x.val x.property)).1])
  refine ⟨fun x hx => hsign ⟨x,hx⟩,hzero,fun y hy => ?_⟩
  have hc : f' (F.symm y) ≤ 1/16 := by
    by_cases he : ∃ j, F.symm y ∈ (k j).embedding '' roundShell (k j).Q (191/128) (193/128)
    · obtain ⟨j,hj⟩ := he
      have hb := abs_joint_cut_le_on_correction_support k hl' hs' j _ hj
      exact (le_abs_self _).trans (hb.trans (by norm_num))
    · have hfix := hD (F.symm y) (not_exists.mp he)
      rw [F.apply_symm_apply] at hfix
      rw [← hfix]; linarith
  obtain ⟨x,hx,he⟩ := htarget _ hc
  exact ⟨x,hx,(congrArg F he).trans (F.apply_symm_apply y)⟩

end DifferentialGeometry.FourManifold
