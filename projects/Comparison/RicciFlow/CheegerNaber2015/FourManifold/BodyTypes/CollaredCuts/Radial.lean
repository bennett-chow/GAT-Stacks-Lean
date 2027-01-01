import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.MarkedCollars.Catalogue

/-! Native collar coordinates for the compact cut at the common middle level of every marked end. -/
noncomputable section
open Set Filter Metric Manifold Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
variable {M : Type} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] {g : SmoothRiemannianMetric (𝓡 4) M}
  {J : Type} [Fintype J]

theorem abs_central_face (s : BodyCutSide) (u : ℝ) :
    |bodyFaceCut s (3 / 2) u| = 4 * |u - 3 / 2| := by
  cases s <;> rw [bodyFaceCut,abs_mul] <;> norm_num [BodyCutSide.plateau]

/-- The actual joint defining function has its signed, uncut radial formula throughout
the full buffered interval around the chosen central level. -/
theorem central_joint_radial_value (h : J → MarkedBodyEnd g)
    (hlevel : ∀ j, (h j).level = 3 / 2)
    (hsep : Pairwise fun i j => Disjoint (h i).endRegion (h j).endRegion)
    (j : J) (q : positiveRadius × (h j).Q.Q) (hq : q ∈ roundShell (h j).Q (95 / 64) (97 / 64)) :
    jointBodyCut (fun k => (h k).face) ((h j).embedding q) =
      bodyFaceCut (h j).side (3 / 2) q.1.val := by
  have hf : (h j).face ((h j).embedding q) = bodyFaceCut (h j).side (3/2) q.1.val := by
    change bodyFaceCut _ _ ((h j).radius ((h j).embedding q)) = _
    rw [hlevel,(h j).clipped.model q ⟨by linarith [hq.1],by linarith [hq.2]⟩,
      collarRadiusProfile_middle ⟨by linarith [hq.1],by linarith [hq.2]⟩]
  have hs : (h j).embedding q ∈ tsupport (fun z => (h j).face z+1) := by
    apply subset_tsupport
    change (h j).face ((h j).embedding q)+1 ≠ 0
    intro he
    rw [hf] at he
    have hh := abs_central_face (h j).side q.1.val
    rw [show bodyFaceCut (h j).side (3/2) q.1.val = -1 by linarith] at hh
    have hd : |q.1.val-3/2| ≤ 1/64 := abs_le.mpr ⟨by linarith [hq.1],by linarith [hq.2]⟩
    norm_num at hh
    linarith
  exact ((separated_body_ends_of_regions h hsep).germ_at_end hs).self_of_nhds.trans hf

/-- Every point of the near-zero strip has a true quotient radius and angle, in an original collar
with the same label as its face contribution. -/
theorem exists_original_collar_of_small_joint_cut (h : J → MarkedBodyEnd g)
    (hlevel : ∀ j, (h j).level = 3 / 2)
    (hsep : Pairwise fun i j => Disjoint (h i).endRegion (h j).endRegion)
    (x : M) (hx : |jointBodyCut (fun k => (h k).face) x| ≤ 1 / 16) :
    ∃ (j : J) (q : positiveRadius × (h j).Q.Q), q ∈ roundShell (h j).Q (95 / 64) (97 / 64) ∧
      (h j).embedding q = x := by
  rcases (separated_body_ends_of_regions h hsep).germ x with he|⟨j,hj,_⟩
  · rw [he.self_of_nhds] at hx
    norm_num at hx
  let t := (h j).radius x
  rw [hj.self_of_nhds] at hx
  change |bodyFaceCut (h j).side (h j).level t| ≤ 1/16 at hx
  rw [hlevel,abs_central_face] at hx
  have hb : t ∈ Icc (95/64:ℝ) (97/64) :=
    ⟨by linarith [(le_abs_self (t-3/2)),neg_le_abs (t-3/2)],
      by linarith [(le_abs_self (t-3/2))]⟩
  let r : positiveRadius := ⟨t,by change 0 < t; linarith [hb.1]⟩
  have hmid : r.val ∈ Ioo (11/8:ℝ) (13/8) := ⟨by change _ < t; linarith [hb.1],
    by change t < _; linarith [hb.2]⟩
  have hmem : x ∈ {y | (h j).radius y = r.val} := rfl
  rw [(h j).clipped.level_eq hmid] at hmem
  obtain ⟨z,hz⟩ := hmem
  exact ⟨j,(r,z),hb,hz⟩

theorem central_shell_inside_buffer (h : J → MarkedBodyEnd g)
    (hlevel : ∀ j, (h j).level = 3 / 2)
    (hsep : Pairwise fun i j => Disjoint (h i).endRegion (h j).endRegion) (j : J) :
    (h j).embedding '' roundShell (h j).Q (95 / 64) (97 / 64) ⊆
      {x | jointBodyCut (fun k => (h k).face) x ≤ 1 / 16} := by
  rintro _ ⟨q,hq,rfl⟩
  change jointBodyCut _ _ ≤ 1/16
  rw [central_joint_radial_value h hlevel hsep j q hq]
  refine (le_abs_self _).trans ?_
  rw [abs_central_face]
  have hd : |q.1.val-3/2| ≤ 1/64 := abs_le.mpr ⟨by linarith [hq.1],by linarith [hq.2]⟩
  linarith

end DifferentialGeometry.FourManifold
