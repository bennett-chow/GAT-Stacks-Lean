import IndexTheory.Index.SpinorH3Dirac4

/-! Uniform L2 bounds for all ordered third output derivatives of a genuine
smooth compact-coefficient first-order operator, using actual input jets through
order four. The constant is chosen before the input function and its jet bound. -/
noncomputable section
set_option maxHeartbeats 2000000
namespace IndexTheory.Index.EuclideanH4Upper
open MeasureTheory FirstOrderGraphMollification FirstOrderSmoothCommutator
open scoped ContDiff ENNReal
variable {d : ℕ} {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "dirs" => (fun j : Fin d => EuclideanSpace.single j (1 : ℝ))

private theorem jet_smooth {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {u : E → Z} (hu : ContDiff ℝ ∞ u) (i : Fin d) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ u x (dirs i)) :=
  (hu.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)

omit [NormedSpace ℝ W] in
private theorem norm_add_toLp {p q r : E → W}
    (hp : MemLp p 2 volume) (hq : MemLp q 2 volume) (hr : MemLp r 2 volume)
    (he : p = q + r) : ‖hp.toLp p‖ ≤ ‖hq.toLp q‖ + ‖hr.toLp r‖ := by
  subst p
  rw [MemLp.toLp_add hq hr]
  exact norm_add_le _ _

/-- One constant controls every ordered third output derivative from uniformly
bounded actual value, first, second, third and fourth L2 input jets. No weak
jet, output estimate, compact support of the input, or target completeness is
assumed. Indices are ordered from the innermost derivative outwards. -/
theorem exists_firstOrder_third_output_bound
    (a : Fin d → E → V →L[ℝ] W) (b : E → V →L[ℝ] W)
    (ha : ∀ j, ContDiff ℝ ∞ (a j)) (hac : ∀ j, HasCompactSupport (a j))
    (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : E → V) (_hu : ContDiff ℝ ∞ u)
      (h0 : MemLp u 2 volume)
      (h1 : ∀ i, MemLp (fun x => fderiv ℝ u x (dirs i)) 2 volume)
      (h2 : ∀ i j, MemLp
        (fun x => fderiv ℝ (fun y => fderiv ℝ u y (dirs i)) x (dirs j)) 2 volume)
      (h3 : ∀ i j k, MemLp
        (fun x => fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ u z (dirs i)) y (dirs j)) x (dirs k)) 2 volume)
      (h4 : ∀ i j k l, MemLp
        (fun x => fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ
          (fun t => fderiv ℝ u t (dirs i)) z (dirs j)) y (dirs k)) x (dirs l)) 2 volume)
      (R : ℝ) (_hR : 0 ≤ R)
      (_h0R : ‖h0.toLp u‖ ≤ R)
      (_h1R : ∀ i, ‖(h1 i).toLp _‖ ≤ R)
      (_h2R : ∀ i j, ‖(h2 i j).toLp _‖ ≤ R)
      (_h3R : ∀ i j k, ‖(h3 i j k).toLp _‖ ≤ R)
      (_h4R : ∀ i j k l, ‖(h4 i j k l).toLp _‖ ≤ R),
      ∃ hp3 : ∀ i j k, MemLp
        (fun x => fderiv ℝ (fun y => fderiv ℝ
          (fun z => fderiv ℝ (firstOrder a b dirs u) z (dirs i)) y (dirs j)) x (dirs k)) 2 volume,
        ∀ i j k, ‖(hp3 i j k).toLp _‖ ≤ C * R := by
  classical
  have hbase := EuclideanH3Upper.exists_firstOrder_second_output_bound a b ha hac hb hbc
  obtain ⟨B,hB,hbound⟩ := hbase
  let ai := fun i j x => fderiv ℝ (a j) x (dirs i)
  let bi := fun i x => fderiv ℝ b x (dirs i)
  have hai i j : ContDiff ℝ ∞ (ai i j) := jet_smooth (ha j) i
  have hbi i : ContDiff ℝ ∞ (bi i) := jet_smooth hb i
  have haci i j : HasCompactSupport (ai i j) := (hac j).fderiv_apply ℝ (dirs i)
  have hbci i : HasCompactSupport (bi i) := hbc.fderiv_apply ℝ (dirs i)
  choose D hD hDb using fun i => EuclideanH3Upper.exists_firstOrder_second_output_bound
    (ai i) (bi i) (hai i) (haci i) (hbi i) (hbci i)
  let T : ℝ := ∑ i, D i
  have hT : 0 ≤ T := Finset.sum_nonneg fun i _ => hD i
  have hDT i : D i ≤ T := Finset.single_le_sum (fun j _ => hD j) (Finset.mem_univ i)
  refine ⟨B + T, add_nonneg hB hT, ?_⟩
  intro u hu h0 h1 h2 h3 h4 R hR h0R h1R h2R h3R h4R
  let u1 := fun i x => fderiv ℝ u x (dirs i)
  have hu1 i : ContDiff ℝ ∞ (u1 i) := jet_smooth hu i
  have hmain i := hbound (u1 i) (hu1 i) (h1 i) (h2 i) (h3 i) (h4 i)
    R hR (h1R i) (h2R i) (h3R i) (h4R i)
  choose pm2 hm2 using hmain
  have hcorr i := hDb i u hu h0 h1 h2 h3 R hR h0R h1R h2R h3R
  choose pc2 hc2 using hcorr
  have hd1 i : (fun x => fderiv ℝ (firstOrder a b dirs u) x (dirs i)) =
      firstOrder a b dirs (u1 i) + firstOrder (ai i) (bi i) dirs u := by
    funext x
    have hh := derivative_firstOrder a b dirs (fun j => (ha j).differentiable (by simp) x)
      (hb.differentiable (by simp) x) hu.contDiffAt (dirs i)
    simpa only [firstOrder, Pi.add_apply, ai, bi, u1, add_assoc] using hh
  have hmp i := FirstOrderJetEstimate.contDiff_firstOrder a b dirs ha hb (hu1 i)
  have hcp i := FirstOrderJetEstimate.contDiff_firstOrder (ai i) (bi i) dirs (hai i) (hbi i) hu
  have hd2 i j : (fun x => fderiv ℝ
      (fun y => fderiv ℝ (firstOrder a b dirs u) y (dirs i)) x (dirs j)) =
      (fun x => fderiv ℝ (firstOrder a b dirs (u1 i)) x (dirs j)) +
      (fun x => fderiv ℝ (firstOrder (ai i) (bi i) dirs u) x (dirs j)) := by
    funext x
    rw [hd1 i, fderiv_add ((hmp i).differentiable (by simp) x)
      ((hcp i).differentiable (by simp) x)]
    rfl
  have hd3 i j k : (fun x => fderiv ℝ (fun y => fderiv ℝ
      (fun z => fderiv ℝ (firstOrder a b dirs u) z (dirs i)) y (dirs j)) x (dirs k)) =
      (fun x => fderiv ℝ (fun y => fderiv ℝ (firstOrder a b dirs (u1 i)) y (dirs j)) x (dirs k)) +
      (fun x => fderiv ℝ (fun y => fderiv ℝ (firstOrder (ai i) (bi i) dirs u) y (dirs j)) x (dirs k)) := by
    funext x
    rw [hd2 i j, fderiv_add ((jet_smooth (hmp i) j).differentiable (by simp) x)
      ((jet_smooth (hcp i) j).differentiable (by simp) x)]
    rfl
  have hp3 i j k : MemLp
      (fun x => fderiv ℝ (fun y => fderiv ℝ
        (fun z => fderiv ℝ (firstOrder a b dirs u) z (dirs i)) y (dirs j)) x (dirs k)) 2 volume := by
    rw [hd3]
    exact (pm2 i j k).add (pc2 i j k)
  refine ⟨hp3, ?_⟩
  intro i j k
  have hn := norm_add_toLp (hp3 i j k) (pm2 i j k) (pc2 i j k) (hd3 i j k)
  have hc := (hc2 i j k).trans (mul_le_mul_of_nonneg_right (hDT i) hR)
  calc
    _ ≤ B * R + T * R := hn.trans (add_le_add (hm2 i j k) hc)
    _ = _ := (add_mul B T R).symm

end IndexTheory.Index.EuclideanH4Upper
