import Continuation.DiracH2Upper.EuclideanH2Upper

/-! Actual ordered second derivatives of a first-order operator are bounded
by the value and ordered first, second and third input jets. -/
noncomputable section
namespace IndexTheory.Index.EuclideanH3Upper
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

/-- One constant, chosen before the function and its jet bound, controls every
ordered second output derivative. All input jets are actual classical derivatives;
no derivatives of arbitrary weak sections are assumed here. -/
theorem exists_firstOrder_second_output_bound
    (a : Fin d → E → V →L[ℝ] W) (b : E → V →L[ℝ] W)
    (ha : ∀ j, ContDiff ℝ ∞ (a j)) (hac : ∀ j, HasCompactSupport (a j))
    (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : E → V) (_hu : ContDiff ℝ ∞ u)
      (h0 : MemLp u 2 volume)
      (h1 : ∀ i, MemLp (fun x => fderiv ℝ u x (dirs i)) 2 volume)
      (h2 : ∀ i j, MemLp
        (fun x => fderiv ℝ (fun y => fderiv ℝ u y (dirs i)) x (dirs j)) 2 volume)
      (h3 : ∀ i j k, MemLp
        (fun x => fderiv ℝ (fun y => fderiv ℝ
          (fun z => fderiv ℝ u z (dirs i)) y (dirs j)) x (dirs k)) 2 volume)
      (R : ℝ) (_hR : 0 ≤ R)
      (_h0R : ‖h0.toLp u‖ ≤ R)
      (_h1R : ∀ i, ‖(h1 i).toLp _‖ ≤ R)
      (_h2R : ∀ i j, ‖(h2 i j).toLp _‖ ≤ R)
      (_h3R : ∀ i j k, ‖(h3 i j k).toLp _‖ ≤ R),
      ∃ hp2 : ∀ i j, MemLp
        (fun x => fderiv ℝ
          (fun y => fderiv ℝ (firstOrder a b dirs u) y (dirs i)) x (dirs j)) 2 volume,
        ∀ i j, ‖(hp2 i j).toLp _‖ ≤ C * R := by
  classical
  obtain ⟨B,hB,hbound⟩ := EuclideanH2Upper.exists_firstOrder_H2_bound a b ha hac hb hbc
  let ai := fun i j x => fderiv ℝ (a j) x (dirs i)
  let bi := fun i x => fderiv ℝ b x (dirs i)
  have hai i j : ContDiff ℝ ∞ (ai i j) := jet_smooth (ha j) i
  have hbi i : ContDiff ℝ ∞ (bi i) := jet_smooth hb i
  have haci i j : HasCompactSupport (ai i j) := (hac j).fderiv_apply ℝ (dirs i)
  have hbci i : HasCompactSupport (bi i) := hbc.fderiv_apply ℝ (dirs i)
  choose D hD hDb using fun i => EuclideanH2Upper.exists_firstOrder_H2_bound
    (ai i) (bi i) (hai i) (haci i) (hbi i) (hbci i)
  let T : ℝ := ∑ i, D i
  have hT : 0 ≤ T := Finset.sum_nonneg fun i _ => hD i
  have hDT i : D i ≤ T := Finset.single_le_sum (fun j _ => hD j) (Finset.mem_univ i)
  let Q : ℝ := 1 + (d : ℝ) + (d : ℝ)^2
  have hQ : 0 ≤ Q := by positivity
  refine ⟨(B+T)*Q, mul_nonneg (add_nonneg hB hT) hQ, ?_⟩
  intro u hu h0 h1 h2 h3 R hR h0R h1R h2R h3R
  have sum_bound (r : Fin d → ℝ) (hr : ∀ i, r i ≤ R) :
      (∑ i, r i) ≤ (d : ℝ) * R := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hr i)
  have double_bound (r : Fin d → Fin d → ℝ) (hr : ∀ i j, r i j ≤ R) :
      (∑ i, ∑ j, r i j) ≤ (d : ℝ)^2 * R := by
    calc
      _ ≤ ∑ i : Fin d, ((d : ℝ) * R) := Finset.sum_le_sum fun i _ => sum_bound _ (hr i)
      _ = _ := by simp [pow_two, mul_assoc]
  have hjets : ‖h0.toLp u‖ + (∑ j, ‖(h1 j).toLp _‖) +
      (∑ i, ∑ j, ‖(h2 j i).toLp _‖) ≤ Q * R := by
    have hs := sum_bound _ h1R
    have hd := double_bound _ (fun i j => h2R j i)
    dsimp only [Q]
    nlinarith
  let u1 := fun i x => fderiv ℝ u x (dirs i)
  have hu1 i : ContDiff ℝ ∞ (u1 i) := jet_smooth hu i
  have hmain (i) := hbound (u1 i) (hu1 i) (h1 i) (h2 i) (fun j k => h3 i k j)
  choose pm pm1 hm0 hm1 using hmain
  have hcorr (i) := hDb i u hu h0 h1 (fun j k => h2 k j)
  choose pc pc1 hc0 hc1 using hcorr
  have hjet1 i : ‖(h1 i).toLp _‖ + (∑ j, ‖(h2 i j).toLp _‖) +
      (∑ j, ∑ k, ‖(h3 i k j).toLp _‖) ≤ Q * R := by
    have hs := sum_bound _ (h2R i)
    have hd := double_bound _ (fun j k => h3R i k j)
    dsimp only [Q]
    nlinarith [h1R i]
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
  have hp2 i j : MemLp
      (fun x => fderiv ℝ
        (fun y => fderiv ℝ (firstOrder a b dirs u) y (dirs i)) x (dirs j)) 2 volume := by
    rw [hd2]
    exact (pm1 i j).add (pc1 i j)
  refine ⟨hp2, ?_⟩
  intro i j
  have hn := norm_add_toLp (hp2 i j) (pm1 i j) (pc1 i j) (hd2 i j)
  have hm := (hm1 i j).trans (mul_le_mul_of_nonneg_left (hjet1 i) hB)
  have hc := (hc1 i j).trans (mul_le_mul_of_nonneg_left hjets (hD i))
  have hc' := mul_le_mul_of_nonneg_right (hDT i) (mul_nonneg hQ hR)
  calc
    _ ≤ B * (Q*R) + T * (Q*R) := hn.trans (add_le_add hm (hc.trans hc'))
    _ = _ := by ring

end IndexTheory.Index.EuclideanH3Upper
