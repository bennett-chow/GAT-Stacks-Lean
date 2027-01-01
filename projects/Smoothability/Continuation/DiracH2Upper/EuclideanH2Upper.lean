import Continuation.DiracH2Upper.CompactCoefficientLp
import Continuation.DiracFirstJet.Donor.FirstJetImageBound
import Continuation.DiracFirstJetImage.MatrixFirstJetBound

/-! Original Euclidean first-order H2 upper bound, exact SpinorH2Dirac4.lean:16–175,
fixed IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Original values and hypotheses retained; original resource overrides omitted. -/
noncomputable section
namespace IndexTheory.Index.EuclideanH2Upper
open MeasureTheory FirstOrderGraphMollification FirstOrderSmoothCommutator
open scoped ContDiff ENNReal
variable {d : ℕ} {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "dirs" => (fun j : Fin d => EuclideanSpace.single j (1 : ℝ))

private theorem memLp_firstOrder
    {a : Fin d → E → V →L[ℝ] W} {b : E → V →L[ℝ] W}
    (ha : ∀ j, Continuous (a j)) (hac : ∀ j, HasCompactSupport (a j))
    (hb : Continuous b) (hbc : HasCompactSupport b)
    {u : E → V} (h0 : MemLp u 2 volume)
    (h1 : ∀ j, MemLp (fun x => fderiv ℝ u x (dirs j)) 2 volume) :
    MemLp (firstOrder a b dirs u) 2 volume := by
  exact (memLp_finsetSum _ (fun j _ =>
    FirstOrderWeakPartials.memLp_compact_coefficient_apply (ha j) (hac j) (h1 j))).add
      (FirstOrderWeakPartials.memLp_compact_coefficient_apply hb hbc h0)

private theorem norm_firstOrder_le
    (a : Fin d → E → V →L[ℝ] W) (b : E → V →L[ℝ] W)
    {B : ℝ}
    (ha : ∀ j x, ‖a j x‖ ≤ B) (hb : ∀ x, ‖b x‖ ≤ B)
    (u : E → V) (x : E) :
    ‖firstOrder a b dirs u x‖ ≤ B * (‖u x‖ + ∑ j, ‖fderiv ℝ u x (dirs j)‖) := by
  calc
    _ ≤ ‖∑ j, a j x (fderiv ℝ u x (dirs j))‖ + ‖b x (u x)‖ := norm_add_le _ _
    _ ≤ (∑ j, B * ‖fderiv ℝ u x (dirs j)‖) + B * ‖u x‖ :=
      add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
        ((a j x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (ha j x) (norm_nonneg _))))
        (((b x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)))
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- A single coefficient-dependent constant controls the actual output and
every first derivative. All output L2 assertions are produced internally.
The second-jet indices are outer derivative first, inner derivative second. -/
theorem exists_firstOrder_H2_bound
    (a : Fin d → E → V →L[ℝ] W) (b : E → V →L[ℝ] W)
    (ha : ∀ j, ContDiff ℝ ∞ (a j)) (hac : ∀ j, HasCompactSupport (a j))
    (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : E → V) (_hu : ContDiff ℝ ∞ u)
      (h0 : MemLp u 2 volume)
      (h1 : ∀ j, MemLp (fun x => fderiv ℝ u x (dirs j)) 2 volume)
      (h2 : ∀ i j, MemLp
        (fun x => fderiv ℝ (fun y => fderiv ℝ u y (dirs j)) x (dirs i)) 2 volume),
      ∃ hp : MemLp (firstOrder a b dirs u) 2 volume,
      ∃ hp1 : ∀ i, MemLp (fun x => fderiv ℝ (firstOrder a b dirs u) x (dirs i)) 2 volume,
        ‖hp.toLp _‖ ≤ C * (‖h0.toLp u‖ + ∑ j, ‖(h1 j).toLp _‖ +
          ∑ i, ∑ j, ‖(h2 i j).toLp _‖) ∧
        ∀ i, ‖(hp1 i).toLp _‖ ≤ C * (‖h0.toLp u‖ + ∑ j, ‖(h1 j).toLp _‖ +
          ∑ i, ∑ j, ‖(h2 i j).toLp _‖) := by
  classical
  let A : Option (Fin d) → E → V →L[ℝ] W := fun j => j.elim b a
  have hA (j) : ContDiff ℝ ∞ (A j) := by
    cases j with
    | none => exact hb
    | some j => exact ha j
  have hAc (j) : HasCompactSupport (A j) := by
    cases j with
    | none => exact hbc
    | some j => exact hac j
  choose K hK hbound using fun (j i : Option (Fin d)) =>
    ZeroOrderH1.exists_matrix_firstJet_bound (A j) (hA j) (hAc j) (i.elim 0 dirs)
  let B := ∑ ji : Option (Fin d) × Option (Fin d), K ji.1 ji.2
  have hB : 0 ≤ B := Finset.sum_nonneg fun ji _ => hK ji.1 ji.2
  have hKB (j i) : K j i ≤ B := Finset.single_le_sum
    (fun ji _ => hK ji.1 ji.2) (Finset.mem_univ (j,i))
  have hab (j x) : ‖a j x‖ ≤ B := (hbound (some j) none x).1.trans (hKB _ _)
  have hbb (x) : ‖b x‖ ≤ B := (hbound none none x).1.trans (hKB _ _)
  have had (i j x) : ‖fderiv ℝ (a j) x (dirs i)‖ ≤ B :=
    (hbound (some j) (some i) x).2.trans (hKB _ _)
  have hbd (i x) : ‖fderiv ℝ b x (dirs i)‖ ≤ B :=
    (hbound none (some i) x).2.trans (hKB _ _)
  refine ⟨2 * B, mul_nonneg (by norm_num) hB, ?_⟩
  intro u hu h0 h1 h2
  let u1 := fun j x => fderiv ℝ u x (dirs j)
  let u2 := fun i j x => fderiv ℝ (u1 j) x (dirs i)
  have hswap (i j x) : fderiv ℝ (u1 i) x (dirs j) = u2 i j x :=
    mixed_partial_commute hu.contDiffAt (dirs i) (dirs j)
  have hp := memLp_firstOrder (fun j => (ha j).continuous) hac hb.continuous hbc h0 h1
  have hd (i x) : fderiv ℝ (firstOrder a b dirs u) x (dirs i) =
      firstOrder a b dirs (u1 i) x +
        (∑ j, (fderiv ℝ (a j) x (dirs i)) (u1 j x)) +
          (fderiv ℝ b x (dirs i)) (u x) :=
    derivative_firstOrder a b dirs (fun j => (ha j).differentiable (by simp) x)
      (hb.differentiable (by simp) x) hu.contDiffAt (dirs i)
  have hdu1 (i j) : MemLp (fun x => fderiv ℝ (u1 i) x (dirs j)) 2 volume := by
    simpa only [hswap] using h2 i j
  have hp1 (i) : MemLp (fun x => fderiv ℝ (firstOrder a b dirs u) x (dirs i)) 2 volume := by
    have htop := memLp_firstOrder (fun j => (ha j).continuous) hac hb.continuous hbc
      (h1 i) (hdu1 i)
    have hmid := memLp_finsetSum Finset.univ (fun j _ =>
      FirstOrderWeakPartials.memLp_compact_coefficient_apply
        (((ha j).continuous_fderiv (by simp)).clm_apply continuous_const)
        ((hac j).fderiv_apply ℝ (dirs i)) (h1 j))
    have hlast := FirstOrderWeakPartials.memLp_compact_coefficient_apply
      ((hb.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hbc.fderiv_apply ℝ (dirs i)) h0
    convert (htop.add hmid).add hlast using 1
    ext x
    exact hd i x
  let jets : Fin d ⊕ (Fin d × Fin d) → E → V := Sum.elim u1 (fun ij => u2 ij.1 ij.2)
  have hjets (k) : MemLp (jets k) 2 volume := by
    cases k with
    | inl j => exact h1 j
    | inr ij => exact h2 ij.1 ij.2
  have hsum (x) : (∑ k, ‖jets k x‖) = (∑ j, ‖u1 j x‖) + ∑ i, ∑ j, ‖u2 i j x‖ := by
    simp only [jets, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr]
  have hs1 (x) : 0 ≤ ∑ j, ‖u1 j x‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hs2 (x) : 0 ≤ ∑ i, ∑ j, ‖u2 i j x‖ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hval (x) : ‖firstOrder a b dirs u x‖ ≤
      (2 * B) * (‖u x‖ + ∑ k, ‖jets k x‖) := by
    have hv := norm_firstOrder_le a b hab hbb u x
    rw [hsum]
    change ‖firstOrder a b dirs u x‖ ≤ (2 * B) * (‖u x‖ + ((∑ j, ‖u1 j x‖) + ∑ i, ∑ j, ‖u2 i j x‖))
    change ‖firstOrder a b dirs u x‖ ≤ B * (‖u x‖ + ∑ j, ‖u1 j x‖) at hv
    nlinarith [mul_nonneg hB (norm_nonneg (u x)), mul_nonneg hB (hs1 x), mul_nonneg hB (hs2 x)]
  have hder (i x) : ‖fderiv ℝ (firstOrder a b dirs u) x (dirs i)‖ ≤
      (2 * B) * (‖u x‖ + ∑ k, ‖jets k x‖) := by
    have ht := norm_firstOrder_le a b hab hbb (u1 i) x
    simp only [hswap] at ht
    have hm : ‖∑ j, (fderiv ℝ (a j) x (dirs i)) (u1 j x)‖ ≤ B * ∑ j, ‖u1 j x‖ := by
      calc
        _ ≤ ∑ j, ‖(fderiv ℝ (a j) x (dirs i)) (u1 j x)‖ := norm_sum_le _ _
        _ ≤ ∑ j, B * ‖u1 j x‖ := Finset.sum_le_sum fun j _ =>
          ((fderiv ℝ (a j) x (dirs i)).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (had i j x) (norm_nonneg _))
        _ = _ := (Finset.mul_sum _ _ _).symm
    have hl : ‖(fderiv ℝ b x (dirs i)) (u x)‖ ≤ B * ‖u x‖ :=
      ((fderiv ℝ b x (dirs i)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hbd i x) (norm_nonneg _))
    have hi : ‖u1 i x‖ ≤ ∑ j, ‖u1 j x‖ :=
      Finset.single_le_sum (fun j _ => norm_nonneg (u1 j x)) (Finset.mem_univ i)
    have hi2 : (∑ j, ‖u2 i j x‖) ≤ ∑ k, ∑ j, ‖u2 k j x‖ :=
      Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun j _ => norm_nonneg (u2 k j x))
        (Finset.mem_univ i)
    rw [hd, hsum]
    have ht' := mul_le_mul_of_nonneg_left (add_le_add hi hi2) hB
    have htri := (norm_add_le
      (firstOrder a b dirs (u1 i) x + ∑ j, (fderiv ℝ (a j) x (dirs i)) (u1 j x))
      ((fderiv ℝ b x (dirs i)) (u x))).trans
      (add_le_add (norm_add_le _ _) le_rfl)
    nlinarith [mul_nonneg hB (norm_nonneg (u x)), mul_nonneg hB (hs1 x), mul_nonneg hB (hs2 x)]
  have hnorm : (∑ k, ‖(hjets k).toLp (jets k)‖) =
      (∑ j, ‖(h1 j).toLp _‖) + ∑ i, ∑ j, ‖(h2 i j).toLp _‖ := by
    simp only [Lp.norm_toLp, jets, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Sum.elim_inl, Sum.elim_inr]
    rfl
  refine ⟨hp, hp1, ?_, ?_⟩
  · have h := Spin4.DiracChartEstimate4.norm_toLp_le_of_norm_le_add_sum
      (mul_nonneg (by norm_num) hB) hp h0 hjets hval
    simpa only [hnorm, ← add_assoc] using h
  · intro i
    have h := Spin4.DiracChartEstimate4.norm_toLp_le_of_norm_le_add_sum
      (mul_nonneg (by norm_num) hB) (hp1 i) h0 hjets (hder i)
    simpa only [hnorm, ← add_assoc] using h

end IndexTheory.Index.EuclideanH2Upper
