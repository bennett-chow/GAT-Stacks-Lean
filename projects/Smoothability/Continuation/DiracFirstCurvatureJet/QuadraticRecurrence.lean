import Continuation.DiracEulerJet.RecurrenceJet
import Continuation.DiracQuadraticJet.OneForm

/-! The first Euler recurrence with a finite quadratic one-form source. -/
noncomputable section
open Filter
open scoped Topology ContDiff
namespace ContinuousLinearMap
variable {V W E F : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A first Euler recurrence whose source is quadratic in a vanishing one-form
has zero lower jets and one third of the source's mixed quadratic jet. -/
theorem first_euler_recurrence_quadratic_oneForm_jet
    {ι : Type*} [Fintype ι] (B : E →L[ℝ] E →L[ℝ] F)
    {A : V → W →L[ℝ] E} {Z : ι → V → W} {f : V → F}
    (hA : ContDiffAt ℝ 2 A 0) (hZ : ∀ i, ContDiffAt ℝ 2 (Z i) 0)
    (hf : ContDiffAt ℝ 3 f 0) (hzero : A 0 = 0)
    (hrec : (fun x => fderiv ℝ f x x + f x) =ᶠ[𝓝 0]
      fun x => ∑ i : ι, B (A x (Z i x)) (A x (Z i x))) :
    f 0 = 0 ∧ fderiv ℝ f 0 = 0 ∧ ∀ X Y : V,
      fderiv ℝ (fderiv ℝ f) 0 Y X = (1 / 3 : ℝ) •
        ∑ i : ι, (B (fderiv ℝ A 0 X (Z i 0)) (fderiv ℝ A 0 Y (Z i 0)) +
          B (fderiv ℝ A 0 Y (Z i 0)) (fderiv ℝ A 0 X (Z i 0))) := by
  let φ := fun i x => B (A x (Z i x)) (A x (Z i x))
  have hφ (i : ι) : ContDiffAt ℝ 2 (φ i) 0 :=
    (B.contDiff.contDiffAt.comp 0 (hA.clm_apply (hZ i))).clm_apply (hA.clm_apply (hZ i))
  have hj (i : ι) : φ i 0 = 0 ∧ fderiv ℝ (φ i) 0 = 0 ∧ ∀ X Y : V,
      fderiv ℝ (fun x => fderiv ℝ (φ i) x X) 0 Y =
        B (fderiv ℝ A 0 X (Z i 0)) (fderiv ℝ A 0 Y (Z i 0)) +
          B (fderiv ℝ A 0 Y (Z i 0)) (fderiv ℝ A 0 X (Z i 0)) := by
    simpa only [one_smul] using
      B.weighted_oneForm_quadratic_jet hA (hZ i) (contDiffAt_const (c := (1 : ℝ))) hzero
  have hg0 : (∑ i : ι, φ i 0) = 0 := by simp only [fun i => (hj i).1, Finset.sum_const_zero]
  have hdg0 : fderiv ℝ (fun x => ∑ i : ι, φ i x) 0 = 0 := by
    rw [fderiv_fun_sum (fun i _ => (hφ i).differentiableAt (by norm_num))]
    simp only [fun i => (hj i).2.1, Finset.sum_const_zero]
  obtain ⟨h0, h1, h2⟩ := hf.first_euler_recurrence_second_jet hrec hg0 hdg0
  refine ⟨h0, h1, ?_⟩
  intro X Y
  have hnear : ∀ᶠ x in 𝓝 (0 : V), ∀ i : ι, DifferentiableAt ℝ (φ i) x :=
    eventually_all.mpr fun i =>
      ((hφ i).of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)).eventually
        (by norm_num) |>.mono fun x hx => hx.differentiableAt one_ne_zero
  have hd : (fun x => fderiv ℝ (fun y => ∑ i : ι, φ i y) x X) =ᶠ[𝓝 0]
      fun x => ∑ i : ι, fderiv ℝ (φ i) x X := by
    filter_upwards [hnear] with x hx
    rw [fderiv_fun_sum (fun i _ => hx i), sum_apply]
  have hi (i : ι) : DifferentiableAt ℝ (fun x => fderiv ℝ (φ i) x X) 0 :=
    (((hφ i).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const X)
  rw [h2 X Y]
  congr 1
  change fderiv ℝ (fun x => fderiv ℝ (fun y => ∑ i : ι, φ i y) x X) 0 Y = _
  rw [hd.fderiv_eq, fderiv_fun_sum (fun i _ => hi i), sum_apply]
  exact Finset.sum_congr rfl (fun i _ => (hj i).2.2 X Y)

end ContinuousLinearMap
