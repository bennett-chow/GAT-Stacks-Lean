import Continuation.DiracEulerJet.EulerJet

/-! Jets determined by an actual Euler recurrence germ. -/
noncomputable section
open Filter
open scoped Topology ContDiff
variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A genuine Euler recurrence determines the zeroth, first and mixed second source
jets with the exact weights, including the exceptional zero weights. -/
theorem ContDiffAt.euler_recurrence_jets {f g : V → F}
    (hf : ContDiffAt ℝ 3 f 0) (c : ℝ)
    (hrec : (fun x => fderiv ℝ f x x + c • f x) =ᶠ[𝓝 0] g) :
    g 0 = c • f 0 ∧ fderiv ℝ g 0 = (c + 1) • fderiv ℝ f 0 ∧
      ∀ X Y : V, fderiv ℝ (fun x => fderiv ℝ g x X) 0 Y =
        (c + 2) • fderiv ℝ (fderiv ℝ f) 0 Y X := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [map_zero, zero_add] using hrec.self_of_nhds.symm
  · exact hrec.fderiv_eq.symm.trans
      ((hf.of_le (by norm_num)).fderiv_euler_add_smul_zero c)
  · intro X Y
    have hd : (fun x => fderiv ℝ g x X) =ᶠ[𝓝 0]
        fun x => fderiv ℝ (fun y => fderiv ℝ f y y + c • f y) x X := by
      filter_upwards [hrec.eventually_nhds] with x hx
      exact congrArg (fun T : V →L[ℝ] F => T X) (Filter.EventuallyEq.fderiv_eq hx).symm
    exact (congrArg (fun T : V →L[ℝ] F => T Y) hd.fderiv_eq).trans
      (hf.fderiv_fderiv_euler_add_smul_zero c X Y)

/-- For the first radial recurrence, a source whose first two jets vanish gives zero
value and first derivative and exactly one third of its mixed second jet. -/
theorem ContDiffAt.first_euler_recurrence_second_jet {f g : V → F}
    (hf : ContDiffAt ℝ 3 f 0)
    (hrec : (fun x => fderiv ℝ f x x + f x) =ᶠ[𝓝 0] g)
    (hg : g 0 = 0) (hdg : fderiv ℝ g 0 = 0) :
    f 0 = 0 ∧ fderiv ℝ f 0 = 0 ∧ ∀ X Y : V,
      fderiv ℝ (fderiv ℝ f) 0 Y X =
        (1 / 3 : ℝ) • fderiv ℝ (fun x => fderiv ℝ g x X) 0 Y := by
  have heq : (fun x => fderiv ℝ f x x + (1 : ℝ) • f x) =ᶠ[𝓝 0] g := by
    simpa only [one_smul] using hrec
  obtain ⟨h0, h1, h2⟩ := hf.euler_recurrence_jets 1 heq
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hg, one_smul] using h0.symm
  · have hz : (2 : ℝ) • fderiv ℝ f 0 = 0 := by
      simpa only [one_add_one_eq_two, hdg] using h1.symm
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
  · intro X Y
    rw [h2 X Y]
    module
