import Continuation.DiracH2Upper.UpperCorrection

/-! Two applications of the existing correction estimate control the actual
ordered second derivative. No new completed operator or derivative commutation
is used. -/
noncomputable section
namespace Smoothability.DiracH3Upper
open MeasureTheory Set
open scoped ContDiff Topology
variable {n : ℕ} {S F G : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
local notation "E" => EuclideanSpace ℝ (Fin n)

private theorem jet_smooth {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {g : E → Z} (hg : ContDiff ℝ ∞ g) (v : E) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ g x v) :=
  (hg.fderiv_right (by simp)).clm_apply contDiff_const

private theorem matrix_apply_compact (B : E → F →L[ℝ] G) {g : E → F}
    (hc : HasCompactSupport g) : HasCompactSupport (fun x => B x (g x)) := by
  apply hc.mono
  intro x hx
  change g x ≠ 0
  intro hg
  exact hx (by simp only [hg, map_zero])

/-- An actual identity `p = f + B u` controls the ordered `w` derivative of
its `v` derivative using only the displayed five uniform bounds. Smoothness
of `f` is a classical premise; compact support of `f` is not required. -/
theorem exists_second_derivative_upper_of_matrix_identity_bound
    (B : E → F →L[ℝ] G) (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B)
    (v w : E) (u : S → E → F) (p f : S → E → G)
    (hu : ∀ s, ContDiff ℝ ∞ (u s)) (huc : ∀ s, HasCompactSupport (u s))
    (hp : ∀ s, ContDiff ℝ ∞ (p s)) (hpc : ∀ s, HasCompactSupport (p s))
    (hfSmooth : ∀ s, ContDiff ℝ ∞ (f s))
    (hf : ∀ s, p s = fun y => f s y + B y (u s y))
    (N : S → ℝ) (hN : ∀ s, 0 ≤ N s)
    (hvalue : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, (eLpNorm (u s) 2 volume).toReal ≤ C * N s)
    (hduv : ∃ C : ℝ, 0 ≤ C ∧ ∀ s,
      (eLpNorm (fun y => fderiv ℝ (u s) y v) 2 volume).toReal ≤ C * N s)
    (hduw : ∃ C : ℝ, 0 ≤ C ∧ ∀ s,
      (eLpNorm (fun y => fderiv ℝ (u s) y w) 2 volume).toReal ≤ C * N s)
    (hduvw : ∃ C : ℝ, 0 ≤ C ∧ ∀ s,
      (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ (u s) y v) x w)
        2 volume).toReal ≤ C * N s)
    (hdpvw : ∃ C : ℝ, 0 ≤ C ∧ ∀ s,
      (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ (p s) y v) x w)
        2 volume).toReal ≤ C * N s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s,
      (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ (f s) y v) x w)
        2 volume).toReal ≤ C * N s := by
  let uv := fun s x => fderiv ℝ (u s) x v
  let pv := fun s x => fderiv ℝ (p s) x v
  let fv := fun s x => fderiv ℝ (f s) x v
  let Bv := fun x => fderiv ℝ B x v
  let q := fun s x => pv s x - B x (uv s x)
  have huv s : ContDiff ℝ ∞ (uv s) := jet_smooth (hu s) v
  have hucv s : HasCompactSupport (uv s) := (huc s).fderiv_apply ℝ v
  have hpv s : ContDiff ℝ ∞ (pv s) := jet_smooth (hp s) v
  have hpcv s : HasCompactSupport (pv s) := (hpc s).fderiv_apply ℝ v
  have hBv : ContDiff ℝ ∞ Bv := jet_smooth hB v
  have hBvc : HasCompactSupport Bv := hBc.fderiv_apply ℝ v
  have hq s : ContDiff ℝ ∞ (q s) := (hpv s).sub (hB.clm_apply (huv s))
  have hqc s : HasCompactSupport (q s) :=
    (hpcv s).sub (matrix_apply_compact B (hucv s))
  have hpv_identity : ∀ s, pv s = fun x => q s x + B x (uv s x) := by
    intro s
    funext x
    dsimp only [q]
    abel
  have hq_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ s,
      (eLpNorm (fun x => fderiv ℝ (q s) x w) 2 volume).toReal ≤ C * N s :=
    DiracH2Upper.exists_derivative_upper_of_matrix_identity_bound B hB hBc w uv pv q
      huv hucv hpv hpcv hpv_identity N hN hduv hduvw hdpvw
  have hpv_expansion (s : S) (x : E) :
      pv s x = fv s x + B x (uv s x) + Bv x (u s x) := by
    dsimp only [pv, fv, uv, Bv]
    rw [hf s, fderiv_fun_add ((hfSmooth s).differentiable (by simp) x)
      ((hB.clm_apply (hu s)).differentiable (by simp) x),
      fderiv_clm_apply (hB.differentiable (by simp) x) ((hu s).differentiable (by simp) x)]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
    abel
  have hq_identity : ∀ s, q s = fun x => fv s x + Bv x (u s x) := by
    intro s
    funext x
    change pv s x - B x (uv s x) = fv s x + Bv x (u s x)
    rw [hpv_expansion s x]
    abel
  exact DiracH2Upper.exists_derivative_upper_of_matrix_identity_bound Bv hBv hBvc w
    u q fv hu huc hq hqc hq_identity N hN hvalue hduw hq_bound

end Smoothability.DiracH3Upper
