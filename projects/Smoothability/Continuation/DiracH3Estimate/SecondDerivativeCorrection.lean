import Continuation.DiracH3Estimate.SecondMatrixProduct

/-! Uniform ordered second-derivative bounds for the genuine compact cutoff correction.
All four input jets are retained and all constants are chosen before the section.
This generic receiving assembly requires an actual product identity and proved lower jet
bounds; it introduces no geometric estimate or reference-connection assertion. -/
noncomputable section
namespace Smoothability.DiracH3Estimate
open MeasureTheory Set
open IndexTheory.Index.Spin4.DiracChartEstimate4
open scoped ContDiff Topology
variable {n : ℕ} {S F G : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
local notation "E" => EuclideanSpace ℝ (Fin n)

private theorem second_memLp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u : E → V} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (v w : E) :
    MemLp (fun x => fderiv ℝ (fun y => fderiv ℝ u y v) x w) 2 volume := by
  have hd : ContDiff ℝ ∞ (fun y => fderiv ℝ u y v) :=
    (hu.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  exact ((hd.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    ((hc.fderiv_apply ℝ v).fderiv_apply ℝ w)

/-- A fixed genuine identity f=p+B*u has uniform ordered second-derivative control.
The input value, both first derivatives and the ordered second derivative are all used. -/
theorem exists_second_derivative_correction_bound
    (B : E → F →L[ℝ] G) (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B)
    (v w : E) (u : S → E → F) (p f : S → E → G)
    (hu : ∀ s, ContDiff ℝ ∞ (u s)) (huc : ∀ s, HasCompactSupport (u s))
    (hp : ∀ s, ContDiff ℝ ∞ (p s)) (hpc : ∀ s, HasCompactSupport (p s))
    (hf : ∀ s, f s = fun y => p s y + B y (u s y))
    (N M : S → ℝ) (hN : ∀ s, 0 ≤ N s) (hM : ∀ s, 0 ≤ M s)
    (hvalue : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, (eLpNorm (u s) 2 volume).toReal ≤ C * N s)
    (hdv : ∃ C : ℝ, 0 ≤ C ∧ ∀ s,
      (eLpNorm (fun y => fderiv ℝ (u s) y v) 2 volume).toReal ≤ C * N s)
    (hdw : ∃ C : ℝ, 0 ≤ C ∧ ∀ s,
      (eLpNorm (fun y => fderiv ℝ (u s) y w) 2 volume).toReal ≤ C * N s)
    (hdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ s,
      (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ (u s) y v) x w)
        2 volume).toReal ≤ C * N s)
    (hddp : ∃ C : ℝ, 0 ≤ C ∧ ∀ s,
      (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ (p s) y v) x w)
        2 volume).toReal ≤ C * M s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s,
      (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ (f s) y v) x w)
        2 volume).toReal ≤ C * (N s + M s) := by
  obtain ⟨K, hK, hKb⟩ := IndexTheory.Index.SecondMatrixProduct.exists_secondJet_bound
    B hB hBc v w
  obtain ⟨C₀, hC₀, hvalue⟩ := hvalue
  obtain ⟨C₁, hC₁, hdv⟩ := hdv
  obtain ⟨C₂, hC₂, hdw⟩ := hdw
  obtain ⟨C₃, hC₃, hdd⟩ := hdd
  obtain ⟨C₄, hC₄, hddp⟩ := hddp
  have hsumC : 0 ≤ C₀ + C₁ + C₂ + C₃ := by positivity
  refine ⟨C₄ + K * (C₀ + C₁ + C₂ + C₃),
    add_nonneg hC₄ (mul_nonneg hK hsumC), ?_⟩
  intro s
  let Bu := fun y => B y (u s y)
  have hBu : ContDiff ℝ ∞ Bu := hB.clm_apply (hu s)
  have hBuc : HasCompactSupport Bu := by
    apply (huc s).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal ?_ (isClosed_tsupport _)
    intro y hy
    by_contra hn
    exact hy ((congrArg (B y) (image_eq_zero_of_notMem_tsupport hn)).trans (map_zero _))
  have huL : MemLp (u s) 2 volume :=
    (hu s).continuous.memLp_of_hasCompactSupport (huc s)
  have hvL : MemLp (fun y => fderiv ℝ (u s) y v) 2 volume :=
    (((hu s).continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((huc s).fderiv_apply ℝ v)
  have hwL : MemLp (fun y => fderiv ℝ (u s) y w) 2 volume :=
    (((hu s).continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((huc s).fderiv_apply ℝ w)
  have hvwL := second_memLp (hu s) (huc s) v w
  have hprod := second_memLp hBu hBuc v w
  have hmain := second_memLp (hp s) (hpc s) v w
  have hdu : ContDiff ℝ ∞ (fun y => fderiv ℝ (p s) y v) :=
    ((hp s).contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hdBu : ContDiff ℝ ∞ (fun y => fderiv ℝ Bu y v) :=
    (hBu.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hfirst : (fun y => fderiv ℝ (f s) y v) =
      fun y => fderiv ℝ (p s) y v + fderiv ℝ Bu y v := by
    funext y
    rw [hf s]
    exact congrArg (fun L : E →L[ℝ] G => L v)
      (fderiv_add ((hp s).differentiable (by simp) y) (hBu.differentiable (by simp) y))
  have hsecond : (fun x => fderiv ℝ (fun y => fderiv ℝ (f s) y v) x w) =
      (fun x => fderiv ℝ (fun y => fderiv ℝ (p s) y v) x w) +
      (fun x => fderiv ℝ (fun y => fderiv ℝ Bu y v) x w) := by
    rw [hfirst]
    funext x
    exact congrArg (fun L : E →L[ℝ] G => L w)
      (fderiv_add (hdu.differentiable (by simp) x) (hdBu.differentiable (by simp) x))
  have hout : MemLp (fun x => fderiv ℝ (fun y => fderiv ℝ (f s) y v) x w) 2 volume := by
    rw [hsecond]
    exact hmain.add hprod
  have htriangle := toReal_eLpNorm_le_of_norm_le_add_sum (B := 1) (by norm_num)
    hout.aestronglyMeasurable hmain (fun _ : Unit => hprod) (fun x => by
      rw [congrFun hsecond x]
      simpa only [Pi.add_apply, Fintype.sum_unique, one_mul] using norm_add_le
        (fderiv ℝ (fun y => fderiv ℝ (p s) y v) x w)
        (fderiv ℝ (fun y => fderiv ℝ Bu y v) x w))
  simp only [Fintype.sum_unique, one_mul] at htriangle
  have hmatrix := IndexTheory.Index.SecondMatrixProduct.second_product_toLp_le
    hB v w hK hKb (hu s) huL hvL hwL hvwL hprod
  simp only [Lp.norm_toLp] at hmatrix
  have htotal := htriangle.trans (add_le_add le_rfl hmatrix)
  have hinputs := add_le_add (add_le_add (add_le_add (hvalue s) (hdv s)) (hdw s)) (hdd s)
  have hfinal := htotal.trans (add_le_add (hddp s) (mul_le_mul_of_nonneg_left hinputs hK))
  exact hfinal.trans (by
    nlinarith [mul_nonneg hC₄ (hN s), mul_nonneg (mul_nonneg hK hsumC) (hM s)])

end Smoothability.DiracH3Estimate
