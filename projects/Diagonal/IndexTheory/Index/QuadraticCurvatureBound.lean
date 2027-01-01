import IndexTheory.Index.ResidualBoundCompletion
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.QuadraticCurvatureBound
/-- The literal signed SW curvature equation converts a proved physical
quadratic bound into simultaneous perturbed-curvature and linear d-plus bounds. -/
theorem simultaneous_bounds
    {A E R V F : Type*} [AddCommGroup R] [NormedAddCommGroup V]
    (q : E → R) (d : A → R) (r : R) (j : R →+ V)
    (D : A × E → F) (zeroF : F)
    (h : ∀ η, ∃ B : ℝ, 0 ≤ B ∧ ∀ a s,
      D (a,s)=zeroF → q s-(r+d a)=η → ‖j (q s)‖≤B) :
    ∀ η, ∃ B : ℝ, 0 ≤ B ∧ ∀ a s,
      D (a,s)=zeroF → q s-(r+d a)=η →
      ‖j (q s)‖≤B ∧ ‖j (r+d a)‖≤B ∧ ‖j (d a)‖≤B := by
  intro η
  obtain ⟨B,hB,hbound⟩ := h η
  refine ⟨B+‖j η‖+‖j r‖,by positivity,?_⟩
  intro a s hD hF
  have hq := hbound a s hD hF
  have hcurv : j (r+d a) = j (q s) - j η := by
    rw [← hF,map_sub,sub_sub_cancel]
  have hc : ‖j (r+d a)‖ ≤ B+‖j η‖ := by
    rw [hcurv]
    exact (norm_sub_le _ _).trans (add_le_add hq le_rfl)
  have hd : j (d a) = j (r+d a) - j r := by simp
  refine ⟨by linarith [norm_nonneg (j η),norm_nonneg (j r)],
    by linarith [norm_nonneg (j r)],?_⟩
  rw [hd]
  exact (norm_sub_le _ _).trans (add_le_add hc le_rfl)

/-- Restrict simultaneous physical bounds to the actual affine coefficient
slice, with a bound for d-plus of the Coulomb displacement itself. -/
theorem affine_simultaneous_bounds
    {A E P R V F : Type*} [Add A] [Add E] [AddCommGroup R] [NormedAddCommGroup V]
    (q : E → R) (d : A → R) (r : R) (j : R →+ V)
    (D : A × E → F) (zeroF : F)
    (h : ∀ η, ∃ K : ℝ, 0 ≤ K ∧ ∀ a s,
      D (a,s)=zeroF → q s-(r+d a)=η →
      ‖j (q s)‖≤K ∧ ‖j (r+d a)‖≤K ∧ ‖j (d a)‖≤K)
    (hd : ∀ a b, d (a+b)=d a+d b) (J : P → A) (β : A) (u : E) :
    ∀ η, ∃ K : ℝ, 0 ≤ K ∧ ∀ x : P × E,
      D (β+J x.1,u+x.2)=zeroF → q (u+x.2)-((r+d β)+d (J x.1))=η →
      ‖j (q (u+x.2))‖≤K ∧ ‖j ((r+d β)+d (J x.1))‖≤K ∧ ‖j (d (J x.1))‖≤K := by
  intro η
  obtain ⟨K,hK,hbound⟩ := h η
  refine ⟨K+‖j (d β)‖,by positivity,?_⟩
  intro x hD hF
  have hfull : q (u+x.2)-(r+d (β+J x.1))=η := by
    simpa only [hd,add_assoc] using hF
  obtain ⟨hq,hc,hl⟩ := hbound _ _ hD hfull
  have hq' : ‖j (q (u+x.2))‖≤K+‖j (d β)‖ := by linarith [norm_nonneg (j (d β))]
  have hc' : ‖j ((r+d β)+d (J x.1))‖≤K+‖j (d β)‖ := by
    rw [hd,← add_assoc] at hc
    linarith [norm_nonneg (j (d β))]
  refine ⟨hq',hc',?_⟩
  have he : j (d (J x.1)) = j (d (β+J x.1))-j (d β) := by simp [hd]
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add hl le_rfl)

end IndexTheory.Index.QuadraticCurvatureBound
#lint- only unusedArguments simpNF synTaut
