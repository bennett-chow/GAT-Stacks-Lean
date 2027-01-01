import IndexTheory.Index.ResidualBoundCompletion
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.ResidualBoundedParameters

/-- A proved residual inequality gives one bound simultaneously for every
parameter whose physical residual norm is at most the prescribed radius. -/
theorem uniform_on_parameter_ball
    {A E D₀ R V W Z : Type*} [Zero D₀]
    [NormedAddCommGroup V] [NormedAddCommGroup W] [NormedAddCommGroup Z]
    (i : E → V) (D : A × E → D₀) (F : A × E → R)
    (jD : D₀ → W) (jF : R → Z) (hjD : jD 0 = 0) (K : ℝ)
    (h : ∀ a s, ‖i s‖ ^ 2 ≤ 2 * ‖jD (D (a,s))‖ ^ 2 + K +
      2 * ‖jF (F (a,s))‖ ^ 2) :
    ∀ L : ℝ, 0 ≤ L → ∃ B : ℝ, 0 ≤ B ∧ ∀ η, ‖jF η‖ ≤ L →
      ∀ a s, D (a,s)=0 → F (a,s)=η → ‖i s‖≤B := by
  intro L hL
  refine ⟨Real.sqrt (K+2*L^2),Real.sqrt_nonneg _,?_⟩
  intro η hη a s hD hF
  apply Real.le_sqrt_of_sq_le
  have he := h a s
  simp only [hD,hF,hjD,norm_zero,zero_pow (by decide : 2≠0),mul_zero,zero_add] at he
  have hs := sq_le_sq₀ (norm_nonneg (jF η)) hL
  nlinarith [hs.mpr hη]

/-- The same parameter ball supplies simultaneous quadratic, curvature and
linear-curvature bounds, with a constant chosen before the parameter. -/
theorem simultaneous_on_parameter_ball
    {A E R V F : Type*} [AddCommGroup R] [NormedAddCommGroup V]
    (q : E → R) (d : A → R) (r : R) (j : R →+ V)
    (D : A × E → F) (zeroF : F)
    (h : ∀ L : ℝ, 0 ≤ L → ∃ B : ℝ, 0 ≤ B ∧ ∀ η, ‖j η‖≤L →
      ∀ a s, D (a,s)=zeroF → q s-(r+d a)=η → ‖j (q s)‖≤B) :
    ∀ L : ℝ, 0 ≤ L → ∃ B : ℝ, 0 ≤ B ∧ ∀ η, ‖j η‖≤L →
      ∀ a s, D (a,s)=zeroF → q s-(r+d a)=η →
      ‖j (q s)‖≤B ∧ ‖j (r+d a)‖≤B ∧ ‖j (d a)‖≤B := by
  intro L hL
  obtain ⟨B,hB,hbound⟩ := h L hL
  refine ⟨B+L+‖j r‖,by positivity,?_⟩
  intro η hη a s hD hF
  have hq := hbound η hη a s hD hF
  have hcurv : j (r+d a) = j (q s) - j η := by
    rw [← hF,map_sub,sub_sub_cancel]
  have hc : ‖j (r+d a)‖ ≤ B+L := by
    rw [hcurv]
    exact (norm_sub_le _ _).trans (add_le_add hq hη)
  have hd : j (d a) = j (r+d a) - j r := by simp
  refine ⟨by linarith [norm_nonneg (j r)],by linarith [norm_nonneg (j r)],?_⟩
  rw [hd]
  exact (norm_sub_le _ _).trans (add_le_add hc le_rfl)

/-- Restriction of simultaneous family bounds to the genuine affine slice. -/
theorem affine_simultaneous_on_parameter_ball
    {A E P R V F : Type*} [Add A] [Add E] [AddCommGroup R] [NormedAddCommGroup V]
    (q : E → R) (d : A → R) (r : R) (j : R →+ V)
    (D : A × E → F) (zeroF : F)
    (h : ∀ L : ℝ, 0 ≤ L → ∃ K : ℝ, 0 ≤ K ∧ ∀ η, ‖j η‖≤L →
      ∀ a s, D (a,s)=zeroF → q s-(r+d a)=η →
      ‖j (q s)‖≤K ∧ ‖j (r+d a)‖≤K ∧ ‖j (d a)‖≤K)
    (hd : ∀ a b, d (a+b)=d a+d b) (J : P → A) (β : A) (u : E) :
    ∀ L : ℝ, 0 ≤ L → ∃ K : ℝ, 0 ≤ K ∧ ∀ η, ‖j η‖≤L →
      ∀ x : P × E, D (β+J x.1,u+x.2)=zeroF → q (u+x.2)-((r+d β)+d (J x.1))=η →
      ‖j (q (u+x.2))‖≤K ∧ ‖j ((r+d β)+d (J x.1))‖≤K ∧ ‖j (d (J x.1))‖≤K := by
  intro L hL
  obtain ⟨K,hK,hbound⟩ := h L hL
  refine ⟨K+‖j (d β)‖,by positivity,?_⟩
  intro η hη x hD hF
  have hfull : q (u+x.2)-(r+d (β+J x.1))=η := by
    simpa only [hd,add_assoc] using hF
  obtain ⟨hq,hc,hl⟩ := hbound η hη _ _ hD hfull
  have hq' : ‖j (q (u+x.2))‖≤K+‖j (d β)‖ := by linarith [norm_nonneg (j (d β))]
  have hc' : ‖j ((r+d β)+d (J x.1))‖≤K+‖j (d β)‖ := by
    rw [hd,← add_assoc] at hc
    linarith [norm_nonneg (j (d β))]
  refine ⟨hq',hc',?_⟩
  have he : j (d (J x.1)) = j (d (β+J x.1))-j (d β) := by simp [hd]
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add hl le_rfl)

/-- A physical norm family bound survives restriction to an affine slice. -/
theorem affine_norm_on_parameter_ball
    {A E P F R V Z : Type*} [Add A] [Add E] [Zero F] [Norm V] [Norm Z]
    (d : A × E → F) (f : A × E → R) (fa : A → A → E → R)
    (i : E → V) (j : P → A) (k : R → Z)
    (h : ∀ L : ℝ, 0 ≤ L → ∃ B : ℝ, 0 ≤ B ∧ ∀ η, ‖k η‖≤L →
      ∀ a s, d (a,s)=0 → f (a,s)=η → ‖i s‖≤B)
    (hf : ∀ a b s, f (a+b,s)=fa a b s) (β : A) (u : E) :
    ∀ L : ℝ, 0 ≤ L → ∃ B : ℝ, 0 ≤ B ∧ ∀ η, ‖k η‖≤L →
      ∀ x : P × E, d (β+j x.1,u+x.2)=0 → fa β (j x.1) (u+x.2)=η → ‖i (u+x.2)‖≤B := by
  intro L hL
  obtain ⟨B,hB,hbound⟩ := h L hL
  refine ⟨B,hB,?_⟩
  intro η hη x hD hF
  exact hbound η hη _ _ hD ((hf _ _ _).trans hF)

end IndexTheory.Index.ResidualBoundedParameters
#lint- only unusedArguments simpNF synTaut
