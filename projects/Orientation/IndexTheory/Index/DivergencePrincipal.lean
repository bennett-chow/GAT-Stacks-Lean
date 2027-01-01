import IndexTheory.Index.VariablePrincipalIntegration
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.DivergencePrincipal
open Filter Set MeasureTheory ScalarPrincipalCutoff VariablePrincipalIntegration
open scoped Topology ContDiff BigOperators InnerProductSpace
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

def divergence (G : E → ι → ι → ℝ) (e : ι → E) (w : E → F) (x : E) : F :=
  ∑ i, ∑ j, fderiv ℝ (fun y => G y i j • fderiv ℝ w y (e j)) x (e i)

def correction (G : E → ι → ι → ℝ) (e : ι → E) (w : E → F) (x : E) : F :=
  ∑ i, ∑ j, fderiv ℝ (fun y => G y i j) x (e i) • fderiv ℝ w x (e j)

/-- The divergence-form operator retains the coefficient derivative, with
the same literal inner-j/outer-i ordered convention. -/
theorem divergence_eq (G : E → ι → ι → ℝ) (e : ι → E) {w : E → F} {x : E}
    (hG : ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (hw : ContDiffAt ℝ 2 w x) :
    divergence G e w x = principal G e w x + correction G e w x := by
  have hd (j : ι) : DifferentiableAt ℝ (fun y => fderiv ℝ w y (e j)) x :=
    ((hw.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have he (i j : ι) :
      fderiv ℝ (fun y => G y i j • fderiv ℝ w y (e j)) x (e i) =
        G x i j • fderiv ℝ (fun y => fderiv ℝ w y (e j)) x (e i) +
          fderiv ℝ (fun y => G y i j) x (e i) • fderiv ℝ w x (e j) := by
    rw [fderiv_fun_smul (hG i j) (hd j)]
    rfl
  simp only [divergence,he,Finset.sum_add_distrib,ScalarPrincipalCutoff.principal,correction]

section Integral
variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
local notation "D" => EuclideanSpace ℝ (Fin d)

/-- Genuine Euclidean compact-support divergence energy, with every
integrability discharged by the existing variable-coefficient IBP theorem. -/
theorem integration_energy {ι : Type*} [Fintype ι]
    {Ω : Set D} (hΩ : IsOpen Ω) (G : D → ι → ι → ℝ)
    (hG : ∀ i j, ContDiffOn ℝ 1 (fun x => G x i j) Ω) (e : ι → D)
    (v w : D → F) (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w)
    (hvc : HasCompactSupport v) (hvΩ : tsupport v ⊆ Ω) :
    Integrable (fun x => ⟪v x,divergence G e w x⟫_ℝ) volume ∧
    Integrable (fun x => ∑ i, ∑ j, G x i j * ⟪fderiv ℝ v x (e i),fderiv ℝ w x (e j)⟫_ℝ) volume ∧
    (∫ x, ⟪v x,divergence G e w x⟫_ℝ) =
      -(∫ x, ∑ i, ∑ j, G x i j * ⟪fderiv ℝ v x (e i),fderiv ℝ w x (e j)⟫_ℝ) := by
  have hb := principal_integration_by_parts hΩ G hG e v w hv hw hvc hvΩ
  have he (x : D) : ⟪v x,divergence G e w x⟫_ℝ =
      ⟪v x,principal G e w x⟫_ℝ +
        ∑ i, ∑ j, fderiv ℝ (fun y => G y i j) x (e i) * ⟪v x,fderiv ℝ w x (e j)⟫_ℝ := by
    by_cases hx : x ∈ Ω
    · rw [divergence_eq G e (fun i j =>
        ((hG i j x hx).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)) hw.contDiffAt]
      simp only [inner_add_right,correction,inner_sum,real_inner_smul_right]
    · have hvx : v x = 0 := ((notMem_tsupport_iff_eventuallyEq).mp (fun h => hx (hvΩ h))).eq_of_nhds
      simp only [hvx,inner_zero_left,mul_zero,Finset.sum_const_zero,add_zero]
  have hfun := funext he
  refine ⟨?_,hb.2.1,?_⟩
  · rw [hfun]
    exact hb.1.add hb.2.2.1
  · rw [hfun,integral_add hb.1 hb.2.2.1,hb.2.2.2]
    ring

/-- The symmetric variable divergence operator is formally self-adjoint
on genuine compactly supported C2 functions in the coefficient neighborhood. -/
theorem formal_self_adjoint {ι : Type*} [Fintype ι]
    {Ω : Set D} (hΩ : IsOpen Ω) (G : D → ι → ι → ℝ)
    (hG : ∀ i j, ContDiffOn ℝ 1 (fun x => G x i j) Ω)
    (hGs : ∀ x i j, G x i j = G x j i) (e : ι → D)
    (v w : D → F) (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w)
    (hvc : HasCompactSupport v) (hwc : HasCompactSupport w)
    (hvΩ : tsupport v ⊆ Ω) (hwΩ : tsupport w ⊆ Ω) :
    (∫ x, ⟪v x,divergence G e w x⟫_ℝ) = ∫ x, ⟪divergence G e v x,w x⟫_ℝ := by
  have h1 := (integration_energy hΩ G hG e v w hv hw hvc hvΩ).2.2
  have h2 := (integration_energy hΩ G hG e w v hw hv hwc hwΩ).2.2
  have he (x : D) :
      (∑ i, ∑ j, G x i j * ⟪fderiv ℝ v x (e i),fderiv ℝ w x (e j)⟫_ℝ) =
        ∑ i, ∑ j, G x i j * ⟪fderiv ℝ w x (e i),fderiv ℝ v x (e j)⟫_ℝ := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hGs x j i,real_inner_comm]
  rw [h1,funext he,← h2]
  congr 1
  funext x
  exact real_inner_comm _ _
end Integral
end IndexTheory.Index.DivergencePrincipal
#lint- only unusedArguments simpNF synTaut
