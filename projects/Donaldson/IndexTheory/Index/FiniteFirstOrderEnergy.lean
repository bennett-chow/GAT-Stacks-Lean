import IndexTheory.Index.VariablePrincipalIntegration
import IndexTheory.Index.FiniteFirstOrderComposition
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace IndexTheory.Index.FiniteFirstOrderEnergy
open Set Filter MeasureTheory VariablePrincipalIntegration FiniteFirstOrderComposition
open scoped ContDiff Topology BigOperators InnerProductSpace RealInnerProductSpace
variable {d : ℕ} {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
local notation "X" => EuclideanSpace ℝ (Fin d)

/-- Compact support produces the cross-derivative integrability needed for
Euclidean integration by parts. -/
theorem integrable_inner_derivatives (v w : X → E)
    (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w)
    (hvc : HasCompactSupport v) (ei ej : X) :
    Integrable (fun x => ⟪fderiv ℝ v x ei,fderiv ℝ w x ej⟫_ℝ) volume := by
  simpa only [one_mul] using
    (entry_integration_by_parts isOpen_univ (fun _ : X => (1:ℝ)) contDiffOn_const
      v w hv hw hvc (subset_univ _) ei ej).2.1

/-- Integration by parts and the actual C2 Hessian symmetry exchange derivative
directions in an integrated cross term. This is an integral identity, not a
pointwise estimate of a derivative matrix by its symbol. -/
theorem integral_derivative_exchange (v w : X → E)
    (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w)
    (hvc : HasCompactSupport v) (ei ej : X) :
    (∫ x, ⟪fderiv ℝ v x ei,fderiv ℝ w x ej⟫_ℝ) =
      ∫ x, ⟪fderiv ℝ v x ej,fderiv ℝ w x ei⟫_ℝ := by
  have hi := (entry_integration_by_parts isOpen_univ (fun _ : X => (1:ℝ)) contDiffOn_const
    v w hv hw hvc (subset_univ _) ei ej).2.2.2
  have hj := (entry_integration_by_parts isOpen_univ (fun _ : X => (1:ℝ)) contDiffOn_const
    v w hv hw hvc (subset_univ _) ej ei).2.2.2
  simp only [one_mul,fderiv_const_apply,zero_apply,zero_mul,integral_zero,sub_zero] at hi hj
  have hs (x : X) : fderiv ℝ (fun y => fderiv ℝ w y ej) x ei =
      fderiv ℝ (fun y => fderiv ℝ w y ei) x ej :=
    directional_second_comm hw.contDiffAt ej ei
  simp_rw [hs] at hi
  linarith

/-- The preceding integral exchange applies to the true derivatives after any
fixed continuous linear coefficient maps. -/
theorem integral_linear_derivative_exchange (A B : E →L[ℝ] F) (u : X → E)
    (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u) (ei ej : X) :
    (∫ x, ⟪A (fderiv ℝ u x ei),B (fderiv ℝ u x ej)⟫_ℝ) =
      ∫ x, ⟪B (fderiv ℝ u x ei),A (fderiv ℝ u x ej)⟫_ℝ := by
  have hA : ContDiff ℝ 2 (fun x => A (u x)) := A.contDiff.comp hu
  have hB : ContDiff ℝ 2 (fun x => B (u x)) := B.contDiff.comp hu
  have hc : HasCompactSupport (fun x => A (u x)) := huc.comp_left (map_zero A)
  have h := integral_derivative_exchange _ _ hA hB hc ei ej
  have he (L : E →L[ℝ] F) (x v : X) :
      fderiv ℝ (fun y => L (u y)) x v = L (fderiv ℝ u x v) := by
    rw [fderiv_fun_comp x L.differentiableAt (hu.differentiable (by norm_num) x),L.fderiv]
    rfl
  simp only [he] at h
  exact h.trans (integral_congr_ae (Filter.Eventually.of_forall (fun _ => real_inner_comm _ _)))

/-- Cross terms after fixed continuous linear coefficient maps are integrable. -/
theorem integrable_linear_inner_derivatives (A B : E →L[ℝ] F) (u : X → E)
    (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u) (ei ej : X) :
    Integrable (fun x => ⟪A (fderiv ℝ u x ei),B (fderiv ℝ u x ej)⟫_ℝ) volume := by
  have h := integrable_inner_derivatives (fun x => A (u x)) (fun x => B (u x))
    (A.contDiff.comp hu) (B.contDiff.comp hu) (huc.comp_left (map_zero A)) ei ej
  have he (L : E →L[ℝ] F) (x v : X) :
      fderiv ℝ (fun y => L (u y)) x v = L (fderiv ℝ u x v) := by
    rw [fderiv_fun_comp x L.differentiableAt (hu.differentiable (by norm_num) x),L.fderiv]
    rfl
  simpa only [he] using h

/-- A finite constant-coefficient symbol satisfying the polarized norm identity
has the exact integrated first-derivative energy identity. Both output norms
are retained separately; no Hilbert norm is imposed on their product. -/
theorem paired_operator_energy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → E →L[ℝ] F) (B : ι → E →L[ℝ] G) (e : ι → X)
    (hAB : ∀ i j v w,
      ⟪A i v,A j w⟫_ℝ + ⟪A j v,A i w⟫_ℝ +
        2*(⟪B i v,B j w⟫_ℝ + ⟪B j v,B i w⟫_ℝ) =
        if i=j then 2*⟪v,w⟫_ℝ else 0)
    (u : X → E) (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u) :
    (∫ x, ‖∑ i, A i (fderiv ℝ u x (e i))‖^2 +
      2*‖∑ i, B i (fderiv ℝ u x (e i))‖^2) =
      ∫ x, ∑ i, ‖fderiv ℝ u x (e i)‖^2 := by
  let P := fun i j x => ⟪A i (fderiv ℝ u x (e i)),A j (fderiv ℝ u x (e j))⟫_ℝ +
    2*⟪B i (fderiv ℝ u x (e i)),B j (fderiv ℝ u x (e j))⟫_ℝ
  let Q := fun i j x => ⟪A j (fderiv ℝ u x (e i)),A i (fderiv ℝ u x (e j))⟫_ℝ +
    2*⟪B j (fderiv ℝ u x (e i)),B i (fderiv ℝ u x (e j))⟫_ℝ
  have hP (i j : ι) : Integrable (P i j) volume :=
    (integrable_linear_inner_derivatives (A i) (A j) u hu huc (e i) (e j)).add
      ((integrable_linear_inner_derivatives (B i) (B j) u hu huc (e i) (e j)).const_mul 2)
  have hQ (i j : ι) : Integrable (Q i j) volume :=
    (integrable_linear_inner_derivatives (A j) (A i) u hu huc (e i) (e j)).add
      ((integrable_linear_inner_derivatives (B j) (B i) u hu huc (e i) (e j)).const_mul 2)
  have hex (i j : ι) : (∫ x, P i j x) = ∫ x, Q i j x := by
    dsimp only [P,Q]
    rw [integral_add
      (integrable_linear_inner_derivatives (A i) (A j) u hu huc (e i) (e j))
      ((integrable_linear_inner_derivatives (B i) (B j) u hu huc (e i) (e j)).const_mul 2),
      integral_add
      (integrable_linear_inner_derivatives (A j) (A i) u hu huc (e i) (e j))
      ((integrable_linear_inner_derivatives (B j) (B i) u hu huc (e i) (e j)).const_mul 2),
      integral_const_mul,integral_const_mul,
      integral_linear_derivative_exchange (A i) (A j) u hu huc (e i) (e j),
      integral_linear_derivative_exchange (B i) (B j) u hu huc (e i) (e j)]
  have hp (i j : ι) : (∫ x, P i j x) =
      if i=j then (∫ x, ‖fderiv ℝ u x (e i)‖^2) else 0 := by
    have he : (fun x => P i j x + Q i j x) =
        fun x => if i=j then 2*⟪fderiv ℝ u x (e i),fderiv ℝ u x (e j)⟫_ℝ else 0 := by
      funext x
      dsimp only [P,Q]
      convert hAB i j (fderiv ℝ u x (e i)) (fderiv ℝ u x (e j)) using 1
      ring
    have hi := congrArg (fun f : X → ℝ => ∫ x, f x) he
    rw [integral_add (hP i j) (hQ i j),← hex i j] at hi
    by_cases hij : i=j
    · subst j
      simp only [ite_true,real_inner_self_eq_norm_sq,integral_const_mul] at hi ⊢
      linarith
    · simp only [hij,ite_false,integral_zero] at hi ⊢
      linarith
  have hpoint : (fun x => ‖∑ i, A i (fderiv ℝ u x (e i))‖^2 +
      2*‖∑ i, B i (fderiv ℝ u x (e i))‖^2) = fun x => ∑ i, ∑ j, P i j x := by
    funext x
    simp only [← real_inner_self_eq_norm_sq,inner_sum,sum_inner,P,
      Finset.sum_add_distrib,Finset.mul_sum]
    congr 1 <;> apply Finset.sum_comm
  rw [hpoint,integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hP i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hP _ j),hp]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  symm
  apply integral_finsetSum
  intro i _
  simpa only [real_inner_self_eq_norm_sq] using integrable_inner_derivatives u u hu hu huc (e i) (e i)

end IndexTheory.Index.FiniteFirstOrderEnergy
#lint- only unusedArguments simpNF synTaut
