import IndexTheory.Index.WeightedDivergenceEnergy
import IndexTheory.Index.FirstOrderSmoothCommutator
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.VariableRellichIdentity
open Filter Set MeasureTheory DivergencePrincipal CorrectedTransport WeightedDivergenceEnergy
open scoped Topology ContDiff BigOperators InnerProductSpace
variable {d : ℕ} {F ι : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype ι]
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem partial_smooth {f : E → F} {x : E} (hf : ContDiffAt ℝ ∞ f x) (v : E) :
    ContDiffAt ℝ ∞ (fun y => fderiv ℝ f y v) x :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

private theorem partial_global {f : E → F} (hf : ContDiff ℝ ∞ f) (v : E) :
    ContDiff ℝ ∞ (fun y => fderiv ℝ f y v) := by
  rw [contDiff_iff_contDiffAt]
  exact fun x => partial_smooth (hf.contDiffAt) v

private theorem coeff_inner_integrable {Ω : Set E}
    (a : E → ℝ) (ha : ∀ x ∈ Ω, ContDiffAt ℝ ∞ a x)
    (u v : E → F) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (huc : HasCompactSupport u) (huΩ : tsupport u ⊆ Ω) :
    Integrable (fun x => a x * ⟪u x,v x⟫_ℝ) volume := by
  have hc : HasCompactSupport (fun x => a x * ⟪u x,v x⟫_ℝ) := by
    apply huc.mono
    intro x hx hux
    apply hx
    change a x * ⟪u x,v x⟫_ℝ = 0
    simp only [hux,inner_zero_left,mul_zero]
  apply Continuous.integrable_of_hasCompactSupport _ hc
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ tsupport u
  · exact ((ha x (huΩ hx)).mul (hu.contDiffAt.inner ℝ hv.contDiffAt)).continuousAt
  · have he : (fun y => a y * ⟪u y,v y⟫_ℝ) =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
      filter_upwards [(notMem_tsupport_iff_eventuallyEq).mp hx] with y hy
      simp only [hy,Pi.zero_apply,inner_zero_left,mul_zero]
    exact continuousAt_const.congr_of_eventuallyEq he

/-- The derivative of corrected transport retains the derivative of its
actual divergence coefficient, and the literal ordered second derivative. -/
theorem derivative_transport (q : ι → E → ℝ) (e : ι → E)
    {w : E → F} {x : E} (hq : ∀ i, ContDiffAt ℝ ∞ (q i) x)
    (hw : ContDiffAt ℝ ∞ w x) (v : E) :
    fderiv ℝ (transport q e w) x v =
      (2:ℝ) • (∑ k, (q k x • fderiv ℝ (fun y => fderiv ℝ w y (e k)) x v +
        fderiv ℝ (q k) x v • fderiv ℝ w x (e k))) +
      (fieldDivergence q e x • fderiv ℝ w x v +
        fderiv ℝ (fieldDivergence q e) x v • w x) := by
  have hterm (k : ι) : DifferentiableAt ℝ (fun y => q k y • fderiv ℝ w y (e k)) x :=
    (hq k).differentiableAt (by simp) |>.fun_smul ((partial_smooth hw (e k)).differentiableAt (by simp))
  have hsum : DifferentiableAt ℝ (fun y => ∑ k, q k y • fderiv ℝ w y (e k)) x :=
    DifferentiableAt.fun_sum (fun k _ => hterm k)
  have hd : ContDiffAt ℝ ∞ (fieldDivergence q e) x := by
    apply ContDiffAt.sum
    intro k _
    exact partial_smooth (hq k) (e k)
  have hfirst : DifferentiableAt ℝ (fun y => (2:ℝ) • (∑ k, q k y • fderiv ℝ w y (e k))) x := hsum.const_smul (2:ℝ)
  change fderiv ℝ (fun y => (2:ℝ) • (∑ k, q k y • fderiv ℝ w y (e k)) + fieldDivergence q e y • w y) x v = _
  rw [fderiv_fun_add hfirst
    (hd.differentiableAt (by simp) |>.fun_smul (hw.differentiableAt (by simp))),
    fderiv_fun_smul (differentiableAt_const (2:ℝ)) hsum,fderiv_fun_sum (u := Finset.univ) (fun k _ => hterm k)]
  simp_rw [fderiv_fun_smul ((hq _).differentiableAt (by simp))
    ((partial_smooth hw _).differentiableAt (by simp))]
  rw [fderiv_fun_smul (hd.differentiableAt (by simp)) (hw.differentiableAt (by simp))]
  simp only [add_apply,smul_apply,sum_apply,ContinuousLinearMap.smulRight_apply,
    fderiv_const_apply,zero_apply,zero_smul,add_zero]

/-- A single compact-support symmetric energy flux integration. No
commutation of weak jets is used: all test derivatives are genuinely smooth. -/
theorem symmetric_flux {Ω : Set E} (hΩ : IsOpen Ω)
    (G : E → ι → ι → ℝ) (q : ι → E → ℝ) (e : ι → E)
    (hG : ∀ x ∈ Ω, ∀ i j, ContDiffAt ℝ ∞ (fun y => G y i j) x)
    (hGs : ∀ x i j, G x i j = G x j i)
    (hq : ∀ x ∈ Ω, ∀ k, ContDiffAt ℝ ∞ (q k) x)
    (w : E → F) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hwΩ : tsupport w ⊆ Ω) :
    2 * (∑ i, ∑ j, ∑ k, ∫ x, (G x i j * q k x) *
      ⟪fderiv ℝ w x (e i),fderiv ℝ (fun y => fderiv ℝ w y (e j)) x (e k)⟫_ℝ) =
      -(∑ i, ∑ j, ∑ k, ∫ x, fderiv ℝ (fun y => G y i j * q k y) x (e k) *
        ⟪fderiv ℝ w x (e i),fderiv ℝ w x (e j)⟫_ℝ) := by
  let I := fun i j k => ∫ x, (G x i j * q k x) *
    ⟪fderiv ℝ w x (e i),fderiv ℝ (fun y => fderiv ℝ w y (e j)) x (e k)⟫_ℝ
  let J := fun i j k => ∫ x, (G x i j * q k x) *
    ⟪fderiv ℝ (fun y => fderiv ℝ w y (e i)) x (e k),fderiv ℝ w x (e j)⟫_ℝ
  let K := fun i j k => ∫ x, fderiv ℝ (fun y => G y i j * q k y) x (e k) *
    ⟪fderiv ℝ w x (e i),fderiv ℝ w x (e j)⟫_ℝ
  have he (i j k : ι) : I i j k = -J i j k - K i j k := by
    exact (first_integration_by_parts hΩ (fun x => G x i j * q k x)
      (fun x hx => (((hG x hx i j).mul (hq x hx k)).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).contDiffWithinAt)
      (fun x => fderiv ℝ w x (e i)) (fun x => fderiv ℝ w x (e j))
      ((partial_global hw (e i)).of_le (by simp)) ((partial_global hw (e j)).of_le (by simp))
      (hwc.fderiv_apply ℝ (e i)) ((tsupport_fderiv_apply_subset ℝ (e i)).trans hwΩ) (e k)).2.2.2
  have hswap : (∑ i, ∑ j, ∑ k, J i j k) = ∑ i, ∑ j, ∑ k, I i j k := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by dsimp only [I,J]; rw [hGs x j i,real_inner_comm])
  have hsum : (∑ i, ∑ j, ∑ k, I i j k) = -(∑ i, ∑ j, ∑ k, J i j k) - (∑ i, ∑ j, ∑ k, K i j k) := by
    simp_rw [he]
    simp only [Finset.sum_sub_distrib,Finset.sum_neg_distrib]
  rw [hswap] at hsum
  change 2 * (∑ i, ∑ j, ∑ k, I i j k) = -(∑ i, ∑ j, ∑ k, K i j k)
  linarith

/-- Fully expanded principal cross term in compact-test energy form. The
last term retains D(div q), so substitution q=G grad phi uses only two
coefficient derivatives here, with no flat-coefficient replacement. -/
theorem principal_transport_cross {Ω : Set E} (hΩ : IsOpen Ω)
    (G : E → ι → ι → ℝ) (q : ι → E → ℝ) (e : ι → E)
    (hG : ∀ x ∈ Ω, ∀ i j, ContDiffAt ℝ ∞ (fun y => G y i j) x)
    (hGs : ∀ x i j, G x i j = G x j i)
    (hq : ∀ x ∈ Ω, ∀ k, ContDiffAt ℝ ∞ (q k) x)
    (w : E → F) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hwΩ : tsupport w ⊆ Ω) :
    2 * (∫ x, ⟪divergence G e w x,transport q e w x⟫_ℝ) =
      2 * (∑ i, ∑ j, ∑ k, ∫ x, q k x * fderiv ℝ (fun y => G y i j) x (e k) *
        ⟪fderiv ℝ w x (e i),fderiv ℝ w x (e j)⟫_ℝ) -
      4 * (∑ i, ∑ j, ∑ k, ∫ x, G x i j * fderiv ℝ (q k) x (e j) *
        ⟪fderiv ℝ w x (e i),fderiv ℝ w x (e k)⟫_ℝ) -
      2 * (∑ i, ∑ j, ∫ x, G x i j * fderiv ℝ (fieldDivergence q e) x (e j) *
        ⟪fderiv ℝ w x (e i),w x⟫_ℝ) := by
  let u := fun i x => fderiv ℝ w x (e i)
  let I := fun i j k x => (G x i j * q k x) * ⟪u i x,fderiv ℝ (u j) x (e k)⟫_ℝ
  let H := fun i j k x => (G x i j * fderiv ℝ (q k) x (e j)) * ⟪u i x,u k x⟫_ℝ
  let L := fun i j x => (G x i j * fderiv ℝ (fieldDivergence q e) x (e j)) * ⟪u i x,w x⟫_ℝ
  let D := fun i j x => (G x i j * fieldDivergence q e x) * ⟪u i x,u j x⟫_ℝ
  let J := fun i j k x => (q k x * fderiv ℝ (fun y => G y i j) x (e k)) * ⟪u i x,u j x⟫_ℝ
  let Q := fun i j k x => (G x i j * fderiv ℝ (q k) x (e k)) * ⟪u i x,u j x⟫_ℝ
  have hu (i : ι) : ContDiff ℝ ∞ (u i) := partial_global hw (e i)
  have huc (i : ι) : HasCompactSupport (u i) := hwc.fderiv_apply ℝ (e i)
  have huΩ (i : ι) : tsupport (u i) ⊆ Ω := (tsupport_fderiv_apply_subset ℝ (e i)).trans hwΩ
  have hd : ∀ x ∈ Ω, ContDiffAt ℝ ∞ (fieldDivergence q e) x := by
    intro x hx
    apply ContDiffAt.sum
    intro k _
    exact partial_smooth (hq x hx k) (e k)
  have hI (i j k : ι) : Integrable (I i j k) volume :=
    coeff_inner_integrable _ (fun x hx => (hG x hx i j).mul (hq x hx k))
      (u i) _ (hu i) (partial_global (hu j) (e k)) (huc i) (huΩ i)
  have hH (i j k : ι) : Integrable (H i j k) volume :=
    coeff_inner_integrable _ (fun x hx => (hG x hx i j).mul (partial_smooth (hq x hx k) (e j)))
      (u i) (u k) (hu i) (hu k) (huc i) (huΩ i)
  have hL (i j : ι) : Integrable (L i j) volume :=
    coeff_inner_integrable _ (fun x hx => (hG x hx i j).mul (partial_smooth (hd x hx) (e j)))
      (u i) w (hu i) hw (huc i) (huΩ i)
  have hD (i j : ι) : Integrable (D i j) volume :=
    coeff_inner_integrable _ (fun x hx => (hG x hx i j).mul (hd x hx))
      (u i) (u j) (hu i) (hu j) (huc i) (huΩ i)
  have hJ (i j k : ι) : Integrable (J i j k) volume :=
    coeff_inner_integrable _ (fun x hx => (hq x hx k).mul (partial_smooth (hG x hx i j) (e k)))
      (u i) (u j) (hu i) (hu j) (huc i) (huΩ i)
  have hQ (i j k : ι) : Integrable (Q i j k) volume :=
    coeff_inner_integrable _ (fun x hx => (hG x hx i j).mul (partial_smooth (hq x hx k) (e k)))
      (u i) (u j) (hu i) (hu j) (huc i) (huΩ i)
  have hp (i j : ι) (x : E) : G x i j * ⟪u i x,fderiv ℝ (transport q e w) x (e j)⟫_ℝ =
      2 * (∑ k, I i j k x) + 2 * (∑ k, H i j k x) + L i j x + D i j x := by
    by_cases hx : x ∈ Ω
    · rw [derivative_transport q e (hq x hx) hw.contDiffAt (e j)]
      simp only [inner_add_right,inner_sum,real_inner_smul_right,Finset.sum_add_distrib]
      simp_rw [FirstOrderSmoothCommutator.mixed_partial_commute hw.contDiffAt _ (e j)]
      dsimp only [I,H,L,D,u]
      simp only [Finset.mul_sum]
      ring_nf
      simp only [Finset.mul_sum,Finset.sum_mul]
      ring_nf
    · have hn : x ∉ tsupport w := fun h => hx (hwΩ h)
      have huz (i : ι) : u i x = 0 := by dsimp only [u]; rw [fderiv_of_notMem_tsupport ℝ hn,zero_apply]
      simp only [I,H,L,D,huz,inner_zero_left,mul_zero,Finset.sum_const_zero,add_zero]
  have hi (i j : ι) :
      (∫ x, G x i j * ⟪u i x,fderiv ℝ (transport q e w) x (e j)⟫_ℝ) =
        2 * (∑ k, ∫ x, I i j k x) + 2 * (∑ k, ∫ x, H i j k x) +
          (∫ x, L i j x) + (∫ x, D i j x) := by
    rw [funext (hp i j)]
    have hIs := integrable_finsetSum Finset.univ (fun k _ => hI i j k)
    have hHs := integrable_finsetSum Finset.univ (fun k _ => hH i j k)
    have hIH : Integrable (fun x => 2 * (∑ k, I i j k x) + 2 * (∑ k, H i j k x)) volume :=
      (hIs.const_mul 2).add (hHs.const_mul 2)
    have hIHL : Integrable (fun x => 2 * (∑ k, I i j k x) + 2 * (∑ k, H i j k x) + L i j x) volume :=
      hIH.add (hL i j)
    rw [integral_add hIHL (hD i j),
      integral_add hIH (hL i j),
      integral_add (hIs.const_mul 2) (hHs.const_mul 2),integral_const_mul,integral_const_mul,
      integral_finsetSum _ (fun k _ => hI i j k),integral_finsetSum _ (fun k _ => hH i j k)]
  have hAw := transport_smooth q e hq w hw hwΩ
  have hAwΩ := (transport_support q e w).trans hwΩ
  have hAwc : HasCompactSupport (transport q e w) :=
    hwc.of_isClosed_subset (isClosed_tsupport _) (transport_support q e w)
  have hGC : ∀ i j, ContDiffOn ℝ 1 (fun y => G y i j) Ω :=
    fun i j x hx => ((hG x hx i j).of_le (by simp)).contDiffWithinAt
  have hb := (integration_energy hΩ G hGC e w (transport q e w)
    (hw.of_le (by simp)) (hAw.of_le (by simp)) hwc hwΩ).2.2
  have hs := formal_self_adjoint hΩ G hGC hGs e w (transport q e w)
    (hw.of_le (by simp)) (hAw.of_le (by simp)) hwc hAwc hwΩ hAwΩ
  rw [hs] at hb
  have hentry (i j : ι) : Integrable (fun x => G x i j *
      ⟪u i x,fderiv ℝ (transport q e w) x (e j)⟫_ℝ) volume :=
    coeff_inner_integrable _ (fun x hx => hG x hx i j) (u i) _
      (hu i) (partial_global hAw (e j)) (huc i) (huΩ i)
  change (∫ x, ⟪divergence G e w x,transport q e w x⟫_ℝ) =
    -(∫ x, ∑ i, ∑ j, G x i j * ⟪u i x,fderiv ℝ (transport q e w) x (e j)⟫_ℝ) at hb
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hentry i j))] at hb
  simp_rw [integral_finsetSum _ (fun j _ => hentry _ j),hi] at hb
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hb
  have hf := symmetric_flux hΩ G q e hG hGs hq w hw hwc hwΩ
  have hprod (i j k : ι) (x : E) :
      fderiv ℝ (fun y => G y i j * q k y) x (e k) * ⟪u i x,u j x⟫_ℝ =
        J i j k x + Q i j k x := by
    by_cases hx : x ∈ Ω
    · rw [fderiv_fun_mul ((hG x hx i j).differentiableAt (by simp)) ((hq x hx k).differentiableAt (by simp))]
      simp only [add_apply,smul_apply,smul_eq_mul,J,Q]
      ring
    · have hn : x ∉ tsupport w := fun h => hx (hwΩ h)
      have huz : u i x = 0 := by dsimp only [u]; rw [fderiv_of_notMem_tsupport ℝ hn,zero_apply]
      simp only [J,Q,huz,inner_zero_left,mul_zero,add_zero]
  change 2 * (∑ i, ∑ j, ∑ k, ∫ x, I i j k x) =
    -(∑ i, ∑ j, ∑ k, ∫ x, fderiv ℝ (fun y => G y i j * q k y) x (e k) * ⟪u i x,u j x⟫_ℝ) at hf
  simp_rw [funext (hprod _ _ _),integral_add (hJ _ _ _) (hQ _ _ _)] at hf
  simp only [Finset.sum_add_distrib] at hf
  have hQD (i j : ι) : (∑ k, ∫ x, Q i j k x) = ∫ x, D i j x := by
    rw [← integral_finsetSum _ (fun k _ => hQ i j k)]
    congr 1
    funext x
    simp only [Q,D,fieldDivergence,Finset.mul_sum,Finset.sum_mul]
  simp_rw [hQD] at hf
  change 2 * (∫ x, ⟪divergence G e w x,transport q e w x⟫_ℝ) =
    2 * (∑ i, ∑ j, ∑ k, ∫ x, J i j k x) -
      4 * (∑ i, ∑ j, ∑ k, ∫ x, H i j k x) - 2 * (∑ i, ∑ j, ∫ x, L i j x)
  linarith
end IndexTheory.Index.VariableRellichIdentity
#lint- only unusedArguments simpNF synTaut
