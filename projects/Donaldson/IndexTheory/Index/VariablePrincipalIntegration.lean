import IndexTheory.Index.ScalarPrincipalCutoff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.VariablePrincipalIntegration
open Filter Set MeasureTheory ScalarPrincipalCutoff
open scoped Topology ContDiff BigOperators InnerProductSpace RealInnerProductSpace
variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem compact_inner_left {f g : E → F} (hf : HasCompactSupport f) :
    HasCompactSupport (fun x => ⟪f x,g x⟫_ℝ) := by
  apply hf.mono
  intro x hx hfx
  apply hx
  change ⟪f x,g x⟫_ℝ = 0
  rw [hfx,inner_zero_left]

private theorem integral_inner {f g : E → F} (hf : Continuous f) (hg : Continuous g)
    (hfc : HasCompactSupport f) : Integrable (fun x => ⟪f x,g x⟫_ℝ) volume :=
  (hf.inner hg).integrable_of_hasCompactSupport (compact_inner_left hfc)

private theorem supported_smul_C1 {a : E → ℝ} {u : E → F} {Ω : Set E}
    (hΩ : IsOpen Ω) (ha : ContDiffOn ℝ 1 a Ω) (hu : ContDiff ℝ 1 u)
    (huΩ : tsupport u ⊆ Ω) : ContDiff ℝ 1 (fun x => a x • u x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport u
  · exact ((ha x (huΩ hx)).contDiffAt (hΩ.mem_nhds (huΩ hx))).smul hu.contDiffAt
  · have he : (fun y => a y • u y) =ᶠ[𝓝 x] fun _ => (0:F) := by
      filter_upwards [(notMem_tsupport_iff_eventuallyEq).mp hx] with y hy
      simp only [hy,Pi.zero_apply,smul_zero]
    exact contDiffAt_const.congr_of_eventuallyEq he

private theorem supported_smul_derivative {a : E → ℝ} {u : E → F} {Ω : Set E}
    (hΩ : IsOpen Ω) (ha : ContDiffOn ℝ 1 a Ω) (hu : ContDiff ℝ 1 u)
    (huΩ : tsupport u ⊆ Ω) (x e : E) :
    fderiv ℝ (fun y => a y • u y) x e =
      a x • fderiv ℝ u x e + fderiv ℝ a x e • u x := by
  by_cases hx : x ∈ Ω
  · rw [fderiv_fun_smul
      (((ha x hx).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num))
      (hu.differentiable (by norm_num) x)]
    rfl
  · have hux : x ∉ tsupport u := fun h => hx (huΩ h)
    have hv : u x = 0 := ((notMem_tsupport_iff_eventuallyEq).mp hux).eq_of_nhds
    have hf : x ∉ tsupport (fun y => a y • u y) :=
      fun h => hux (tsupport_smul_subset_right a u h)
    rw [fderiv_of_notMem_tsupport ℝ hf,fderiv_of_notMem_tsupport ℝ hux,hv]
    simp only [zero_apply,smul_zero,add_zero]

/-- One variable-coefficient integration-by-parts identity over literal
Euclidean volume. Integrability is proved from the compact test support;
coefficient regularity is required only on the genuine open neighborhood. -/
theorem entry_integration_by_parts
    {Ω : Set E} (hΩ : IsOpen Ω) (a : E → ℝ) (ha : ContDiffOn ℝ 1 a Ω)
    (v w : E → F) (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w)
    (hvc : HasCompactSupport v) (hvΩ : tsupport v ⊆ Ω) (ei ej : E) :
    Integrable (fun x => a x * ⟪v x,fderiv ℝ (fun y => fderiv ℝ w y ej) x ei⟫_ℝ) volume ∧
    Integrable (fun x => a x * ⟪fderiv ℝ v x ei,fderiv ℝ w x ej⟫_ℝ) volume ∧
    Integrable (fun x => fderiv ℝ a x ei * ⟪v x,fderiv ℝ w x ej⟫_ℝ) volume ∧
    (∫ x, a x * ⟪v x,fderiv ℝ (fun y => fderiv ℝ w y ej) x ei⟫_ℝ) =
      -(∫ x, a x * ⟪fderiv ℝ v x ei,fderiv ℝ w x ej⟫_ℝ) -
        ∫ x, fderiv ℝ a x ei * ⟪v x,fderiv ℝ w x ej⟫_ℝ := by
  have hv1 := hv.of_le (by norm_num : (1:ℕ∞ω) ≤ 2)
  have hf := supported_smul_C1 hΩ ha hv1 hvΩ
  have hfc : HasCompactSupport (fun x => a x • v x) := hvc.smul_left
  have hdw : ContDiff ℝ 1 (fun x => fderiv ℝ w x ej) :=
    (hw.contDiff_fderiv_apply (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
  have hdv : ContDiff ℝ 1 (fun x => fderiv ℝ v x ei) :=
    (hv.contDiff_fderiv_apply (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
  have hdf : Continuous (fun x => fderiv ℝ (fun y => a y • v y) x ei) :=
    (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hddw : Continuous (fun x => fderiv ℝ (fun y => fderiv ℝ w y ej) x ei) :=
    (hdw.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have h0 := integral_inner hf.continuous hddw hfc
  have h1 := integral_inner hdf hdw.continuous (hfc.fderiv_apply ℝ ei)
  have h2 := integral_inner hf.continuous hdw.continuous hfc
  have hp := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := innerSL ℝ) (v := ei) h1 h0 h2
    (fun x _ => hf.differentiable (by norm_num) x)
    (fun x _ => hdw.differentiable (by norm_num) x)
  have hlead := integral_inner
    (supported_smul_C1 hΩ ha hdv ((tsupport_fderiv_apply_subset ℝ ei).trans hvΩ)).continuous
    hdw.continuous ((hvc.fderiv_apply ℝ ei).smul_left (f := a))
  have heq (x : E) :
      ⟪fderiv ℝ (fun y => a y • v y) x ei,fderiv ℝ w x ej⟫_ℝ =
        a x * ⟪fderiv ℝ v x ei,fderiv ℝ w x ej⟫_ℝ +
          fderiv ℝ a x ei * ⟪v x,fderiv ℝ w x ej⟫_ℝ := by
    rw [supported_smul_derivative hΩ ha hv1 hvΩ]
    simp only [inner_add_left,real_inner_smul_left]
  have hlead' : Integrable (fun x => a x * ⟪fderiv ℝ v x ei,fderiv ℝ w x ej⟫_ℝ) volume := by
    simpa only [real_inner_smul_left] using hlead
  have hcoeff : Integrable (fun x => fderiv ℝ a x ei * ⟪v x,fderiv ℝ w x ej⟫_ℝ) volume := by
    convert h1.sub hlead' using 1
    ext x
    simp only [Pi.sub_apply]
    rw [heq]
    ring
  refine ⟨?_,hlead',hcoeff,?_⟩
  · simpa only [real_inner_smul_left] using h0
  · change (∫ x, ⟪a x • v x,fderiv ℝ (fun y => fderiv ℝ w y ej) x ei⟫_ℝ) =
      -(∫ x, ⟪fderiv ℝ (fun y => a y • v y) x ei,fderiv ℝ w x ej⟫_ℝ) at hp
    simp only [real_inner_smul_left] at hp
    rw [show (fun x => ⟪fderiv ℝ (fun y => a y • v y) x ei,fderiv ℝ w x ej⟫_ℝ) =
      (fun x => a x * ⟪fderiv ℝ v x ei,fderiv ℝ w x ej⟫_ℝ +
          fderiv ℝ a x ei * ⟪v x,fderiv ℝ w x ej⟫_ℝ) from funext heq,
      integral_add hlead' hcoeff] at hp
    exact hp.trans (by ring)

private theorem integral_double_sum {ι : Type*} [Fintype ι] {f : ι → ι → E → ℝ}
    (hf : ∀ i j, Integrable (f i j) volume) :
    (∫ x, ∑ i, ∑ j, f i j x) = ∑ i, ∑ j, ∫ x, f i j x := by
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hf i j))]
  apply Finset.sum_congr rfl
  intro i _
  exact integral_finsetSum _ (fun j _ => hf i j)

/-- Integration by parts for the finite scalar principal operator over the
actual Euclidean volume. The coefficient derivative term is retained. All
integrability obligations are produced, not hypotheses. -/
theorem principal_integration_by_parts {ι : Type*} [Fintype ι]
    {Ω : Set E} (hΩ : IsOpen Ω) (G : E → ι → ι → ℝ)
    (hG : ∀ i j, ContDiffOn ℝ 1 (fun x => G x i j) Ω) (e : ι → E)
    (v w : E → F) (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w)
    (hvc : HasCompactSupport v) (hvΩ : tsupport v ⊆ Ω) :
    Integrable (fun x => ⟪v x,principal G e w x⟫_ℝ) volume ∧
    Integrable (fun x => ∑ i, ∑ j, G x i j * ⟪fderiv ℝ v x (e i),fderiv ℝ w x (e j)⟫_ℝ) volume ∧
    Integrable (fun x => ∑ i, ∑ j, fderiv ℝ (fun y => G y i j) x (e i) *
      ⟪v x,fderiv ℝ w x (e j)⟫_ℝ) volume ∧
    (∫ x, ⟪v x,principal G e w x⟫_ℝ) =
      -(∫ x, ∑ i, ∑ j, G x i j * ⟪fderiv ℝ v x (e i),fderiv ℝ w x (e j)⟫_ℝ) -
      ∫ x, ∑ i, ∑ j, fderiv ℝ (fun y => G y i j) x (e i) * ⟪v x,fderiv ℝ w x (e j)⟫_ℝ := by
  have hh := fun i j => entry_integration_by_parts hΩ (fun x => G x i j) (hG i j)
    v w hv hw hvc hvΩ (e i) (e j)
  have hleft (x : E) : ⟪v x,principal G e w x⟫_ℝ =
      ∑ i, ∑ j, G x i j * ⟪v x,fderiv ℝ (fun y => fderiv ℝ w y (e j)) x (e i)⟫_ℝ := by
    simp only [ScalarPrincipalCutoff.principal,inner_sum,real_inner_smul_right]
  have h0 := integrable_finsetSum Finset.univ
    (fun i _ => integrable_finsetSum Finset.univ (fun j _ => (hh i j).1))
  have h1 := integrable_finsetSum Finset.univ
    (fun i _ => integrable_finsetSum Finset.univ (fun j _ => (hh i j).2.1))
  have h2 := integrable_finsetSum Finset.univ
    (fun i _ => integrable_finsetSum Finset.univ (fun j _ => (hh i j).2.2.1))
  refine ⟨?_,h1,h2,?_⟩
  · simpa only [hleft] using h0
  · simp only [hleft]
    rw [integral_double_sum (fun i j => (hh i j).1),
      integral_double_sum (fun i j => (hh i j).2.1),
      integral_double_sum (fun i j => (hh i j).2.2.1)]
    simp_rw [(hh _ _).2.2.2]
    simp only [Finset.sum_sub_distrib,Finset.sum_neg_distrib]

end IndexTheory.Index.VariablePrincipalIntegration
#lint- only unusedArguments simpNF synTaut
