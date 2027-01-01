import IndexTheory.Index.VariablePrincipalIntegration
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.CorrectedTransport
open Filter Set MeasureTheory
open scoped Topology ContDiff BigOperators InnerProductSpace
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

/-- Genuine first-order variable scalar IBP with compact test support.
The coefficient derivative is part of the conclusion, never discarded. -/
theorem first_integration_by_parts
    {Ω : Set E} (hΩ : IsOpen Ω) (a : E → ℝ) (ha : ContDiffOn ℝ 1 a Ω)
    (v w : E → F) (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w)
    (hvc : HasCompactSupport v) (hvΩ : tsupport v ⊆ Ω) (ei : E) :
    Integrable (fun x => a x * ⟪v x,fderiv ℝ w x ei⟫_ℝ) volume ∧
    Integrable (fun x => a x * ⟪fderiv ℝ v x ei,w x⟫_ℝ) volume ∧
    Integrable (fun x => fderiv ℝ a x ei * ⟪v x,w x⟫_ℝ) volume ∧
    (∫ x, a x * ⟪v x,fderiv ℝ w x ei⟫_ℝ) =
      -(∫ x, a x * ⟪fderiv ℝ v x ei,w x⟫_ℝ) -
        ∫ x, fderiv ℝ a x ei * ⟪v x,w x⟫_ℝ := by
  have hv1 := hv.of_le (by norm_num : (1:ℕ∞ω) ≤ 2)
  have hf := supported_smul_C1 hΩ ha hv1 hvΩ
  have hfc : HasCompactSupport (fun x => a x • v x) := hvc.smul_left
  have hdv : ContDiff ℝ 1 (fun x => fderiv ℝ v x ei) :=
    (hv.contDiff_fderiv_apply (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
  have hdf : Continuous (fun x => fderiv ℝ (fun y => a y • v y) x ei) :=
    (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdw : Continuous (fun x => fderiv ℝ w x ei) :=
    (hw.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have h0 := integral_inner hf.continuous hdw hfc
  have h1 := integral_inner hdf hw.continuous (hfc.fderiv_apply ℝ ei)
  have h2 := integral_inner hf.continuous hw.continuous hfc
  have hp := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := innerSL ℝ) (v := ei) h1 h0 h2
    (fun x _ => hf.differentiable (by norm_num) x)
    (fun x _ => hw.differentiable (by norm_num) x)
  have hlead := integral_inner
    (supported_smul_C1 hΩ ha hdv ((tsupport_fderiv_apply_subset ℝ ei).trans hvΩ)).continuous
    hw.continuous ((hvc.fderiv_apply ℝ ei).smul_left (f := a))
  have heq (x : E) :
      ⟪fderiv ℝ (fun y => a y • v y) x ei,w x⟫_ℝ =
        a x * ⟪fderiv ℝ v x ei,w x⟫_ℝ + fderiv ℝ a x ei * ⟪v x,w x⟫_ℝ := by
    rw [supported_smul_derivative hΩ ha hv1 hvΩ]
    simp only [inner_add_left,real_inner_smul_left]
  have hlead' : Integrable (fun x => a x * ⟪fderiv ℝ v x ei,w x⟫_ℝ) volume := by
    simpa only [real_inner_smul_left] using hlead
  have hcoeff : Integrable (fun x => fderiv ℝ a x ei * ⟪v x,w x⟫_ℝ) volume := by
    convert h1.sub hlead' using 1
    ext x
    simp only [Pi.sub_apply]
    rw [heq]
    ring
  refine ⟨?_,hlead',hcoeff,?_⟩
  · simpa only [real_inner_smul_left] using h0
  · change (∫ x, ⟪a x • v x,fderiv ℝ w x ei⟫_ℝ) =
      -(∫ x, ⟪fderiv ℝ (fun y => a y • v y) x ei,w x⟫_ℝ) at hp
    simp only [real_inner_smul_left] at hp
    rw [show (fun x => ⟪fderiv ℝ (fun y => a y • v y) x ei,w x⟫_ℝ) =
      (fun x => a x * ⟪fderiv ℝ v x ei,w x⟫_ℝ + fderiv ℝ a x ei * ⟪v x,w x⟫_ℝ) from funext heq,
      integral_add hlead' hcoeff] at hp
    exact hp.trans (by ring)

variable {ι : Type*} [Fintype ι]

def fieldDivergence (q : ι → E → ℝ) (e : ι → E) (x : E) : ℝ :=
  ∑ i, fderiv ℝ (q i) x (e i)

def transport (q : ι → E → ℝ) (e : ι → E) (w : E → F) (x : E) : F :=
  (2 : ℝ) • (∑ i, q i x • fderiv ℝ w x (e i)) + fieldDivergence q e x • w x

/-- The divergence correction makes 2X + div q formally skew-adjoint on
literal Euclidean volume. No constant-coefficient simplification is used. -/
theorem formal_skew_adjoint
    {Ω : Set E} (hΩ : IsOpen Ω) (q : ι → E → ℝ)
    (hq : ∀ i, ContDiffOn ℝ 1 (q i) Ω) (e : ι → E)
    (v w : E → F) (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w)
    (hvc : HasCompactSupport v) (hvΩ : tsupport v ⊆ Ω) :
    Integrable (fun x => ⟪v x,transport q e w x⟫_ℝ) volume ∧
    Integrable (fun x => ⟪transport q e v x,w x⟫_ℝ) volume ∧
    (∫ x, ⟪v x,transport q e w x⟫_ℝ) = -(∫ x, ⟪transport q e v x,w x⟫_ℝ) := by
  have hh := fun i => first_integration_by_parts hΩ (q i) (hq i) v w hv hw hvc hvΩ (e i)
  have h0 := integrable_finsetSum Finset.univ (fun i _ => (hh i).1)
  have h1 := integrable_finsetSum Finset.univ (fun i _ => (hh i).2.1)
  have h2 := integrable_finsetSum Finset.univ (fun i _ => (hh i).2.2.1)
  have hp : (∫ x, ∑ i, q i x * ⟪v x,fderiv ℝ w x (e i)⟫_ℝ) =
      -(∫ x, ∑ i, q i x * ⟪fderiv ℝ v x (e i),w x⟫_ℝ) -
        ∫ x, ∑ i, fderiv ℝ (q i) x (e i) * ⟪v x,w x⟫_ℝ := by
    rw [integral_finsetSum _ (fun i _ => (hh i).1),
      integral_finsetSum _ (fun i _ => (hh i).2.1),
      integral_finsetSum _ (fun i _ => (hh i).2.2.1)]
    simp_rw [(hh _).2.2.2]
    simp only [Finset.sum_sub_distrib,Finset.sum_neg_distrib]
  have hl (x : E) : ⟪v x,transport q e w x⟫_ℝ =
      2 * (∑ i, q i x * ⟪v x,fderiv ℝ w x (e i)⟫_ℝ) +
        ∑ i, fderiv ℝ (q i) x (e i) * ⟪v x,w x⟫_ℝ := by
    simp only [transport,fieldDivergence,inner_add_right,inner_sum,real_inner_smul_right,Finset.sum_mul]
  have hr (x : E) : ⟪transport q e v x,w x⟫_ℝ =
      2 * (∑ i, q i x * ⟪fderiv ℝ v x (e i),w x⟫_ℝ) +
        ∑ i, fderiv ℝ (q i) x (e i) * ⟪v x,w x⟫_ℝ := by
    simp only [transport,fieldDivergence,inner_add_left,sum_inner,real_inner_smul_left,Finset.sum_mul]
  refine ⟨?_,?_,?_⟩
  · rw [funext hl]
    exact (h0.const_mul 2).add h2
  · rw [funext hr]
    exact (h1.const_mul 2).add h2
  · rw [funext hl,funext hr,integral_add (h0.const_mul 2) h2,integral_add (h1.const_mul 2) h2,
      integral_const_mul,integral_const_mul,hp]
    ring

end IndexTheory.Index.CorrectedTransport
#lint- only unusedArguments simpNF synTaut
