import IndexTheory.Index.WeightedDivergence
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.WeightedDivergenceEnergy
open Filter Set MeasureTheory ScalarPrincipalCutoff ExponentialPrincipal DivergencePrincipal
  CorrectedTransport WeightedDivergence
open scoped Topology ContDiff BigOperators InnerProductSpace
variable {d : ℕ} {F ι : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype ι]
local notation "E" => EuclideanSpace ℝ (Fin d)

omit [InnerProductSpace ℝ F] in
private theorem support_of_zero_off {f w : E → F}
    (h : ∀ x, x ∉ tsupport w → f x = 0) : tsupport f ⊆ tsupport w := by
  apply closure_minimal _ (isClosed_tsupport w)
  intro x hx
  by_contra hn
  exact hx (h x hn)

private theorem global_smooth {f : E → F} {Ω : Set E}
    (hf : ∀ x ∈ Ω, ContDiffAt ℝ ∞ f x) (hs : tsupport f ⊆ Ω) : ContDiff ℝ ∞ f := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport f
  · exact hf x (hs hx)
  · exact contDiffAt_const.congr_of_eventuallyEq ((notMem_tsupport_iff_eventuallyEq).mp hx)

private theorem partial_smooth {f : E → F} {x : E} (hf : ContDiffAt ℝ ∞ f x) (v : E) :
    ContDiffAt ℝ ∞ (fun y => fderiv ℝ f y v) x :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

/-- Every divergence output keeps the literal support of its input,
without a global regularity assumption on the coefficients. -/
theorem divergence_support (G : E → ι → ι → ℝ) (e : ι → E) (w : E → F) :
    tsupport (divergence G e w) ⊆ tsupport w := by
  apply support_of_zero_off
  intro x hx
  unfold divergence
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  have hn : x ∉ tsupport (fun y => G y i j • fderiv ℝ w y (e j)) := fun h =>
    hx ((tsupport_fderiv_apply_subset ℝ (e j)) (tsupport_smul_subset_right _ _ h))
  rw [fderiv_of_notMem_tsupport ℝ hn,zero_apply]

theorem transport_support (q : ι → E → ℝ) (e : ι → E) (w : E → F) :
    tsupport (transport q e w) ⊆ tsupport w := by
  apply support_of_zero_off
  intro x hx
  have hwx : w x = 0 := ((notMem_tsupport_iff_eventuallyEq).mp hx).eq_of_nhds
  simp only [transport,fderiv_of_notMem_tsupport ℝ hx,zero_apply,hwx,smul_zero,
    Finset.sum_const_zero,add_zero]

theorem symmetricPart_support (G : E → ι → ι → ℝ) (e : ι → E)
    (φ : E → ℝ) (τ : ℝ) (w : E → F) : tsupport (symmetricPart G e φ τ w) ⊆ tsupport w := by
  apply support_of_zero_off
  intro x hx
  have hp : divergence G e w x = 0 :=
    ((notMem_tsupport_iff_eventuallyEq).mp (fun h => hx (divergence_support G e w h))).eq_of_nhds
  have hwx : w x = 0 := ((notMem_tsupport_iff_eventuallyEq).mp hx).eq_of_nhds
  simp only [symmetricPart,hp,hwx,smul_zero,add_zero]

/-- Local smooth coefficients suffice for global smooth supported output:
no arbitrary extension of the geometric Gram is introduced. -/
theorem divergence_smooth {Ω : Set E} (G : E → ι → ι → ℝ) (e : ι → E)
    (hG : ∀ x ∈ Ω, ∀ i j, ContDiffAt ℝ ∞ (fun y => G y i j) x)
    (w : E → F) (hw : ContDiff ℝ ∞ w) (hwΩ : tsupport w ⊆ Ω) :
    ContDiff ℝ ∞ (divergence G e w) := by
  apply global_smooth _ ((divergence_support G e w).trans hwΩ)
  intro x hx
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  intro j _
  exact partial_smooth ((hG x hx i j).smul (partial_smooth hw.contDiffAt (e j))) (e i)

theorem transport_smooth {Ω : Set E} (q : ι → E → ℝ) (e : ι → E)
    (hq : ∀ x ∈ Ω, ∀ i, ContDiffAt ℝ ∞ (q i) x)
    (w : E → F) (hw : ContDiff ℝ ∞ w) (hwΩ : tsupport w ⊆ Ω) :
    ContDiff ℝ ∞ (transport q e w) := by
  apply global_smooth _ ((transport_support q e w).trans hwΩ)
  intro x hx
  apply ContDiffAt.add
  · apply ContDiffAt.smul contDiffAt_const
    apply ContDiffAt.sum
    intro i _
    exact (hq x hx i).smul (partial_smooth hw.contDiffAt (e i))
  · apply ContDiffAt.smul _ hw.contDiffAt
    apply ContDiffAt.sum
    intro i _
    exact partial_smooth (hq x hx i) (e i)

theorem symmetricPart_smooth {Ω : Set E} (G : E → ι → ι → ℝ) (e : ι → E)
    (hG : ∀ x ∈ Ω, ∀ i j, ContDiffAt ℝ ∞ (fun y => G y i j) x)
    (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (τ : ℝ)
    (w : E → F) (hw : ContDiff ℝ ∞ w) (hwΩ : tsupport w ⊆ Ω) :
    ContDiff ℝ ∞ (symmetricPart G e φ τ w) := by
  apply global_smooth _ ((symmetricPart_support G e φ τ w).trans hwΩ)
  intro x hx
  apply ContDiffAt.add (divergence_smooth G e hG w hw hwΩ).contDiffAt
  apply ContDiffAt.smul _ hw.contDiffAt
  apply ContDiffAt.mul contDiffAt_const
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  intro j _
  exact ((hG x hx i j).mul (partial_smooth hφ.contDiffAt (e i))).mul
    (partial_smooth hφ.contDiffAt (e j))

theorem weightField_smooth {Ω : Set E} (G : E → ι → ι → ℝ) (e : ι → E)
    (hG : ∀ x ∈ Ω, ∀ i j, ContDiffAt ℝ ∞ (fun y => G y i j) x)
    (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (x : E) (hx : x ∈ Ω) (i : ι) :
    ContDiffAt ℝ ∞ (weightField G e φ i) x := by
  apply ContDiffAt.sum
  intro j _
  exact (hG x hx i j).mul (partial_smooth hφ.contDiffAt (e j))

omit [InnerProductSpace ℝ F] in
private theorem compact_from_support {f w : E → F} (hw : HasCompactSupport w)
    (hs : tsupport f ⊆ tsupport w) : HasCompactSupport f :=
  hw.of_isClosed_subset (isClosed_tsupport f) hs

private theorem inner_integrable {f g : E → F} (hf : Continuous f) (hg : Continuous g)
    (hfc : HasCompactSupport f) : Integrable (fun x => ⟪f x,g x⟫_ℝ) volume := by
  apply (hf.inner hg).integrable_of_hasCompactSupport
  apply hfc.mono
  intro x hx hfx
  apply hx
  change ⟪f x,g x⟫_ℝ = 0
  rw [hfx,inner_zero_left]

omit [InnerProductSpace ℝ F] in
private theorem norm_sq_integrable {f : E → F} (hf : Continuous f)
    (hfc : HasCompactSupport f) : Integrable (fun x => ‖f x‖^2) volume := by
  apply (hf.norm.pow 2).integrable_of_hasCompactSupport
  apply hfc.mono
  intro x hx hfx
  apply hx
  change ‖f x‖^2 = 0
  simp only [hfx,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]

/-- S_tau=P_G+tau² |dphi|²_G is formally self-adjoint on actual compact
smooth tests. Only local smoothness of the original coefficients is used. -/
theorem symmetricPart_self_adjoint {Ω : Set E} (hΩ : IsOpen Ω)
    (G : E → ι → ι → ℝ) (e : ι → E)
    (hG : ∀ x ∈ Ω, ∀ i j, ContDiffAt ℝ ∞ (fun y => G y i j) x)
    (hGs : ∀ x i j, G x i j = G x j i)
    (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (τ : ℝ)
    (v w : E → F) (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w)
    (hvc : HasCompactSupport v) (hwc : HasCompactSupport w)
    (hvΩ : tsupport v ⊆ Ω) (hwΩ : tsupport w ⊆ Ω) :
    (∫ x, ⟪v x,symmetricPart G e φ τ w x⟫_ℝ) =
      ∫ x, ⟪symmetricPart G e φ τ v x,w x⟫_ℝ := by
  have hp := formal_self_adjoint hΩ G
    (fun i j x hx => ((hG x hx i j).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).contDiffWithinAt)
    hGs e v w (hv.of_le (by simp)) (hw.of_le (by simp)) hvc hwc hvΩ hwΩ
  have hPv := divergence_smooth G e hG v hv hvΩ
  have hPw := divergence_smooth G e hG w hw hwΩ
  have hSv := symmetricPart_smooth G e hG φ hφ τ v hv hvΩ
  have hSw := symmetricPart_smooth G e hG φ hφ τ w hw hwΩ
  have hmv : Continuous (fun x => (τ^2 * energy G e φ x) • v x) := by
    have hh := hSv.continuous.sub hPv.continuous
    change Continuous (fun x => symmetricPart G e φ τ v x - divergence G e v x) at hh
    simpa only [symmetricPart,add_sub_cancel_left] using hh
  have hmw : Continuous (fun x => (τ^2 * energy G e φ x) • w x) := by
    have hh := hSw.continuous.sub hPw.continuous
    change Continuous (fun x => symmetricPart G e φ τ w x - divergence G e w x) at hh
    simpa only [symmetricPart,add_sub_cancel_left] using hh
  have hleft := inner_integrable hv.continuous hPw.continuous hvc
  have hright := inner_integrable hPv.continuous hw.continuous
    (compact_from_support hvc (divergence_support G e v))
  have hml := inner_integrable hv.continuous hmw hvc
  have hmr := inner_integrable hmv hw.continuous (hvc.smul_left (f := fun x => τ^2 * energy G e φ x))
  simp only [symmetricPart,inner_add_right,inner_add_left]
  rw [integral_add hleft hml,integral_add hright hmr,hp]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by simp only [real_inner_smul_left,real_inner_smul_right])

/-- Exact cross-term/commutator identity. The commutator is the literal
variable-coefficient composition S(Aw)-A(Sw), not a simplified flat model. -/
theorem cross_term_commutator {Ω : Set E} (hΩ : IsOpen Ω)
    (G : E → ι → ι → ℝ) (e : ι → E)
    (hG : ∀ x ∈ Ω, ∀ i j, ContDiffAt ℝ ∞ (fun y => G y i j) x)
    (hGs : ∀ x i j, G x i j = G x j i)
    (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (τ : ℝ)
    (w : E → F) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hwΩ : tsupport w ⊆ Ω) :
    2 * (∫ x, ⟪symmetricPart G e φ τ w x,transport (weightField G e φ) e w x⟫_ℝ) =
      ∫ x, ⟪w x,symmetricPart G e φ τ (transport (weightField G e φ) e w) x -
        transport (weightField G e φ) e (symmetricPart G e φ τ w) x⟫_ℝ := by
  let q := weightField G e φ
  let S := symmetricPart (F := F) G e φ τ
  let A := transport (F := F) q e
  have hq := weightField_smooth G e hG φ hφ
  have hS := symmetricPart_smooth G e hG φ hφ τ w hw hwΩ
  have hA := transport_smooth q e hq w hw hwΩ
  have hSc := compact_from_support hwc (symmetricPart_support G e φ τ w)
  have hAc := compact_from_support hwc (transport_support q e w)
  have hSΩ := (symmetricPart_support G e φ τ w).trans hwΩ
  have hAΩ := (transport_support q e w).trans hwΩ
  have h1 := symmetricPart_self_adjoint hΩ G e hG hGs φ hφ τ w (A w)
    hw hA hwc hAc hwΩ hAΩ
  have h2 := formal_skew_adjoint hΩ q
    (fun i x hx => ((hq x hx i).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).contDiffWithinAt)
    e w (S w) (hw.of_le (by simp)) (hS.of_le (by simp)) hwc hwΩ
  have hSA := symmetricPart_smooth G e hG φ hφ τ (A w) hA hAΩ
  have hi := inner_integrable hw.continuous hSA.continuous hwc
  change 2 * (∫ x, ⟪S w x,A w x⟫_ℝ) = ∫ x, ⟪w x,S (A w) x - A (S w) x⟫_ℝ
  simp only [inner_sub_right]
  rw [integral_sub hi h2.1,h1,h2.2.2]
  have he : (∫ x, ⟪A w x,S w x⟫_ℝ) = ∫ x, ⟪S w x,A w x⟫_ℝ := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => real_inner_comm _ _)
  rw [he]
  ring

theorem weighted_support (G : E → ι → ι → ℝ) (e : ι → E)
    (φ : E → ℝ) (τ : ℝ) (w : E → F) : tsupport (weighted G e φ τ w) ⊆ tsupport w := by
  exact (tsupport_smul_subset_right _ _).trans
    ((divergence_support G e _).trans (tsupport_smul_subset_right _ _))

/-- The local conjugation extends globally for compact tests lying inside
its coefficient neighborhood; outside that neighborhood every term is zero. -/
theorem supported_decomposition {Ω : Set E}
    (G : E → ι → ι → ℝ) (e : ι → E)
    (hG : ∀ x ∈ Ω, ∀ i j, ContDiffAt ℝ ∞ (fun y => G y i j) x)
    (hGs : ∀ x i j, G x i j = G x j i)
    (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (τ : ℝ)
    (w : E → F) (hw : ContDiff ℝ ∞ w) (hwΩ : tsupport w ⊆ Ω) (x : E) :
    weighted G e φ τ w x = symmetricPart G e φ τ w x +
      τ • transport (weightField G e φ) e w x := by
  by_cases hx : x ∈ Ω
  · exact decomposition G e τ (fun i j => (hG x hx i j).differentiableAt (by simp))
      (hGs x) (hφ.contDiffAt.of_le (by simp)) (hw.contDiffAt.of_le (by simp))
  · have hn : x ∉ tsupport w := fun h => hx (hwΩ h)
    have hP : weighted G e φ τ w x = 0 :=
      ((notMem_tsupport_iff_eventuallyEq).mp (fun h => hn (weighted_support G e φ τ w h))).eq_of_nhds
    have hS : symmetricPart G e φ τ w x = 0 :=
      ((notMem_tsupport_iff_eventuallyEq).mp (fun h => hn (symmetricPart_support G e φ τ w h))).eq_of_nhds
    have hA : transport (weightField G e φ) e w x = 0 :=
      ((notMem_tsupport_iff_eventuallyEq).mp (fun h => hn (transport_support _ e w h))).eq_of_nhds
    rw [hP,hS,hA,smul_zero,add_zero]

private theorem scalar_cross (a b c z τ : ℝ) (h : 2 * c = z) :
    a + τ^2 * b + (2 * τ) * c = a + τ^2 * b + τ * z := by
  rw [← h]
  ring

/-- Genuine Euclidean integrated weighted norm-square identity for compact
smooth tests in the actual local coefficient domain. All four integrabilities
are produced; the variable-coefficient commutator is retained exactly. -/
theorem integrated_commutator {Ω : Set E} (hΩ : IsOpen Ω)
    (G : E → ι → ι → ℝ) (e : ι → E)
    (hG : ∀ x ∈ Ω, ∀ i j, ContDiffAt ℝ ∞ (fun y => G y i j) x)
    (hGs : ∀ x i j, G x i j = G x j i)
    (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (τ : ℝ)
    (w : E → F) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hwΩ : tsupport w ⊆ Ω) :
    Integrable (fun x => ‖weighted G e φ τ w x‖^2) volume ∧
    Integrable (fun x => ‖symmetricPart G e φ τ w x‖^2) volume ∧
    Integrable (fun x => ‖transport (weightField G e φ) e w x‖^2) volume ∧
    Integrable (fun x => ⟪w x,symmetricPart G e φ τ (transport (weightField G e φ) e w) x -
      transport (weightField G e φ) e (symmetricPart G e φ τ w) x⟫_ℝ) volume ∧
    (∫ x, ‖weighted G e φ τ w x‖^2) =
      (∫ x, ‖symmetricPart G e φ τ w x‖^2) +
      τ^2 * (∫ x, ‖transport (weightField G e φ) e w x‖^2) +
      τ * (∫ x, ⟪w x,symmetricPart G e φ τ (transport (weightField G e φ) e w) x -
        transport (weightField G e φ) e (symmetricPart G e φ τ w) x⟫_ℝ) := by
  let q := weightField G e φ
  let S := symmetricPart (F := F) G e φ τ
  let A := transport (F := F) q e
  have hq := weightField_smooth G e hG φ hφ
  have hS := symmetricPart_smooth G e hG φ hφ τ w hw hwΩ
  have hA := transport_smooth q e hq w hw hwΩ
  have hSc := compact_from_support hwc (symmetricPart_support G e φ τ w)
  have hAc := compact_from_support hwc (transport_support q e w)
  have hSΩ := (symmetricPart_support G e φ τ w).trans hwΩ
  have hAΩ := (transport_support q e w).trans hwΩ
  have hSA := symmetricPart_smooth G e hG φ hφ τ (A w) hA hAΩ
  have hAS := transport_smooth q e hq (S w) hS hSΩ
  have hglob := supported_decomposition G e hG hGs φ hφ τ w hw hwΩ
  have hPc : Continuous (weighted G e φ τ w) := by
    rw [funext hglob]
    exact hS.continuous.add (continuous_const.smul hA.continuous)
  have hP := norm_sq_integrable hPc (compact_from_support hwc (weighted_support G e φ τ w))
  have hSn := norm_sq_integrable hS.continuous hSc
  have hAn := norm_sq_integrable hA.continuous hAc
  have hcross := inner_integrable hS.continuous hA.continuous hSc
  have hcomm := inner_integrable hw.continuous (hSA.continuous.sub hAS.continuous) hwc
  refine ⟨hP,hSn,hAn,hcomm,?_⟩
  have he (x : E) : ‖weighted G e φ τ w x‖^2 =
      ‖S w x‖^2 + τ^2 * ‖A w x‖^2 + (2 * τ) * ⟪S w x,A w x⟫_ℝ := by
    rw [hglob x,norm_add_sq_real,norm_smul,real_inner_smul_right]
    simp only [Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  have hsum : Integrable (fun x => ‖S w x‖^2 + τ^2 * ‖A w x‖^2) volume :=
    hSn.add (hAn.const_mul (τ^2))
  rw [funext he,integral_add hsum (hcross.const_mul (2*τ)),
    integral_add hSn (hAn.const_mul (τ^2)),integral_const_mul,integral_const_mul]
  exact scalar_cross _ _ _ _ τ (cross_term_commutator hΩ G e hG hGs φ hφ τ w hw hwc hwΩ)
end IndexTheory.Index.WeightedDivergenceEnergy
#lint- only unusedArguments simpNF synTaut
