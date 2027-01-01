import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.AngularGauge.CompactReadout

/-! The Cartesian angular observation detects the full tangent vector on a compact lifted collar. -/
noncomputable section
open Set Filter Metric Manifold Function
open scoped Topology ContDiff Manifold InnerProductSpace
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

theorem roundShellCover_injective_mfderiv (Q : RoundSphereQuotient V 3) {x : V} (hx : x ≠ 0) :
    Injective (mfderiv (𝓡 4) J (roundShellCover Q) x) := by
  let L : V →L[ℝ] ℝ × Euc 3 := mfderiv (𝓡 4) J (roundShellCover Q) x
  change Injective L
  apply (injective_iff_map_eq_zero L).mpr
  intro v hv
  have he := DFunLike.congr_fun (DFunLike.congr_fun
    (pullbackMetricCoefficients_roundShellCover Q hx) v) v
  change (smoothConeMetric Q.gQuot).inner (roundShellCover Q x) (L v) (L v) = inner ℝ v v at he
  rw [hv] at he
  have hz : (smoothConeMetric Q.gQuot).inner (roundShellCover Q x) (0 : ℝ × Euc 3) 0 = 0 :=
    ((smoothConeMetric Q.gQuot).inner _ 0).map_zero
  erw [hz,real_inner_self_eq_norm_sq] at he
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg v])

theorem angularCartesianEncoding_injective_fderiv {n : ℕ} {Q : RoundSphereQuotient V 3}
    {W : Q.Q → Euc n} (hW : ContMDiff (𝓡 3) (𝓡 n) ∞ W)
    (hdW : ∀ q, Injective (mfderiv (𝓡 3) (𝓡 n) W q)) {x : V} (hx : x ≠ 0) :
    Injective (fderiv ℝ (angularCartesianEncoding W) x) := by
  let π := roundShellCover Q
  have hp := ((roundShellCover_smooth Q).contMDiffAt
    (puncturedFourSpace.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  have hr := mdifferentiableAt_fst (I := 𝓘(ℝ)) (I' := 𝓡 3) (x := π x)
  have hq := mdifferentiableAt_snd (I := 𝓘(ℝ)) (I' := 𝓡 3) (x := π x)
  have hv := (contMDiff_subtype_val (I := 𝓘(ℝ)) (U := positiveRadius)
    (n := ∞)).mdifferentiableAt (by simp) (x := (π x).1)
  have hw := hW.mdifferentiableAt (by simp) (x := (π x).2)
  let R : V → ℝ := Subtype.val ∘ Prod.fst ∘ π
  let A : V → Euc n := W ∘ Prod.snd ∘ π
  have hR : MDifferentiableAt (𝓡 4) 𝓘(ℝ) R x := hv.comp x (hr.comp x hp)
  have hA : MDifferentiableAt (𝓡 4) (𝓡 n) A x := hw.comp x (hq.comp x hp)
  intro v w he
  change (fderiv ℝ (fun y => (R y,A y)) x) v = (fderiv ℝ (fun y => (R y,A y)) x) w at he
  rw [hR.differentiableAt.fderiv_prodMk hA.differentiableAt] at he
  have he₁ := congrArg Prod.fst he
  have he₂ := congrArg Prod.snd he
  change (fderiv ℝ R x) v = (fderiv ℝ R x) w at he₁
  change (fderiv ℝ A x) v = (fderiv ℝ A x) w at he₂
  have hm₁ : mfderiv (𝓡 4) 𝓘(ℝ) R x v = mfderiv (𝓡 4) 𝓘(ℝ) R x w := by
    simpa only [mfderiv_eq_fderiv] using! he₁
  have hm₂ : mfderiv (𝓡 4) (𝓡 n) A x v = mfderiv (𝓡 4) (𝓡 n) A x w := by
    simpa only [mfderiv_eq_fderiv] using! he₂
  dsimp only [R] at hm₁
  dsimp only [A] at hm₂
  erw [mfderiv_comp x hv (hr.comp x hp),mfderiv_subtype_val,
    mfderiv_comp x hr hp,mfderiv_fst] at hm₁
  erw [mfderiv_comp x hw (hq.comp x hp),mfderiv_comp x hq hp,
    mfderiv_snd] at hm₂
  exact roundShellCover_injective_mfderiv Q hx (Prod.ext hm₁ (hdW _ hm₂))

/-- A compact family of injective linear observations has a uniform inverse bound on its range. -/
theorem exists_uniform_injective_differential_bound {X E F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {K : Set X} (hK : IsCompact K) {D : X → E →L[ℝ] F}
    (hD : ContinuousOn D K) (hi : ∀ x ∈ K, Injective (D x)) :
    ∃ c > 0, ∀ x ∈ K, ∀ v, c * ‖v‖ ≤ ‖D x v‖ := by
  let S := K ×ˢ sphere (0 : E) 1
  have hc : IsCompact S := hK.prod (isCompact_sphere _ _)
  have hd : ContinuousOn (fun p : X × E => ‖D p.1 p.2‖) S :=
    ((hD.comp continuous_fst.continuousOn (fun _ h => h.1)).clm_apply
      continuous_snd.continuousOn).norm
  by_cases hne : S.Nonempty
  · obtain ⟨p,hp,hmin⟩ := hc.exists_isMinOn hne hd
    have hunit := mem_sphere_zero_iff_norm.mp hp.2
    have hp₀ : p.2 ≠ 0 := by intro h; simp [h] at hunit
    have hpos : 0 < ‖D p.1 p.2‖ := norm_pos_iff.mpr fun h =>
      hp₀ (hi _ hp.1 (h.trans (D p.1).map_zero.symm))
    refine ⟨_,hpos,fun x hx v => ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    have hvp := norm_pos_iff.mpr hv
    have hs : (x,‖v‖⁻¹ • v) ∈ S := ⟨hx,mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hv)⟩
    have h := hmin hs
    change ‖D p.1 p.2‖ ≤ ‖D x (‖v‖⁻¹ • v)‖ at h
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hvp),← div_eq_inv_mul] at h
    exact (le_div_iff₀ hvp).mp h
  · refine ⟨1,zero_lt_one,fun x hx v => ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    exact (hne ⟨(x,‖v‖⁻¹ • v),hx,mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hv)⟩).elim

theorem exists_angularCartesianEncoding_lower_derivative {n : ℕ} {Q : RoundSphereQuotient V 3}
    {W : Q.Q → Euc n} (hW : ContMDiff (𝓡 3) (𝓡 n) ∞ W)
    (hdW : ∀ q, Injective (mfderiv (𝓡 3) (𝓡 n) W q)) {a b : ℝ} (ha : 0 < a) :
    ∃ c > 0, ∀ x ∈ coordinateCollar 4 a b, ∀ v, c * ‖v‖ ≤
      ‖fderiv ℝ (angularCartesianEncoding W) x v‖ := by
  have hpun : coordinateCollar 4 a b ⊆ puncturedFourSpace := fun _ hz =>
    norm_pos_iff.mp (ha.trans_le hz.1)
  exact exists_uniform_injective_differential_bound (isCompact_coordinateCollar (n := 4) a b)
    (((angularCartesianEncoding_smooth hW).continuousOn_fderiv_of_isOpen puncturedFourSpace.isOpen
      (by simp)).mono hpun)
    (fun _ hz => angularCartesianEncoding_injective_fderiv hW hdW (hpun hz))

end DifferentialGeometry.FourManifold
