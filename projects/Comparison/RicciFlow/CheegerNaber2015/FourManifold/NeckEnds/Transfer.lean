/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckEnds.Direction
import RicciFlow.CheegerNaber2015.FourManifold.NeckEnds.Parameters

/-! Transfer metric jets from a buffered global neck to the exact prescribed model annulus. -/
noncomputable section
open Set Manifold Metric Filter Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)

private theorem affine_cartesian_at_scale {l c r : ℝ} (hr : 0 < r) {F : V → V}
    (hF : ∀ z, 1 / 2 ≤ ‖z‖ → F z = l • z + (c / r) • (‖z‖⁻¹ • z)) {y : V}
    (hy : y ≠ 0) (hy' : 1 / 2 ≤ ‖r⁻¹ • y‖) :
    r • F (r⁻¹ • y) = (l + c / ‖y‖) • y := by
  rw [hF _ hy',norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),smul_add]
  simp only [smul_smul]
  rw [← add_smul]
  congr 1
  field_simp [norm_ne_zero_iff.mpr hy]

/-- All estimates hold in the actual Cartesian quotient covering map. The corrected map
has precisely the exact unbuffered domain and precisely the same original target as P. -/
theorem exists_exact_end_reparameterization : ∃ K ≥ (1:ℝ),
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
    (g : SmoothRiemannianMetric (𝓡 4) M) (Q : RoundSphereQuotient V 3)
    (P : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞) (a b w τ : ℝ),
    0 < a → 4 * a ≤ b → 0 ≤ w → w ≤ 1 / 8 → 0 ≤ τ → τ + K * w ≤ 1 →
    let ρ := fun z : positiveRadius × Q.Q => z.1.val
    P.source = ρ ⁻¹' Ioo ((1-2*w)*a) ((1+w/2)*b) →
    (∀ y : V, ‖y‖ ∈ Ioo ((1-2*w)*a) ((1+w/2)*b) →
      let A := pullbackMetricCoefficients g (P ∘ roundShellCover Q)
      ‖A y - cartesianFlatMetric‖ + 2 * ‖y‖ * ‖fderiv ℝ A y‖ ≤ τ) →
    ∃ E : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞,
      E.source = ρ ⁻¹' Ioo a b ∧ E.target = P.target ∧ ∀ x : V, ‖x‖ ∈ Ioo a b →
      let A := pullbackMetricCoefficients g (E ∘ roundShellCover Q)
      ‖A x - cartesianFlatMetric‖ + 2 * ‖x‖ * ‖fderiv ℝ A x‖ ≤ K * (τ + w) := by
  obtain ⟨C,hC,H⟩ := exists_physical_metric_jet_bound
  obtain ⟨B,hB,hdir⟩ := exists_normalized_affine_radial_jet_bound
  let K := 3*C*B
  have hC₀ : 0 ≤ C := by linarith
  have hB₀ : 0 ≤ B := by linarith
  have hBK : B ≤ K := by dsimp [K]; nlinarith [mul_le_mul_of_nonneg_right hC hB₀]
  refine ⟨K,hB.trans hBK,?_⟩
  intro M top ch sm g Q P a b w τ ha hab hw hw' hτ hsmall ρ hP hm
  obtain ⟨l,c,T,hl,hl',hc,hs,ht,hT,hcover⟩ := exists_buffered_end_parameters Q ha hab hw hw'
  have hTS : T.target = P.source := ht.trans hP.symm
  let E := T.trans P
  have hS : E.source = T.source := by
    ext z
    change z ∈ T.source ∧ T z ∈ P.source ↔ _
    exact ⟨And.left,fun hz => ⟨hz,hTS ▸ T.map_source hz⟩⟩
  have htar : E.target = P.target := by
    ext y
    change y ∈ P.target ∧ P.symm y ∈ T.target ↔ _
    exact ⟨And.left,fun hy => ⟨hy,hTS.symm ▸ P.map_target hy⟩⟩
  refine ⟨E,hS.trans hs,htar,?_⟩
  intro x hx A
  let r := ‖x‖
  have hr : 0 < r := ha.trans hx.1
  have hx₀ := norm_ne_zero_iff.mp hr.ne'
  let ξ := r⁻¹ • x
  have hξ : ‖ξ‖ = 1 := by
    simp only [ξ,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
    exact inv_mul_cancel₀ hr.ne'
  have hcr (u : ℝ) (hu : a ≤ u) : |c/u| ≤ 4*w := by
    rw [abs_div,abs_of_pos (ha.trans_le hu),div_le_iff₀ (ha.trans_le hu)]
    exact hc.trans (mul_le_mul_of_nonneg_left hu (by linarith))
  have hrho (u : ℝ) (hu : a ≤ u) : 1/2 ≤ l+c/u := by linarith [(abs_le.mp (hcr u hu)).1]
  obtain ⟨F,hF,he,hjets⟩ := hdir l (c/r) w hw hl' (hcr _ hx.1.le)
  let z := F ξ
  let y := r • z
  let G := scaleMetric (r⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hr)) g
  let P' := rescaledRoundShellMap Q P hr
  let f := P' ∘ roundShellCover Q
  have heq : y = (l+c/r) • x := affine_cartesian_at_scale hr he hx₀ (by
    change 1/2 ≤ ‖ξ‖; rw [hξ]; norm_num)
  have hratio := hrho r hx.1.le
  have hrad : ‖y‖ = (l+c/r)*r := by rw [heq,norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith)]
  have hY : y ≠ 0 := norm_ne_zero_iff.mp (hrad ▸ (mul_pos (by linarith) hr).ne')
  have hz : z ≠ 0 := fun hh => hY (by simp [y,hh])
  have hxT : roundShellCover Q x ∈ T.source := by
    rw [hs]; change (roundShellCover Q x).1.val ∈ Ioo a b
    rwa [roundShellCover_radius Q x hx₀]
  have hyP : roundShellCover Q y ∈ P.source := by
    rw [heq,← hcover x hx,← hTS]
    exact T.map_source hxT
  have hy : ‖y‖ ∈ Ioo ((1-2*w)*a) ((1+w/2)*b) := by
    rw [← roundShellCover_radius Q y hY]
    change roundShellCover Q y ∈ ρ ⁻¹' Ioo ((1-2*w)*a) ((1+w/2)*b)
    rwa [← hP]
  have hzP : roundShellCover Q z ∈ P'.source := by
    refine ⟨trivial,?_⟩
    change roundShellDilation Q r hr (roundShellCover Q z) ∈ P.source
    rwa [roundShellDilation_cover Q hr hz]
  let U := {q : V | q ≠ 0 ∧ roundShellCover Q q ∈ P'.source}
  obtain ⟨hU,hsmooth⟩ := cartesian_shell_map_domain Q P'
  have hmap : (fun v => f (F (r⁻¹ • v))) =ᶠ[𝓝 x] E ∘ roundShellCover Q := by
    have hn : {v : V | ‖v‖ ∈ Ioo a b} ∈ 𝓝 x := (isOpen_Ioo.preimage continuous_norm).mem_nhds hx
    have hnh : {v : V | 1/2 < ‖r⁻¹ • v‖} ∈ 𝓝 x := by
      apply (isOpen_lt continuous_const (continuous_const_smul r⁻¹).norm).mem_nhds
      change 1/2 < ‖ξ‖
      rw [hξ]; norm_num
    filter_upwards [hn,hnh] with v hv hv'
    have hv₀ : v ≠ 0 := norm_ne_zero_iff.mp (ha.trans hv.1).ne'
    have hmark := affine_cartesian_at_scale hr he hv₀ hv'.le
    have hvp : F (r⁻¹ • v) ≠ 0 := fun hh => (smul_ne_zero
      (show l+c/‖v‖ ≠ 0 by linarith [hrho _ hv.1.le]) hv₀) (by simpa [hh] using hmark.symm)
    change P (roundShellDilation Q r hr (roundShellCover Q (F (r⁻¹ • v)))) =
      P (T (roundShellCover Q v))
    rw [roundShellDilation_cover Q hr hvp,hmark,hcover v hv]
  let A' := pullbackMetricCoefficients g (P ∘ roundShellCover Q)
  let B' := pullbackMetricCoefficients G f
  have hraw := rescaledRoundShellMap_cartesian Q g P hr hz hyP
  change B' z = A' y ∧ ‖fderiv ℝ B' z‖ ≤ ‖fderiv ℝ A' y‖*r at hraw
  have hbounds := hm y hy
  have hv : ‖B' z - cartesianFlatMetric‖ ≤ τ := by
    rw [hraw.1]; linarith [mul_nonneg (norm_nonneg y) (norm_nonneg (fderiv ℝ A' y))]
  have hd : ‖fderiv ℝ B' z‖ ≤ τ := by
    have hy₂ : r ≤ 2*‖y‖ := by rw [hrad]; nlinarith [mul_le_mul_of_nonneg_right hratio hr.le]
    apply hraw.2.trans
    linarith [mul_le_mul_of_nonneg_left hy₂ (norm_nonneg (fderiv ℝ A' y)),
      norm_nonneg (A' y-cartesianFlatMetric)]
  let s := τ+B*w
  have hBw := mul_nonneg hB₀ hw
  have hs' : τ ≤ s := by dsimp [s]; linarith
  have hs'' : B*w ≤ s := by dsimp [s]; linarith
  have hs₁ : s ≤ 1 := by dsimp [s]; linarith [mul_le_mul_of_nonneg_right hBK hw]
  obtain ⟨hd₁,hd₂⟩ := hjets ξ hξ
  obtain ⟨hval,hder⟩ := H M g r hr _ f F (LinearIsometryEquiv.refl ℝ V) x U s (hτ.trans hs')
    hs₁ hU hsmooth hF ⟨hz,hzP⟩ hmap (hv.trans hs') (hd.trans hs') (hd₁.trans hs'') (hd₂.trans hs'')
  change ‖A x - cartesianFlatMetric‖ ≤ C*s at hval
  change r*‖fderiv ℝ A x‖ ≤ C*s at hder
  change ‖A x - cartesianFlatMetric‖ + 2*r*‖fderiv ℝ A x‖ ≤ K*(τ+w)
  have hsk : s ≤ B*(τ+w) := by dsimp [s]; nlinarith [mul_le_mul_of_nonneg_right hB hτ]
  dsimp [K]
  linarith [mul_le_mul_of_nonneg_left hsk hC₀]

end DifferentialGeometry.FourManifold
