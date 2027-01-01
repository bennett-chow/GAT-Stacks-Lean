/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.NormalVolume
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.SourceRound

/-! # Upper volume density on a spherical normal end

In an orthonormal frame containing the radial unit vector, the radial coefficient
is bounded and the three angular columns are of order `1 / r`. Law's leading
angular metric limit (§2, Lemma 2.8) therefore bounds the coordinate determinant
by a multiple of `r⁻³`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology InnerProductSpace

namespace BryantBlueprint.NormalEndChart
local notation "V" => Euc 4
local notation "I₄" => 𝓘(ℝ, V)
local notation "∞₄" => comap (norm : V → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

private theorem det_bound_of_column_bounds (G : Matrix (Fin 4) (Fin 4) ℝ) (a b : ℝ)
    (h : ∀ i j, |G i j| ≤ if j = 0 then a else b) :
    G.det ≤ 24 * (a * b ^ 3) := by
  classical
  rw [Matrix.det_apply]
  apply (le_abs_self _).trans
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin 4), a * b ^ 3 := by
      apply Finset.sum_le_sum
      intro σ _
      have hp : (∏ j, |G (σ j) j|) ≤ ∏ j : Fin 4, (if j = 0 then a else b) :=
        Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => h _ j)
      have he : |Equiv.Perm.sign σ • ∏ j, G (σ j) j| = ∏ j, |G (σ j) j| := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
          simp [hs, Units.smul_def, Finset.abs_prod]
      rw [he]
      apply hp.trans_eq
      simp [Fin.prod_univ_succ]
    _ = _ := by simp [Fintype.card_perm, Nat.factorial]

private theorem exists_radial_basis (θ : V) (hθ : ‖θ‖ = 1) :
    ∃ b : OrthonormalBasis (Fin 4) ℝ V, b 0 = θ := by
  let s : Set (Fin 4) := {0}
  let v : Fin 4 → V := fun _ => θ
  have hon : Orthonormal ℝ (s.domRestrict v) := by
    have : Subsingleton s := inferInstanceAs (Subsingleton (↥({0} : Set (Fin 4))))
    exact orthonormal_subsingleton_iff.mpr (fun _ => hθ)
  obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq (by simp [Euc])
  exact ⟨b, hb 0 rfl⟩

private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

/-- A weakened `1 / r` density bound already gives cubic sublevel volume growth. -/
theorem UniformRoundLimit.volumeDensity_le (hr : C.UniformRoundLimit)
    (hR : Tendsto (fun x => metricScalarAt g (C.chart x)) ∞₄ (𝓝 0)) :
    ∀ᶠ x in ∞₄, C.volumeDensity x ≤ 128 / ‖x‖ := by
  have hA := (tendsto_const_nhds (x := (1 : ℝ))).sub hR
  rw [sub_zero] at hA
  have hAi := hA.inv₀ one_ne_zero
  rw [inv_one] at hAi
  have hN : Tendsto (norm : V → ℝ) ∞₄ atTop := tendsto_comap
  filter_upwards [hN.eventually (eventually_gt_atTop C.start),
    hN.eventually (eventually_ge_atTop (2 : ℝ)), hN.eventually (hr 1 zero_lt_one),
    hAi.eventually (Ioo_mem_nhds zero_lt_one (show (1 : ℝ) < 2 by norm_num))] with x hx hx₂ ha hs
  let r := ‖x‖
  have hr₀ : 0 < r := C.start_pos.trans hx
  have hxs := (C.source_iff x).mpr hx
  let θ := radialDirection x
  have hθ : ‖θ‖ = 1 := norm_radialDirection hr₀
  obtain ⟨b, hb⟩ := exists_radial_basis θ hθ
  let Q := (C.gram x).toBilinForm
  let G := LinearMap.BilinForm.toMatrix b.toBasis Q
  have hrad (v : V) : C.gram x θ v =
      (1 - metricScalarAt g (C.chart x))⁻¹ * ⟪θ, v⟫_ℝ := C.radial_inner hxs v
  have hnorm (i : Fin 4) : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
  have hperp {i : Fin 4} (hi : i ≠ 0) : ⟪θ, b i⟫_ℝ = 0 := by
    rw [← hb]
    exact b.orthonormal.inner_eq_zero hi.symm
  have hproj {i : Fin 4} (hi : i ≠ 0) : angularPart θ (b i) = b i := by
    simp [angularPart, hperp hi]
  have hsp : 0 ≤ (1 - metricScalarAt g (C.chart x))⁻¹ := hs.1.le
  have hG (i j : Fin 4) : G i j = C.gram x (b i) (b j) := by
    exact (LinearMap.BilinForm.toMatrix_apply b.toBasis Q i j).trans rfl
  have hcols (i j : Fin 4) : |G i j| ≤ if j = 0 then 2 else 8 / r := by
    rw [hG]
    by_cases hj : j = 0
    · subst j
      simp only [ite_true]
      rw [hb, show C.gram x (b i) θ = C.gram x θ (b i) from g.symm _ _ _,
        hrad, abs_mul, abs_of_nonneg hsp]
      have hle := abs_real_inner_le_norm θ (b i)
      rw [hθ, hnorm, one_mul] at hle
      exact (mul_le_of_le_one_right hsp hle).trans hs.2.le
    · simp only [hj, reduceIte]
      by_cases hi : i = 0
      · subst i
        rw [hb, hrad, hperp hj, mul_zero, abs_zero]
        positivity
      have hh := ha θ hθ (b i) (b j)
      have hform : C.angularForm r θ (b i) (b j) = r ^ 2 * C.gram x (b i) (b j) := by
        change _ * chartForm g C.chart (‖x‖ • radialDirection x) _ _ = _
        rw [norm_smul_radialDirection hr₀, hproj hi, hproj hj]
        rfl
      rw [← show r = ‖x‖ from rfl, hform, hproj hi, hproj hj, hnorm, hnorm] at hh
      have hle := abs_real_inner_le_norm (b i) (b j)
      rw [hnorm, hnorm] at hle
      have hbnd : |r ^ 2 * C.gram x (b i) (b j) / (4 * r)| ≤ 2 := by
        calc
          _ ≤ |r ^ 2 * C.gram x (b i) (b j) / (4 * r) - ⟪b i, b j⟫_ℝ| + |⟪b i, b j⟫_ℝ| :=
            calc
              _ = |(_ - ⟪b i, b j⟫_ℝ) + ⟪b i, b j⟫_ℝ| := by rw [sub_add_cancel]
              _ ≤ _ := abs_add_le ..
          _ ≤ _ := by linarith
      rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg _),
        abs_of_pos (show 0 < 4 * r by positivity)] at hbnd
      have hmul := (div_le_iff₀ (by positivity : 0 < 4 * r)).mp hbnd
      apply (le_div_iff₀ hr₀).mpr
      apply (mul_le_mul_iff_right₀ hr₀).mp
      nlinarith only [hmul]
  have hdet := det_bound_of_column_bounds G 2 (8 / r) hcols
  have hchange := modelHaarScalarFactor_mul_sqrt_det_toMatrix Q b
  have hmat : LinearMap.BilinForm.toMatrix (chartModelBasis V) Q = paramGramMatrix g C.chart x := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, paramGramMatrix_apply]
    rfl
  rw [hmat] at hchange
  change _ * Real.sqrt (paramGramMatrix g C.chart x).det ≤ _
  rw [hchange]
  apply Real.sqrt_le_iff.mpr ⟨by positivity, hdet.trans ?_⟩
  change 24 * (2 * (8 / r) ^ 3) ≤ (128 / r) ^ 2
  field_simp
  nlinarith only [show 2 ≤ r from hx₂, hr₀]

end BryantBlueprint.NormalEndChart
