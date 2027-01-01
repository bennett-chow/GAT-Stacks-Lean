/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SliceChartGramTimeDerivative

/-! # Time variation of the gradient pairing in general dimension

Bamler III, arXiv:2009.03243v2, `Lem_almost_eucl_slice_loc` (b). The general-dimension form of
`sliceChartGramTimeDerivative`: for caloric `f_i` along a Ricci flow,
`∂_σ G_ij = 2 Ric(∇f_i, ∇f_j) + g(∇Δf_i, ∇f_j) + g(∇f_i, ∇Δf_j)`, and
`|∇Δf| ≤ n^{3/2} |∇³f|` (`funDerivNorm_one_laplacian_le`), so
`|∂_σ G_ij| ≤ (2 + 2 n^{3/2}) (Λ C² + C L)`. The proof is that of dimension four with the
trace constant `8` replaced by `√(n³)` and any number `k` of functions.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open Bamler.StdParabolic
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-- The dimension constant `2 + 2 n^{3/2}` of the Gram time derivative. -/
def gramOscTimeConstGen (n : ℕ) : ℝ := 2 + 2 * Real.sqrt ((n : ℝ) ^ 3)

theorem gramOscTimeConstGen_pos (n : ℕ) : 0 < gramOscTimeConstGen n := by
  unfold gramOscTimeConstGen
  positivity

/-- **Time-Lipschitz bound for the gradient pairing of caloric functions, dimension `n`.** -/
theorem gramOscTimeDerivGen {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : ClosedUnitRicciSource.{u} E) {a b : ℝ} (hab : a ≤ b)
    (hreg : Icc a b ⊆ X.domain.regular) {k₀ : ℕ} (f : Fin k₀ → ℝ → X.data.M → ℝ)
    (hf : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (f i)) (Icc a b ×ˢ univ))
    (hheat : ∀ i σ, σ ∈ Icc a b → ∀ x, HasDerivWithinAt (fun σ' => f i σ' x)
      (sliceLaplacian X.data.S.base.metric σ (f i σ) x) (Icc a b) σ)
    (x : X.data.M) (Λ C L : ℝ) (hC : 0 ≤ C)
    (hbd : ∀ σ ∈ Icc a b,
      Real.sqrt (normSq0S (X.data.S.base.metric σ) x 2 (X.data.S.ricciAt σ x)) ≤ Λ ∧
      ∀ i, (X.data.S.base.metric σ).inner x (gradientFun (X.data.S.base.metric σ) (f i σ) x)
          (gradientFun (X.data.S.base.metric σ) (f i σ) x) ≤ C ^ 2 ∧
        funDerivNorm (X.data.S.base.metric σ) 3 (f i σ) x ≤ L)
    (i j : Fin k₀) :
    |(X.data.S.base.metric b).inner x (gradientFun (X.data.S.base.metric b) (f i b) x)
        (gradientFun (X.data.S.base.metric b) (f j b) x) -
      (X.data.S.base.metric a).inner x (gradientFun (X.data.S.base.metric a) (f i a) x)
        (gradientFun (X.data.S.base.metric a) (f j a) x)| ≤
      gramOscTimeConstGen (Module.finrank ℝ E) * (Λ * C ^ 2 + C * L) * (b - a) := by
  have hS := X.data.isSolution
  have hsl : ∀ k, ∀ σ ∈ Icc a b, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (f k σ) := fun k σ hσ =>
    contMDiffOn_univ.mp ((hf k).comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun _ _ => ⟨hσ, mem_univ _⟩))
  set g := X.data.S.base.metric with hgdef
  set N3 : ℝ := Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 3) with hN3
  have hN30 : 0 ≤ N3 := Real.sqrt_nonneg _
  let G : ℝ → ℝ := fun σ =>
    (g σ).inner x (gradientFun (g σ) (f i σ) x) (gradientFun (g σ) (f j σ) x)
  have hmetric := hS.smoothMetric.metricCLMSection_contMDiffOn hreg
  have hGc : ContinuousOn G (Icc a b) :=
    (gradient_pairing_continuousOn_family g hmetric (f i) (f j) (hf i) (hf j)).comp
      (continuous_id.prodMk continuous_const).continuousOn (fun σ hσ => ⟨hσ, mem_univ _⟩)
  let Δ : Fin k₀ → ℝ → X.data.M → ℝ := fun k σ => laplacian (LeviCivita (g σ)) (g σ) (f k σ)
  let G' : ℝ → ℝ := fun σ =>
    2 * X.data.S.ricciAt σ x (fun c : Fin 2 =>
        if c = 0 then gradientFun (g σ) (f i σ) x else gradientFun (g σ) (f j σ) x) +
      (g σ).inner x (gradientFun (g σ) (Δ i σ) x) (gradientFun (g σ) (f j σ) x) +
      (g σ).inner x (gradientFun (g σ) (f i σ) x) (gradientFun (g σ) (Δ j σ) x)
  have hIoo : Ioo a b ⊆ Icc a b := Ioo_subset_Icc_self
  have hdf : ∀ k, ∀ σ ∈ Ioo a b, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      HasDerivAt (fun r => mvfderiv 𝓘(ℝ, E) (f k r) x v)
        (mvfderiv 𝓘(ℝ, E) (Δ k σ) x v) σ := by
    intro k σ hσ v
    have hswap := fixedBaseOnRegularity_of_timeDerivWithin (I := 𝓘(ℝ, E))
      (timeSet := Ioo a b) (regularSet := Ioo a b) (u := (univ : Set X.data.M))
      (F := f k) (Ft := Δ k) subset_rfl (fun ht => isOpen_Ioo.mem_nhds ht)
      (fun t ht y _ => ((hf k).contMDiffAt (mem_of_superset
        ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ y⟩)
        (prod_mono hIoo subset_rfl))).of_le
          (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
      (fun s hs y _ => (hsl k s (hIoo hs)).mdifferentiableAt (by simp))
      (fun t ht y _ => (contMDiff_laplacian_leviCivita (g t)
        (hsl k t (hIoo ht))).mdifferentiableAt (by simp))
      (fun t ht y => (hheat k t (hIoo ht) y).mono hIoo)
    exact (hswap σ hσ x (mem_univ x) v).hasDerivAt (isOpen_Ioo.mem_nhds hσ)
  have hGd : ∀ σ ∈ Ioo a b, HasDerivAt G (G' σ) σ := by
    intro σ hσ
    have hslots (v w : TangentSpace 𝓘(ℝ, E) x) :
        (fun c : Fin 2 => if c = 0 then v else w) = vec2 v w := rfl
    exact gradientPairing_time g (f i) (f j) (Δ i σ) (Δ j σ) (X.data.S.ricciAt σ x)
      (fun v w => by
        simpa only [hslots, SolutionOn.family_metric] using
          metricDerivAt X.data.S hS ⟨σ, hreg (hIoo hσ)⟩ x v w)
      (hdf i σ hσ) (hdf j σ hσ)
  have hbound : ∀ σ ∈ Icc a b,
      |G' σ| ≤ gramOscTimeConstGen (Module.finrank ℝ E) * (Λ * C ^ 2 + C * L) := by
    intro σ hσ
    obtain ⟨hΛ, hk⟩ := hbd σ hσ
    have hgs : ∀ k, Real.sqrt ((g σ).inner x (gradientFun (g σ) (f k σ) x)
        (gradientFun (g σ) (f k σ) x)) ≤ C := fun k =>
      (Real.sqrt_le_sqrt (hk k).1).trans_eq (Real.sqrt_sq hC)
    have hL0 : 0 ≤ L := (funDerivNorm_nonneg _ _ _ _).trans (hk i).2
    have hΔs : ∀ k, Real.sqrt ((g σ).inner x (gradientFun (g σ) (Δ k σ) x)
        (gradientFun (g σ) (Δ k σ) x)) ≤ N3 * L := by
      intro k
      have h1 := funDerivNorm_one_laplacian_le (g σ) (hsl k σ hσ) x
      rw [funDerivNorm_one_eq_sqrt_inner_gradient _
        (contMDiff_laplacian_leviCivita (g σ) (hsl k σ hσ))] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hk k).2 hN30)
    have hΛ0 : 0 ≤ Λ := (Real.sqrt_nonneg _).trans hΛ
    obtain ⟨B, hB⟩ := exists_orthonormal_basis (g σ) x
    have hric := abs_apply_le_sqrt_normSq0S (g σ) x 2 B hB (X.data.S.ricciAt σ x)
      (fun c : Fin 2 =>
        if c = 0 then gradientFun (g σ) (f i σ) x else gradientFun (g σ) (f j σ) x)
    rw [Fin.prod_univ_two] at hric
    change |X.data.S.ricciAt σ x (fun c : Fin 2 =>
        if c = 0 then gradientFun (g σ) (f i σ) x else gradientFun (g σ) (f j σ) x)| ≤
      Real.sqrt (normSq0S (g σ) x 2 (X.data.S.ricciAt σ x)) *
        (Real.sqrt ((g σ).inner x (gradientFun (g σ) (f i σ) x)
            (gradientFun (g σ) (f i σ) x)) *
          Real.sqrt ((g σ).inner x (gradientFun (g σ) (f j σ) x)
            (gradientFun (g σ) (f j σ) x))) at hric
    have hi1 := DifferentialGeometry.Geometry.Riemannian.abs_inner_le_sqrt_mul_sqrt (g σ) x
      (gradientFun (g σ) (Δ i σ) x) (gradientFun (g σ) (f j σ) x)
    have hi2 := DifferentialGeometry.Geometry.Riemannian.abs_inner_le_sqrt_mul_sqrt (g σ) x
      (gradientFun (g σ) (f i σ) x) (gradientFun (g σ) (Δ j σ) x)
    have hr : Real.sqrt (normSq0S (g σ) x 2 (X.data.S.ricciAt σ x)) *
        (Real.sqrt ((g σ).inner x (gradientFun (g σ) (f i σ) x)
            (gradientFun (g σ) (f i σ) x)) *
          Real.sqrt ((g σ).inner x (gradientFun (g σ) (f j σ) x)
            (gradientFun (g σ) (f j σ) x))) ≤ Λ * (C * C) := by
      gcongr
      · exact hgs i
      · exact hgs j
    have hr1 : Real.sqrt ((g σ).inner x (gradientFun (g σ) (Δ i σ) x)
          (gradientFun (g σ) (Δ i σ) x)) *
        Real.sqrt ((g σ).inner x (gradientFun (g σ) (f j σ) x)
          (gradientFun (g σ) (f j σ) x)) ≤ (N3 * L) * C := by
      gcongr
      · exact hΔs i
      · exact hgs j
    have hr2 : Real.sqrt ((g σ).inner x (gradientFun (g σ) (f i σ) x)
          (gradientFun (g σ) (f i σ) x)) *
        Real.sqrt ((g σ).inner x (gradientFun (g σ) (Δ j σ) x)
          (gradientFun (g σ) (Δ j σ) x)) ≤ C * (N3 * L) := by
      gcongr
      · exact hgs i
      · exact hΔs j
    have hsum : ∀ p q r : ℝ, |p + q + r| ≤ |p| + |q| + |r| := fun p q r => by
      linarith only [abs_add_le (p + q) r, abs_add_le p q]
    refine (hsum _ _ _).trans ?_
    rw [abs_mul, abs_two]
    have hΛC : 0 ≤ Λ * C ^ 2 := by positivity
    have hCL : 0 ≤ C * L := mul_nonneg hC hL0
    have hfin : 2 * (Λ * (C * C)) + N3 * L * C + C * (N3 * L) ≤
        gramOscTimeConstGen (Module.finrank ℝ E) * (Λ * C ^ 2 + C * L) := by
      unfold gramOscTimeConstGen
      rw [← hN3]
      nlinarith only [mul_nonneg hN30 hΛC, hCL]
    refine le_trans ?_ hfin
    linarith only [hric, hr, hi1, hr1, hi2, hr2]
  change |G b - G a| ≤ _
  rcases hab.eq_or_lt with hab' | hlt
  · subst hab'
    simp
  · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope G G' hlt hGc hGd
    have hba : 0 < b - a := sub_pos.mpr hlt
    have hdiff : G b - G a = G' c * (b - a) := by
      rw [hceq]
      field_simp
    rw [hdiff, abs_mul, abs_of_pos hba]
    exact mul_le_mul_of_nonneg_right (hbound c (hIoo hc)) hba.le

end RicciFlow.Bamler.Structure
