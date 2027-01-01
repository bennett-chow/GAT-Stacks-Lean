/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.ChartComponents
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.LocalSobolevSolution
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.DistributionalSolution
import DifferentialGeometry.Analysis.Sobolev.Euclidean.IteratedSobolevSpace.IteratedSobolev

/-! # Intrinsic distributional solution with locally Sobolev tangent components -/

noncomputable section
open Bundle Set Manifold MeasureTheory Filter
open scoped Topology Manifold ContDiff ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Analysis.Sobolev.Euclidean

namespace BryantBlueprint

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
  {f : C^∞⟮I₄, M; ℝ⟯}
local notation "ι" => Fin (Module.finrank ℝ (Euc 4))
local notation "μ" => riemannianVolumeMeasure I₄ M g
local notation "V₄" => EuclideanSpace ℝ ι
local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯
local notation "D" => dirichletTestFields (univ : Set M)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The same intrinsic vector field solves the equation against every smooth
compact test and has genuine first Sobolev components on every localized
coordinate patch. A single Borel representative works simultaneously in all charts. -/
theorem PositiveSolitonChart.exists_sobolev_distributional_field
    [Nonempty M] (h : PositiveSolitonChart g f) (Q : PowerSource f) {a e B : ℝ}
    (he : 0 < e) (ha : 2 * (1 + e) ≤ a) (hB : 0 < B)
    (hQ : ∀ x, Real.sqrt (g.inner x (Q x) (Q x)) ≤ B * (a + f x) ^ (-e - 1)) :
    ∃ V : (x : M) → TangentSpace I₄ x,
      (∀ᵐ x ∂μ, Real.sqrt (g.inner x (V x) (V x)) ≤ (4 * B / e) * (a + f x) ^ (-e)) ∧
      (∀ W : Vec, Measurable (fun x => g.inner x (V x) (W x))) ∧
      (∀ W : Vec, HasCompactSupport W →
        (∫ x, Real.exp (f x) * g.inner x (V x) (weightedVectorLaplacian g (-f) W x) ∂μ) =
          ∫ x, Real.exp (f x) * g.inner x (Q x) (W x) ∂μ) ∧
      ∀ (p : M) (Ω : Set V₄), IsOpen Ω → IsCompact (closure Ω) →
        closure Ω ⊆ componentChartTarget p → ∀ (χ : C^∞⟮I₄, M; ℝ⟯),
        HasCompactSupport χ → (∀ z ∈ Ω, χ (componentChartInverse p z) = 1) →
        ∀ (X : ι → D), (∀ z ∈ Ω, ∀ i, (X i).val (componentChartInverse p z) =
          chartBasisVecFiber (I := I₄) p i (componentChartInverse p z)) → ∀ Y : D,
          DeGiorgi.MemW1p 2 (fun z => let x := componentChartInverse p z
            g.inner x (V x) (Y.val x)) Ω := by
  obtain ⟨F⟩ := exists_measurableTangentFrame g
  obtain ⟨v₀, hm, hdec, hsol, hloc⟩ := exists_local_sobolev_power_solution F h Q he ha hB hQ
  let v := hm.mk v₀
  let V := fun x => Real.exp (-(f x / 2)) • F.fromCoords x (v x)
  have hin (x : M) (u : TangentSpace I₄ x) :
      g.inner x (V x) u = Real.exp (-(f x / 2)) * inner ℝ (v x) (F.coords x u) := by
    simp only [V, map_smul, smul_apply, smul_eq_mul, F.fromCoords_pairing]
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hdec, hm.ae_eq_mk] with x hx heq
    rw [show V x = Real.exp (-(f x/2)) • F.fromCoords x (v x) from rfl,
      Riemannian.sqrt_inner_smul, abs_of_pos (Real.exp_pos _), ← F.coords_norm_sq,
      F.coords_fromCoords, Real.sqrt_sq (norm_nonneg _), Real.exp_neg]
    apply (inv_mul_le_iff₀ (Real.exp_pos _)).mpr
    simpa only [v, ← heq] using hx
  · intro W
    simp_rw [hin]
    exact (Real.measurable_exp.comp (f.contMDiff.continuous.measurable.div_const 2).neg).mul
      (hm.stronglyMeasurable_mk.measurable.inner (F.measurable_coords W))
  · intro W hW
    let W' : D := ⟨W, tsupport W, hW, subset_univ _,
      fun _ hx => image_eq_zero_of_notMem_tsupport hx⟩
    let T := dirichletTestLaplacian g (-f) W'
    refine (integral_congr_ae ?_).trans (hsol W')
    have ht := (F.weightedCoords_memLp f T.val (dirichletTestFields_hasCompactSupport T)).coeFn_toLp
    filter_upwards [ht, hm.ae_eq_mk] with x hx heq
    change _ = inner ℝ (v₀ x) (F.valueL2 f T x)
    rw [heq, MeasurableTangentFrame.valueL2, hx, real_inner_smul_right, hin,
      show T.val x = weightedVectorLaplacian g (-f) W x from
        weightedVectorLaplacianSection_apply g _ W x,
      ← mul_assoc, ← Real.exp_add, show f x + -(f x / 2) = f x / 2 by ring]
  · intro p Ω hΩ hK hs χ hχ hone X hX Y
    obtain ⟨T, hT, hTv, -⟩ := hloc χ hχ
    obtain ⟨w, -⟩ := graph_component_memW1p F f p hΩ hK hs Y X hX hT
    apply (MemW1p_congr_ae hΩ _).mp w.memW1p
    have hval := chartRestrictionLp_coeFn g p hΩ.measurableSet hK hs 2 (componentL2 F f Y T.1)
    have hcomp := (componentL2_ae F f Y T.1)
    have hrep : componentL2 F f Y T.1 =ᵐ[μ] fun x =>
        χ x * g.inner x (V x) (Y.val x) := by
      filter_upwards [hcomp, hTv, hm.ae_eq_mk] with x hc ht heq
      rw [hc, ht, real_inner_smul_right, hin, heq, real_inner_comm]
      ring
    have hh := ae_chartInverse_of_ae g p hΩ.measurableSet hK hs hrep
    filter_upwards [hval, hh, ae_restrict_mem hΩ.measurableSet] with z h1 h2 hz
    refine h1.trans (h2.trans ?_)
    change χ (componentChartInverse p z) * _ = _
    rw [hone z hz, one_mul]
    rfl

/-- The Sobolev solution for arbitrary smooth data on a proper normalized soliton. -/
theorem NormalizedSmoothSoliton.exists_sobolev_distributional_field
    (h : NormalizedSmoothSoliton g f) (Q : Vec) {a e B : ℝ}
    (he : 0 < e) (ha : 2 * (1 + e) ≤ a) (hB : 0 < B)
    (hQ : ∀ x, Real.sqrt (g.inner x (Q x) (Q x)) ≤ B * (a + f x) ^ (-e - 1)) :
    ∃ V : (x : M) → TangentSpace I₄ x,
      (∀ᵐ x ∂μ, Real.sqrt (g.inner x (V x) (V x)) ≤ (4 * B / e) * (a + f x) ^ (-e)) ∧
      (∀ W : Vec, Measurable (fun x => g.inner x (V x) (W x))) ∧
      (∀ W : Vec, HasCompactSupport W →
        (∫ x, Real.exp (f x) * g.inner x (V x) (weightedVectorLaplacian g (-f) W x) ∂μ) =
          ∫ x, Real.exp (f x) * g.inner x (Q x) (W x) ∂μ) ∧
      ∀ (p : M) (Ω : Set V₄), IsOpen Ω → IsCompact (closure Ω) →
        closure Ω ⊆ componentChartTarget p → ∀ (χ : C^∞⟮I₄, M; ℝ⟯),
        HasCompactSupport χ → (∀ z ∈ Ω, χ (componentChartInverse p z) = 1) →
        ∀ (X : ι → D), (∀ z ∈ Ω, ∀ i, (X i).val (componentChartInverse p z) =
          chartBasisVecFiber (I := I₄) p i (componentChartInverse p z)) → ∀ Y : D,
          DeGiorgi.MemW1p 2 (fun z => let x := componentChartInverse p z
            g.inner x (V x) (Y.val x)) Ω := by
  let _ := h.1
  exact h.toChart.exists_sobolev_distributional_field (PowerSource.ofNormalized h Q) he ha hB hQ

end BryantBlueprint
