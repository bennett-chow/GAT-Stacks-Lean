/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDirichletBianchi
import RicciFlow.Geometry.Flow.RicciFlow.NativeRowFisher

/-! # First energy convergence in the Dirichlet variation -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- Fixed-domain passage from convergence of the total first energy and
almost-everywhere convergence of the first jets. -/
def nativeDirichletEnergyLimitContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  ∀ (ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (a : ℝ), IsCompact (domain ρ a) →
    let μ := (riemannianVolumeMeasure 𝓘(ℝ, E) M g).restrict (domain ρ a)
    let T := fun (f : M → ℝ) x => f x ^ 2 + normGradSqFun g f x
    let R := metricScalarAt g
    let C := fun x => R x ^ 2 / 2 + tensorSq g (ricciBilinear g) x
    let W := fun (f : M → ℝ) x => 2 * ricciTensor g x (gradFun g f x) (gradFun g f x) -
      R x * normGradSqFun g f x
    ∀ (u : M → ℝ) (v : ℕ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯), Integrable (T u) μ →
    Tendsto (fun j => ∫ x, T (v j) x ∂μ) atTop (𝓝 (∫ x, T u x ∂μ)) →
    (∀ᵐ x ∂μ, Tendsto (fun j => v j x) atTop (𝓝 (u x)) ∧
      Tendsto (fun j => gradFun g (v j) x) atTop (𝓝 (gradFun g u x))) →
    Integrable (W u) μ ∧ Integrable (fun x => u x ^ 2 * C x) μ ∧
    Tendsto (fun j => ∫ x, W (v j) x ∂μ) atTop (𝓝 (∫ x, W u x ∂μ)) ∧
    Tendsto (fun j => ∫ x, v j x ^ 2 * C x ∂μ) atTop (𝓝 (∫ x, u x ^ 2 * C x ∂μ))

open DifferentialGeometry.Geometry DifferentialGeometry.Tensor0SBundle
open private frame_orthonormal from RicciFlow.Geometry.Operator.KahlerDirichletHessian

private lemma signed_limit {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {G : ℕ → X → ℝ} {g : X → ℝ} (hi : ∀ n, Integrable (G n) μ) (hg : Integrable g μ)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => G n x) atTop (𝓝 (g x)))
    (hm : Tendsto (fun n => ∫ x, G n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)))
    {F : ℕ → X → ℝ} {f : X → ℝ} (hj : ∀ n, Integrable (F n) μ)
    (hf : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hb : ∀ n, ∀ᵐ x ∂μ, |F n x| ≤ G n x) :
    Integrable f μ ∧ Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  have h : ∀ᵐ x ∂μ, |f x| ≤ g x := by
    filter_upwards [ht, hf, ae_all_iff.mpr hb] with x hx hy hz
    exact le_of_tendsto_of_tendsto' hy.abs hx hz
  have hfi : Integrable f μ :=
    hg.mono' (aestronglyMeasurable_of_tendsto_ae (f := F) atTop
      (fun n => (hj n).aestronglyMeasurable) hf) (by simpa only [Real.norm_eq_abs] using h)
  let A := fun n x => G n x + g x - |F n x - f x|
  have ha (n : ℕ) : Integrable (A n) μ := ((hi n).add hg).sub ((hj n).sub hfi).abs
  let L := fun n x => min (A n x) (g x + g x)
  have hL (n : ℕ) : Integrable (L n) μ := (ha n).inf (hg.add hg)
  have hl : Tendsto (fun n => ∫ x, L n x ∂μ) atTop (𝓝 (∫ x, g x + g x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => g x + g x)
      (fun n => (hL n).aestronglyMeasurable) (hg.add hg)
    · intro n
      filter_upwards [h, hb n] with x hx hy
      have hn : 0 ≤ A n x := sub_nonneg.mpr ((abs_sub _ _).trans (add_le_add hy hx))
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ L n x from le_min hn
        (add_nonneg ((abs_nonneg _).trans hx) ((abs_nonneg _).trans hx)))]
      exact min_le_right _ _
    filter_upwards [ht, hf] with x hx hy
    have hh := ((hx.add_const (g x)).sub (hy.sub_const (f x)).abs).min
      (tendsto_const_nhds (x := g x + g x))
    simpa only [sub_self, abs_zero, sub_zero, min_self] using hh
  rw [integral_add hg hg] at hl
  have hu := (hm.add_const (∫ x, g x ∂μ)).sub hl
  rw [sub_self] at hu
  have h₀ : Tendsto (fun n => ∫ x, |F n x - f x| ∂μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
    intro n
    have hh := integral_mono (hL n) (ha n) (fun _ => min_le_left _ _)
    unfold A at hh
    have hk : Integrable (fun x => G n x + g x) μ := (hi n).add hg
    have hs : Integrable (fun x => |F n x - f x|) μ := ((hj n).sub hfi).abs
    rw [integral_sub hk hs, integral_add (hi n) hg] at hh
    exact le_sub_comm.mp hh
  refine ⟨hfi, ?_⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₀
    (fun _ => norm_nonneg _) ?_
  intro n
  dsimp only
  rw [← integral_sub (hj n) hfi, Real.norm_eq_abs]
  exact abs_integral_le_integral_abs

omit [SigmaCompactSpace M] in
private lemma ricci_square (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M) :
    normSq0S g x 2 (metricRicciAt g x) = tensorSq g (ricciBilinear g) x := by
  let e := smoothOrthoFrameBasis g x
  have hinv := metricInverseInBasis_of_orthonormal g e (frame_orthonormal g x)
  change inner02 g x (metricRicciAt g x) (metricRicciAt g x) = _
  rw [inner02_eq_coord_direct g x e _ hinv]
  unfold tensorSq tensorPair
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (by
    intro k _ hk
    simp [identityInvMetric, diagonalInvMetric, Ne.symm hk])]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (by
    intro l _ hl
    simp [identityInvMetric, diagonalInvMetric, Ne.symm hl])]
  simp only [identityInvMetric, diagonalInvMetric, ite_true, one_mul,
    metricRicciAt_apply_eq_ricciTensor]
  rfl

omit [SigmaCompactSpace M] in
private lemma ricci_cost (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M)
    (Y : TangentSpace 𝓘(ℝ, E) x) :
    |2 * ricciTensor g x Y Y - metricScalarAt g x * g.inner x Y Y| ≤
      (2 * (Module.finrank ℝ E * Real.sqrt (tensorSq g (ricciBilinear g) x)) +
        |metricScalarAt g x|) * g.inner x Y Y := by
  have h := tensor02_quadForm_abs_le_normSq0S g (metricRicciAt g x) Y
  rw [metricRicciAt_apply_eq_ricciTensor, ricci_square] at h
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2), abs_mul,
    abs_of_nonneg (metric_inner_self_nonneg g x Y), add_mul, mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left h zero_le_two) le_rfl

private lemma quad_tendsto {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : F →L[ℝ] F →L[ℝ] ℝ) {Y : ℕ → F} {y : F}
    (hy : Tendsto Y atTop (𝓝 y)) :
    Tendsto (fun i => A (Y i) (Y i)) atTop (𝓝 (A y y)) := by
  have hc : Continuous (fun w => A w w) := A.continuous.clm_apply continuous_id
  exact (hc.tendsto y).comp hy

/-- The fixed compact domain may enter the domination argument but the limiting
integrals use the original tensors, with no constant in their statements. -/
theorem native_dirichlet_energy_limit (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    nativeDirichletEnergyLimitContract g := by
  intro ρ a hc μ T R C W u v hi ht hj
  let ν := riemannianVolumeMeasure 𝓘(ℝ, E) M g
  let : IsFiniteMeasureOnCompacts ν := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let S := tensorSq g (ricciBilinear g)
  let D := fun x => 2 * (Module.finrank ℝ E * Real.sqrt (S x)) + |R x|
  have hR : Continuous R := (metricScalar_smooth g).continuous
  have hS : Continuous S := (tensorSq_ricci_smooth g).continuous
  have hC : Continuous C := ((hR.pow 2).div_const 2).add hS
  have hD : Continuous D := (continuous_const.mul (continuous_const.mul hS.sqrt)).add hR.abs
  obtain ⟨K, hk⟩ := hc.exists_bound_of_continuousOn (hD.max hC).continuousOn
  have hbound (x : M) (hx : x ∈ domain ρ a) : D x ≤ K ∧ C x ≤ K := by
    apply max_le_iff.mp
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hk x hx)
  have hn (x : M) : 0 ≤ C x :=
    add_nonneg (div_nonneg (sq_nonneg _) zero_le_two) (tensorSq_nonneg _ _ _)
  have hq (f : M → ℝ) (x : M) : 0 ≤ normGradSqFun g f x := metric_inner_self_nonneg g x _
  have hT (j : ℕ) : Integrable (T (v j)) μ :=
    (((v j).contMDiff.continuous.pow 2).add (normGradSqFun_continuous g
      (v j).contMDiff)).continuousOn.integrableOn_compact (μ := ν) hc
  have ht' : ∀ᵐ x ∂μ, Tendsto (fun j => K * T (v j) x) atTop (𝓝 (K * T u x)) := by
    filter_upwards [hj] with x hx
    exact ((hx.1.pow 2).add (quad_tendsto (g.inner x) hx.2)).const_mul K
  have hm : Tendsto (fun j => ∫ x, K * T (v j) x ∂μ) atTop (𝓝 (∫ x, K * T u x ∂μ)) := by
    simp only [integral_const_mul]
    exact ht.const_mul K
  have hw (j : ℕ) : Integrable (W (v j)) μ := by
    have hy := (gradG g (v j)).contMDiff
    have h : Continuous (W (v j)) :=
      (continuous_const.mul (ricciTensor_pairing_contMDiff g hy hy).continuous).sub
        (hR.mul (normGradSqFun_continuous g (v j).contMDiff))
    exact h.continuousOn.integrableOn_compact (μ := ν) hc
  have hw' : ∀ᵐ x ∂μ, Tendsto (fun j => W (v j) x) atTop (𝓝 (W u x)) := by
    filter_upwards [hj] with x hx
    exact ((quad_tendsto (ricciTensor g x) hx.2).const_mul 2).sub
      ((quad_tendsto (g.inner x) hx.2).const_mul (R x))
  obtain ⟨hw₁, hw₂⟩ := signed_limit (fun j => (hT j).const_mul K)
    (hi.const_mul K) ht' hm hw hw' (by
      intro j
      filter_upwards [ae_restrict_mem (μ := ν) hc.measurableSet] with x hx
      obtain ⟨hd, he⟩ := hbound x hx
      exact (ricci_cost g x (gradFun g (v j) x)).trans (mul_le_mul hd
        (le_add_of_nonneg_left (sq_nonneg _)) (hq _ _) ((hn x).trans he)))
  have hb (j : ℕ) : Integrable (fun x => v j x ^ 2 * C x) μ :=
    (((v j).contMDiff.continuous.pow 2).mul hC).continuousOn.integrableOn_compact (μ := ν) hc
  have hb' : ∀ᵐ x ∂μ, Tendsto (fun j => v j x ^ 2 * C x) atTop (𝓝 (u x ^ 2 * C x)) :=
    hj.mono fun x hx => (hx.1.pow 2).mul_const (C x)
  obtain ⟨hb₁, hb₂⟩ := signed_limit (fun j => (hT j).const_mul K)
    (hi.const_mul K) ht' hm hb hb' (by
      intro j
      filter_upwards [ae_restrict_mem (μ := ν) hc.measurableSet] with x hx
      have he := (hbound x hx).2
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (hn x)), mul_comm]
      exact mul_le_mul he (le_add_of_nonneg_right (hq _ _)) (sq_nonneg _) ((hn x).trans he))
  exact ⟨hw₁, hb₁, hw₂, hb₂⟩

end DifferentialGeometry.PDE.RicciFlow
end
