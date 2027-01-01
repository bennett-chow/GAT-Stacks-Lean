/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDirichletEnergyLimit
import OriginalDirichletBianchiSources

/-! # One smooth Dirichlet sequence suffices at the weak boundary -/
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

/-- A bounded representative and a smooth Dirichlet approximation. Only
the limit requires a pointwise bound. The approximation is an input. -/
def nativeWeakDirichletVariationContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  IsKahler g →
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
    RegularLevel (E := E) ρ a → LeviNonnegative g ρ a →
    (∀ j x, ρ x = a → v j x = 0) →
    (∀ᵐ x ∂μ, ∀ Y Z : TangentSpace 𝓘(ℝ, E) x,
      Tendsto (fun j => hessFun g (v j) x Y Z) atTop (𝓝 (hessFun g u x Y Z))) →
    let H := tensorSq g (hermitianHessian g u)
    let D := fun x => (laplacian (LeviCivita g) g u x) ^ 2
    Integrable D μ →
    Tendsto (fun j => ∫ x, (ΔG g (v j) x) ^ 2 ∂μ) atTop (𝓝 (∫ x, D x ∂μ)) →
    ∀ B : ℝ, (∀ᵐ x ∂μ, |u x| ≤ B) →
    Integrable (W u) μ ∧ Integrable H μ ∧ Integrable C μ ∧
    2 * (∫ x, H x ∂μ) ≤ (∫ x, D x ∂μ) ∧
    |∫ x, W u x ∂μ| ≤ (∫ x, D x ∂μ) + B ^ 2 * ∫ x, C x ∂μ

open private time_fatou from RicciFlow.Geometry.Flow.RicciFlow.NativeRowFisher

private lemma lower_limit {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : ℕ → X → ℝ} {f : X → ℝ} (hi : ∀ j, Integrable (F j) μ)
    (hn : ∀ j x, 0 ≤ F j x) (hp : ∀ x, 0 ≤ f x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun j => F j x) atTop (𝓝 (f x)))
    {u : ℕ → ℝ} {b : ℝ} (hu : Tendsto u atTop (𝓝 b))
    (hb : ∀ j, (∫ x, F j x ∂μ) ≤ u j) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ b := by
  have hf : AEStronglyMeasurable f μ :=
    aestronglyMeasurable_of_tendsto_ae (f := F) atTop (fun j => (hi j).1) ht
  have hs : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal b := by
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (time_fatou μ F hi
      (fun j => Eventually.of_forall (hn j)) hu hb).2
    filter_upwards [ht] with x hx
    exact (ENNReal.tendsto_ofReal hx).liminf_eq.symm
  have hfi : Integrable f μ := ⟨hf, (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall hp)).mpr (hs.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall hp)] at hs
  have h₀ : 0 ≤ b := ge_of_tendsto' hu fun j => (integral_nonneg (hn j)).trans (hb j)
  exact ⟨hfi, (ENNReal.ofReal_le_ofReal_iff h₀).mp hs⟩

omit [T2Space M] [SigmaCompactSpace M] in
private lemma hermitian_limit (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (u : M → ℝ) (v : ℕ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M)
    (hh : ∀ Y Z : TangentSpace 𝓘(ℝ, E) x,
      Tendsto (fun j => hessFun g (v j) x Y Z) atTop (𝓝 (hessFun g u x Y Z))) :
    Tendsto (fun j => tensorSq g (hermitianHessian g (v j)) x)
      atTop (𝓝 (tensorSq g (hermitianHessian g u) x)) := by
  have hh' (Y Z : TangentSpace 𝓘(ℝ, E) x) :
      Tendsto (fun j => hermitianHessian g (v j) x Y Z)
        atTop (𝓝 (hermitianHessian g u x Y Z)) := by
    simp only [hermitianHessian_apply]
    exact ((hh _ _).add (hh _ _)).div_const _
  unfold tensorSq tensorPair
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (hh' _ _).mul (hh' _ _)

private lemma variable_cost (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : IsKahler g)
    (ρ v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (a : ℝ)
    (hc : IsCompact (domain ρ a)) (hr : RegularLevel (E := E) ρ a)
    (hl : LeviNonnegative g ρ a) (hv : ∀ x, ρ x = a → v x = 0) :
    let μ := (riemannianVolumeMeasure 𝓘(ℝ, E) M g).restrict (domain ρ a)
    let C := fun x => metricScalarAt g x ^ 2 / 2 + tensorSq g (ricciBilinear g) x
    let W := fun x => 2 * ricciTensor g x (gradFun g v x) (gradFun g v x) -
      metricScalarAt g x * normGradSqFun g v x
    |∫ x, W x ∂μ| ≤ (∫ x, (ΔG g v x) ^ 2 ∂μ) + ∫ x, v x ^ 2 * C x ∂μ := by
  intro μ C W
  let ν := riemannianVolumeMeasure 𝓘(ℝ, E) M g
  let : IsFiniteMeasureOnCompacts ν := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let H := tensorSq g (hermitianHessian g v)
  let Z := fun x => (ΔG g v x) ^ 2
  obtain ⟨hh, hd, _, he⟩ := (dirichletContract g hg).1 ρ v a hc hr hl hv
  change Integrable H μ at hh
  change Integrable Z μ at hd
  change (∫ x, H x ∂μ) ≤ (1 / 2 : ℝ) * ∫ x, Z x ∂μ at he
  obtain ⟨_, hF, h⟩ := native_dirichlet_bianchi g hg ρ v v a hc hr hv
  have hC : Continuous C := (((metricScalar_smooth g).continuous.pow 2).div_const 2).add
    (tensorSq_ricci_smooth g).continuous
  have h₁ : Integrable (fun x => Z x / 2 + H x) μ := (hd.div_const 2).add hh
  have h₂ : Integrable (fun x => v x ^ 2 * C x) μ :=
    ((v.contMDiff.continuous.pow 2).mul hC).continuousOn.integrableOn_compact (μ := ν) hc
  have h₃ : Integrable (fun x => Z x / 2 + H x + v x ^ 2 * C x) μ := h₁.add h₂
  change (∫ x, W x ∂μ) = _ at h
  rw [h]
  refine abs_integral_le_integral_abs.trans ((integral_mono hF.abs h₃ ?_).trans ?_)
  · intro x
    obtain ⟨hxy, hy⟩ := native_dirichlet_action g hg v x
    have ht := hy (v x)
    rw [hxy] at ht
    exact ht
  rw [integral_add h₁ h₂, integral_add (hd.div_const 2) hh, integral_div]
  exact add_le_add_left (by linarith only [he] : (∫ x, Z x ∂μ) / 2 +
    (∫ x, H x ∂μ) ≤ (∫ x, Z x ∂μ)) _

/-- Pass the two Dirichlet inequalities with one sequence and without a sup bound on it. -/
theorem native_weak_dirichlet_variation (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    nativeWeakDirichletVariationContract g := by
  intro hg ρ a hc μ T R C W u v hi ht hj hr hl hz hh H D _ hd B hb
  obtain ⟨hw, hq, hw', hq'⟩ := native_dirichlet_energy_limit g ρ a hc u v hi ht hj
  let ν := riemannianVolumeMeasure 𝓘(ℝ, E) M g
  let : IsFiniteMeasureOnCompacts ν := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hC : Continuous C := (((metricScalar_smooth g).continuous.pow 2).div_const 2).add
    (tensorSq_ricci_smooth g).continuous
  have hk : Integrable C μ := hC.continuousOn.integrableOn_compact (μ := ν) hc
  have hf (j : ℕ) := (dirichletContract g hg).1 ρ (v j) a hc hr hl (hz j)
  let A := fun j => tensorSq g (hermitianHessian g (v j))
  have ha : ∀ᵐ x ∂μ, Tendsto (fun j => A j x) atTop (𝓝 (H x)) :=
    hh.mono fun x hx => hermitian_limit g u v x hx
  obtain ⟨hi', he⟩ := lower_limit (fun j => (hf j).1)
    (fun _ _ => tensorSq_nonneg _ _ _) (fun _ => tensorSq_nonneg _ _ _) ha
    (hd.const_mul (1 / 2 : ℝ)) (fun j => (hf j).2.2.2)
  refine ⟨hw, hi', hk, ?_, ?_⟩
  · change (∫ x, H x ∂μ) ≤ 1 / 2 * ∫ x, D x ∂μ at he
    linarith only [he]
  refine (le_of_tendsto_of_tendsto' hw'.abs (hd.add hq')
    (fun j => variable_cost g hg ρ (v j) a hc hr hl (hz j))).trans ?_
  refine add_le_add_right ?_ _
  rw [← integral_const_mul]
  apply integral_mono_ae hq (hk.const_mul _)
  filter_upwards [hb] with x hx
  exact mul_le_mul_of_nonneg_right (by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2)
      (add_nonneg (div_nonneg (sq_nonneg _) zero_le_two) (tensorSq_nonneg g _ _))

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_weak_dirichlet_variation))

end DifferentialGeometry.PDE.RicciFlow
end
