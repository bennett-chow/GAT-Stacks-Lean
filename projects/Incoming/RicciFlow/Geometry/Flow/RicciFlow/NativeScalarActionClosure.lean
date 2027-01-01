/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeReverseAction
import DifferentialGeometry.Analysis.InnerProductSpace.WeakCompactness

/-! # Lower semicontinuity for a moving scalar energy -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Only the approximating action and the error need time control.
At each time the limiting class is taken in its own physical Hilbert space. -/
def nativeScalarActionClosureContract (g : ℝ → SmoothRiemannianMetric I M) : Prop :=
  let μ := fun t => riemannianVolumeMeasure I M (g t)
  ∀ (τ : Measure ℝ) (A : ℝ) (k : ∀ t, Lp ℝ 2 (μ t)),
    (∀ ε : ℝ, 0 < ε → ∃ G : ℝ → ℝ, Integrable G τ ∧ (∀ t, 0 ≤ G t) ∧
      2 * (∫ r, G r ∂τ) ≤ A ∧
      ∀ᵐ t ∂τ, ∃ v : TensorH1Compl (g t) 0 0,
        ‖scalarH1ToL2 (g t) v - k t‖ ^ 2 ≤ ε ∧ scalarMinimalEnergy (g t) v v ≤ G t) →
    ∃ L : ℝ → ℝ, Integrable L τ ∧ (∀ t, 0 ≤ L t) ∧ 2 * (∫ r, L r ∂τ) ≤ A ∧
      ∀ᵐ t ∂τ, ∃ v : TensorH1Compl (g t) 0 0,
        scalarH1ToL2 (g t) v = k t ∧ scalarMinimalEnergy (g t) v v ≤ L t

private lemma action_lift {U Y : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [CompleteSpace U] [TopologicalSpace.SeparableSpace U]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (j : U →L[ℝ] Y) (u : ℕ → U) (k : Y) {b : ℕ → ℝ} {B : ℝ}
    (hk : Tendsto (fun n => j (u n)) atTop (𝓝 k)) (hb : Tendsto b atTop (𝓝 B))
    (he : ∀ n, ‖u n‖ ^ 2 ≤ ‖j (u n)‖ ^ 2 + b n) :
    ∃ v : U, j v = k ∧ ‖v‖ ^ 2 ≤ ‖k‖ ^ 2 + B := by
  have hl := (hk.norm.pow 2).add hb
  obtain ⟨C, hC⟩ := hl.bddAbove_range
  have hu (n : ℕ) : ‖u n‖ ≤ Real.sqrt C := by
    have hn : ‖u n‖ ^ 2 ≤ C := (he n).trans (hC (mem_range_self n))
    exact (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans hn)).mpr hn
  obtain ⟨φ, v, hφ, hv⟩ :=
    Analysis.InnerProductSpace.exists_weakly_convergent_subsequence_of_norm_bounded u hu
  refine ⟨v, ?_, ?_⟩
  · apply ext_inner_right ℝ
    intro z
    have hv' := hv (j.adjoint z)
    simp only [ContinuousLinearMap.adjoint_inner_right] at hv'
    exact tendsto_nhds_unique hv' ((hk.comp hφ.tendsto_atTop).inner tendsto_const_nhds)
  have hle : 2 * ⟪v, v⟫_ℝ - ‖v‖ ^ 2 ≤ ‖k‖ ^ 2 + B := by
    refine le_of_tendsto_of_tendsto' (((hv v).const_mul 2).sub_const (‖v‖ ^ 2))
      (hl.comp hφ.tendsto_atTop) fun n => le_trans ?_ (he (φ n))
    have h := sq_nonneg ‖u (φ n) - v‖
    rw [norm_sub_sq_real] at h
    linarith only [h]
  rw [real_inner_self_eq_norm_sq] at hle
  linarith only [hle]

private lemma action_fatou (τ : Measure ℝ) {A : ℝ} (G : ℕ → ℝ → ℝ)
    (hi : ∀ n, Integrable (G n) τ) (hn : ∀ n t, 0 ≤ G n t)
    (hb : ∀ n, 2 * (∫ t, G n t ∂τ) ≤ A) :
    ∃ L : ℝ → ℝ, Integrable L τ ∧ (∀ t, 0 ≤ L t) ∧ 2 * (∫ r, L r ∂τ) ≤ A ∧
      ∀ᵐ t ∂τ, ∃ σ : ℕ → ℕ, Tendsto σ atTop atTop ∧
        Tendsto (fun j => G (σ j) t) atTop (𝓝 (L t)) := by
  let u := fun n t => ENNReal.ofReal (G n t)
  let l := fun t => liminf (fun n => u n t) atTop
  have hm (n : ℕ) : AEMeasurable (u n) τ := (hi n).aemeasurable.ennreal_ofReal
  have hl : AEMeasurable l τ := AEMeasurable.liminf hm
  have hA : 0 ≤ A / 2 := by
    have h₀ := integral_nonneg (μ := τ) (f := G 0) (hn 0)
    linarith only [h₀, hb 0]
  have hlim : (∫⁻ t, l t ∂τ) ≤ ENNReal.ofReal (A / 2) := by
    refine (lintegral_liminf_le' (u := atTop) hm).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_))
    unfold u
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ (hn n))]
    apply ENNReal.ofReal_le_ofReal
    linarith only [hb n]
  have hfin := (hlim.trans_lt ENNReal.ofReal_lt_top).ne
  have hgood := ae_lt_top' hl hfin
  refine ⟨fun t => (l t).toReal, integrable_toReal_of_lintegral_ne_top hl hfin,
    fun _ => ENNReal.toReal_nonneg, ?_, ?_⟩
  · rw [integral_toReal hl hgood]
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlim
    rw [ENNReal.toReal_ofReal hA] at h
    linarith only [h]
  filter_upwards [hgood] with t ht
  obtain ⟨σ, he, hs⟩ := exists_seq_tendsto_liminf (u := fun n => u n t) (f := atTop)
  refine ⟨σ, hs, ?_⟩
  simpa only [Function.comp_def, u, ENNReal.toReal_ofReal (hn _ _)] using
    (ENNReal.tendsto_toReal ht.ne).comp he

/-- First intersect countably many full sets of times. Only then choose
a subsequence at the fixed time in its own physical Hilbert space. -/
theorem native_scalar_action_closure (g : ℝ → SmoothRiemannianMetric I M) :
    nativeScalarActionClosureContract g := by
  unfold nativeScalarActionClosureContract
  intro μ τ A k h
  let δ := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hd : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose G hi hn hb hv using fun n => h (δ n) (by unfold δ; positivity)
  obtain ⟨L, hL, hpos, hA, hh⟩ := action_fatou τ G hi hn hb
  refine ⟨L, hL, hpos, hA, ?_⟩
  filter_upwards [ae_all_iff.mpr hv, hh] with t ht hh'
  obtain ⟨σ, hs, he⟩ := hh'
  choose v hdv hG using ht
  let j := scalarH1ToL2 (g t)
  have hu : Tendsto (fun n => j (v n)) atTop (𝓝 (k t)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hl := squeeze_zero (fun n => sq_nonneg _) hdv hd
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hl.sqrt
  let : TopologicalSpace.SeparableSpace (TensorH1Compl (g t) 0 0) :=
    (exists_dense_scalarH1CountableCore (g t)).1
  obtain ⟨w, hw, hw'⟩ := action_lift j (fun i => v (σ i)) (k t) (hu.comp hs) he
    (fun i => by
      rw [← norm_scalarH1ToL2_sq_add_scalarMinimalEnergy]
      exact add_le_add_right (hG (σ i)) _)
  refine ⟨w, hw, ?_⟩
  rw [← norm_scalarH1ToL2_sq_add_scalarMinimalEnergy, show scalarH1ToL2 (g t) w = _ from hw]
    at hw'
  exact le_of_add_le_add_left hw'

end DifferentialGeometry.PDE.RicciFlow
end
