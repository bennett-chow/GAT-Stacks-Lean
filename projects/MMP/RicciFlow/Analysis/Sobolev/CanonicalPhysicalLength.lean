/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.NativeCompactCoordinateCoframe
import RicciFlow.Analysis.Sobolev.MovingVectorL2Excess
import RicciFlow.Analysis.Sobolev.ScalarH1Multiplier
import RicciFlow.Analysis.Sobolev.VectorH1Multiplier
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Recovering the moving physical length from exact scalar pairings -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology InnerProductSpace ENNReal BigOperators
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Compact gradient tests identify the physical length after the actual metric transport. -/
def physicalLengthOfScalarContract (q g : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q g C) : Prop :=
  ∀ (u : TensorL2 1 0 q) (Y : ∀ x : M, TangentSpace I x),
    (∀ ψ : C^∞⟮I, M; ℝ⟯, HasCompactSupport ψ →
      ∀ (B : ℝ) (hB : 0 ≤ B)
        (hd : ∀ x, Real.sqrt (q.inner x (gradFun q ψ x) (gradFun q ψ x)) ≤ B),
      (fun x => q.inner x (gradFun q ψ x) (Y x)) =ᵐ[riemannianVolumeMeasure I M q]
        vectorL2GradientContraction q ψ ψ.contMDiff B hB hd u) →
    let N := (VectorPhysicalNorm.exists_unique_physical_vector_norm g).choose
    (fun x => Real.sqrt (g.inner x (Y x) (Y x))) =ᵐ[riemannianVolumeMeasure I M g]
      N (vectorL2MetricEquiv q g hb u)

/-- A smooth density dominated almost everywhere by a positive row gives a pointwise unit ball. -/
def physicalQuotientBoundContract (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (ρ : M → ℝ), Continuous ρ →
    (∀ x, 0 < ρ x) →
    (∀ᵐ x ∂riemannianVolumeMeasure I M g, Real.sqrt (g.inner x (Y x) (Y x)) ≤ ρ x) →
    ∀ x, Real.sqrt (g.inner x (Y x) (Y x)) ≤ ρ x ∧
      g.inner x ((ρ x)⁻¹ • Y x) ((ρ x)⁻¹ • Y x) ≤ 1

private lemma finite_subsequence {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {ι : Type*} (s : Finset ι) (f : ι → ℕ → Lp ℝ 2 μ) (a : ι → Lp ℝ 2 μ)
    (h : ∀ i, Tendsto (f i) atTop (𝓝 (a i))) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ᵐ x ∂μ, ∀ i ∈ s, Tendsto (fun n => f i (σ n) x) atTop (𝓝 (a i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, ae_of_all _ fun x i hi => (Finset.notMem_empty i hi).elim⟩
  | @insert i s _ ih =>
    obtain ⟨σ, hσ, ht⟩ := ih
    obtain ⟨τ, hτ, hi⟩ :=
      (tendstoInMeasure_of_tendsto_Lp ((h i).comp hσ.tendsto_atTop)).exists_seq_tendsto_ae
    refine ⟨σ ∘ τ, hσ.comp hτ, ?_⟩
    filter_upwards [ht, hi] with x hx hix
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hix
    · exact (hx j hj).comp hτ.tendsto_atTop

omit [I.Boundaryless] in
/-- Recover the pointwise unit bound using continuity and full support. -/
theorem physical_quotient_bound (g : SmoothRiemannianMetric I M) :
    physicalQuotientBoundContract g := by
  intro Y ρ hρ hp he x
  let μ := riemannianVolumeMeasure I M g
  let _ : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  let f := fun y => Real.sqrt (g.inner y (Y y) (Y y))
  have hf : Continuous f := (contMDiff_g_inner_of_smooth_sections g Y Y).continuous.sqrt
  have hm : (fun y => max (f y) (ρ y)) =ᵐ[μ] ρ := he.mono fun y hy => max_eq_right hy
  have hx : f x ≤ ρ x := max_eq_right_iff.mp
    (congrFun (Measure.eq_of_ae_eq hm (hf.max hρ) hρ) x)
  refine ⟨hx, ?_⟩
  have hsq : g.inner x (Y x) (Y x) ≤ (ρ x) ^ 2 :=
    (Real.sqrt_le_iff.mp hx).2
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← pow_two, inv_pow, inv_mul_le_iff₀ (sq_pos_of_pos (hp x)), mul_one]
  exact hsq

private abbrev CoreField :=
  compactlySupportedSmoothTangentSections (I := I) (M := M)

private lemma coordinate_subsequence (q : SmoothRiemannianMetric I M) {n : ℕ}
    (ψ : Fin n → C^∞⟮I, M; ℝ⟯) (hc : ∀ i, HasCompactSupport (ψ i))
    (U : ℕ → CoreField (I := I) (M := M)) (u : TensorL2 1 0 q)
    (hu : Tendsto (fun j => (compactTangentTensorEquiv q (U j) : TensorL2 1 0 q)) atTop (𝓝 u))
    (Y : ∀ x : M, TangentSpace I x)
    (hid : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport φ →
      ∀ (B : ℝ) (hB : 0 ≤ B)
        (hd : ∀ x, Real.sqrt (q.inner x (gradFun q φ x) (gradFun q φ x)) ≤ B),
      (fun x => q.inner x (gradFun q φ x) (Y x)) =ᵐ[riemannianVolumeMeasure I M q]
        vectorL2GradientContraction q φ φ.contMDiff B hB hd u) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ x ∂riemannianVolumeMeasure I M q,
      ∀ i, Tendsto (fun j => q.inner x (gradFun q (ψ i) x) ((U (σ j)).val x))
        atTop (𝓝 (q.inner x (gradFun q (ψ i) x) (Y x))) := by
  choose _A B _ha hb _ha' hd using fun i =>
    exists_scalarH1Mul_bounds_of_compactSupport q (ψ i) (ψ i).contMDiff (hc i)
  let F := fun i => vectorL2GradientContraction q (ψ i) (ψ i).contMDiff (B i) (hb i) (hd i)
  let v := fun j => (compactTangentTensorEquiv q (U j) : TensorL2 1 0 q)
  obtain ⟨σ, hσ, hs⟩ := finite_subsequence Finset.univ (fun i j => F i (v j)) (fun i => F i u)
    (fun i => ((F i).continuous.tendsto _).comp hu)
  have hcore (i : Fin n) (j : ℕ) : F i (v j) =ᵐ[riemannianVolumeMeasure I M q]
      fun x => q.inner x (gradFun q (ψ i) x) ((U j).val x) := by
    dsimp only [F, v]
    rw [vectorL2GradientContraction_core]
    exact MemLp.coeFn_toLp _
  refine ⟨σ, hσ, ?_⟩
  filter_upwards [hs, ae_all_iff.mpr fun i => ae_all_iff.mpr (hcore i),
    ae_all_iff.mpr fun i => hid (ψ i) (hc i) (B i) (hb i) (hd i)] with x hx h₁ h₂
  intro i
  have he : q.inner x (gradFun q (ψ i) x) (Y x) = F i u x := h₂ i
  rw [he]
  exact (hx i (Finset.mem_univ i)).congr (fun j => h₁ i (σ j))

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] [FiniteDimensional ℝ E] in
private lemma length_convergence (g : SmoothRiemannianMetric I M) (x : M) {n : ℕ}
    (a : Fin n → TangentSpace I x → ℝ) (e : Fin n → TangentSpace I x)
    (h : ∀ v, v = ∑ i, a i v • e i) (U : ℕ → TangentSpace I x) (Y : TangentSpace I x)
    (ht : ∀ i, Tendsto (fun j => a i (U j)) atTop (𝓝 (a i Y))) :
    Tendsto (fun j => Real.sqrt (g.inner x (U j) (U j))) atTop (𝓝 (Real.sqrt (g.inner x Y Y))) := by
  have hv : Tendsto U atTop (𝓝 Y) := by
    rw [h Y]
    exact (tendsto_finsetSum _ fun i _ => (ht i).smul (tendsto_const_nhds (x := e i))).congr
      (fun j => (h (U j)).symm)
  have hc : Continuous (fun v : TangentSpace I x => g.inner x v v) :=
    (g.inner x).continuous.clm_apply continuous_id
  exact (hc.sqrt.tendsto Y).comp hv

open private volume_le from RicciFlow.Analysis.Sobolev.MovingVectorL2Excess

omit [I.Boundaryless] in
private lemma moving_length_subsequence (q g : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q g C)
    (U : ℕ → CoreField (I := I) (M := M)) (u : TensorL2 1 0 q)
    (hu : Tendsto (fun j => (compactTangentTensorEquiv q (U j) : TensorL2 1 0 q)) atTop (𝓝 u)) :
    let N := (VectorPhysicalNorm.exists_unique_physical_vector_norm g).choose
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      Tendsto (fun j => Real.sqrt (g.inner x ((U (σ j)).val x) ((U (σ j)).val x)))
        atTop (𝓝 (N (vectorL2MetricEquiv q g hb u) x)) := by
  intro N
  let F := vectorL2MetricEquiv q g hb
  let v := fun j => (compactTangentTensorEquiv q (U j) : TensorL2 1 0 q)
  have hn := (VectorPhysicalNorm.exists_unique_physical_vector_norm g).choose_spec.1
  have ht : Tendsto (fun j => N (F (v j))) atTop (𝓝 (N (F u))) :=
    (hn.1.continuous.tendsto _).comp ((F.continuous.tendsto _).comp hu)
  obtain ⟨σ, hσ, hs⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have he (j : ℕ) : N (F (v j)) =ᵐ[riemannianVolumeMeasure I M g]
      fun x => Real.sqrt (g.inner x ((U j).val x) ((U j).val x)) := by
    dsimp only [F, v]
    rw [vectorL2MetricEquiv_tangent]
    have hh := hn.2.1 (compactTangentTensorEquiv g (U j))
    simp only [compactTangentTensorEquiv_apply] at hh
    erw [reconstructVectorField_vectorCoreToTensor] at hh
    exact hh
  refine ⟨σ, hσ, ?_⟩
  filter_upwards [hs, ae_all_iff.mpr he] with x hx h₁
  exact hx.congr (fun j => h₁ (σ j))

omit [SigmaCompactSpace M] in
private lemma local_coordinates (q : SmoothRiemannianMetric I M) (x : M) :
    ∃ (W : Set M) (ψ : Fin (Module.finrank ℝ E) → C^∞⟮I, M; ℝ⟯),
      IsOpen W ∧ x ∈ W ∧ (∀ i, HasCompactSupport (ψ i)) ∧
      ∀ z ∈ W, ∀ v : TangentSpace I z, v = ∑ i,
        q.inner z (gradFun q (ψ i) z) v • chartBasisVecFiber (I := I) x i z := by
  let y := toEuclidean (extChartAt I x x)
  have hy : y ∈ Chart.chartTargetEuclid (I := I) x :=
    ⟨extChartAt I x x, (extChartAt I x).map_source (mem_extChartAt_source x), rfl⟩
  obtain ⟨Ω, hΩ, hxΩ, hΩs, hΩc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton : IsCompact {y}) (Chart.chartTargetEuclid_isOpen (I := I) x)
    (singleton_subset_iff.mpr hy)
  obtain ⟨Ω₀, hΩ₀, hx₀, hΩ₀Ω, _⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton : IsCompact {y}) hΩ hxΩ
  let h := native_compact_coordinate_coframe q x hΩ hΩc hΩs hΩ₀Ω
  let ξ := fun i : Fin (Module.finrank ℝ E) =>
    Chart.chartPullback I x (fun z => h.choose z * z i)
  let hξ := h.choose_spec.2.2.2.2.1
  let ψ := fun i => (⟨ξ i, (hξ i).1⟩ : C^∞⟮I, M; ℝ⟯)
  let W := (extChartAt I x).source ∩ (fun z => toEuclidean (extChartAt I x z)) ⁻¹' Ω₀
  have hw : IsOpen W :=
    isOpen_extChartAt_preimage' x (hΩ₀.preimage (toEuclidean (E := E)).continuous)
  refine ⟨W, ψ, hw, ⟨mem_extChartAt_source x, hx₀ (mem_singleton y)⟩, fun i => (hξ i).2.1, ?_⟩
  intro z hz
  have he := h.choose_spec.2.2.2.2.2.2.2 (toEuclidean (extChartAt I x z)) hz.2
  dsimp only at he
  rw [ContinuousLinearEquiv.symm_apply_apply, (extChartAt I x).left_inv hz.1] at he
  exact he

private lemma local_to_ae {A : Type*} [TopologicalSpace A] [SigmaCompactSpace A]
    [MeasurableSpace A] (μ : Measure A) (P : A → Prop)
    (h : ∀ a, ∃ W : Set A, IsOpen W ∧ a ∈ W ∧ ∀ᵐ x ∂μ, x ∈ W → P x) :
    ∀ᵐ x ∂μ, P x := by
  choose W hw hm he using h
  obtain ⟨s, hs, hcov⟩ := isLindelof_univ.elim_countable_subcover W hw
    (show (univ : Set A) ⊆ ⋃ a, W a from fun a _ => mem_iUnion.mpr ⟨a, hm a⟩)
  let : Countable s := hs.to_subtype
  filter_upwards [ae_all_iff.mpr fun a : s => he a.val] with x hx
  obtain ⟨a, ha⟩ := mem_iUnion.mp (hcov (mem_univ x))
  obtain ⟨has, hax⟩ := mem_iUnion.mp ha
  exact hx ⟨a, has⟩ hax

/-- Recover the completed moving length at a fixed clock using a finite local coframe. -/
theorem physical_length_of_scalar_identification (q g : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q g C) :
    physicalLengthOfScalarContract q g hb := by
  classical
  unfold physicalLengthOfScalarContract
  intro u Y hid N
  obtain ⟨v, hv, ht⟩ := mem_closure_iff_seq_limit.mp (denseRange_compactTangentTensorL2 q u)
  choose U hU using hv
  have hu : Tendsto (fun j => (compactTangentTensorEquiv q (U j) : TensorL2 1 0 q))
      atTop (𝓝 u) := ht.congr fun j => (hU j).symm
  obtain ⟨σ, hσ, hs⟩ := moving_length_subsequence q g hb U u hu
  apply local_to_ae
  intro a
  obtain ⟨W, ψ, hw, ha, hc, hspan⟩ := local_coordinates q a
  refine ⟨W, hw, ha, ?_⟩
  obtain ⟨τ, hτ, hψ⟩ := coordinate_subsequence q ψ hc (U ∘ σ) u (hu.comp hσ.tendsto_atTop) Y hid
  have hac := Measure.absolutelyContinuous_of_le_smul (volume_le q g hb)
  filter_upwards [hs, hac.ae_le hψ] with x hx hξ
  intro hxW
  have hy := length_convergence g x (fun i z => q.inner x (gradFun q (ψ i) x) z)
    (fun i => chartBasisVecFiber (I := I) a i x) (hspan x hxW)
    (fun j => (U (σ (τ j))).val x) (Y x) hξ
  exact tendsto_nhds_unique hy (hx.comp hτ.tendsto_atTop)

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
