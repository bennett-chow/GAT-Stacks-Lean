/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.VectorGalerkinH1Bound
import DifferentialGeometry.Analysis.InnerProductSpace.WeakCompactness
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! # Reference H1 control of actual finite vector Galerkin paths -/
noncomputable section
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology InnerProductSpace RealInnerProductSpace NNReal ENNReal
universe uV
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}

variable (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
  {c T R C B : ℝ} (hT : 0 < T)
  (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
  (hscalar : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
    -R ≤ metricScalarAt (S.family.metric (c - t)) x)
  (hb : ∀ t ∈ Icc (0 : ℝ) T,
    MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
      (S.family.metric (c - t)) C)
  (hA : ∀ t ∈ Icc (0 : ℝ) T,
    VectorConnectionBound (S.family.metric c) (S.family.metric (c - t)) B)

/-- Extract a weak subsequence inside the closed span of the given sequence. -/
private theorem hilbert_weak_subsequence
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (s : ℕ → V) (R : ℝ≥0) (hs : ∀ n, ‖s n‖ ≤ (R : ℝ)) :
    ∃ (a : V) (φ : ℕ → ℕ), StrictMono φ ∧ ‖a‖ ≤ (R : ℝ) ∧
      ∀ l : V →L[ℝ] ℝ, Tendsto (fun n => l (s (φ n))) atTop (𝓝 (l a)) := by
  let K := (Submodule.span ℝ (Set.range s)).topologicalClosure
  have hsep : TopologicalSpace.IsSeparable (K : Set V) := by
    simpa only [K, Submodule.topologicalClosure_coe] using
      (Set.countable_range s).isSeparable.span (R := ℝ) |>.closure
  let : TopologicalSpace.SeparableSpace K := hsep.separableSpace
  let t : ℕ → K := fun n => ⟨s n,
    (Submodule.span ℝ (Set.range s)).le_topologicalClosure
      (Submodule.subset_span (Set.mem_range_self n))⟩
  let z : ℕ → WeakDual ℝ K := fun n =>
    (InnerProductSpace.toDual ℝ K (t n)).toWeakDual
  have hz : ∀ n, z n ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ K) (R : ℝ) := by
    intro n
    rw [Set.mem_preimage, mem_closedBall_zero_iff]
    change ‖InnerProductSpace.toDual ℝ K (t n)‖ ≤ (R : ℝ)
    rw [(InnerProductSpace.toDual ℝ K).norm_map]
    exact hs n
  obtain ⟨w, hw, φ, hφ, hwlim⟩ :=
    (WeakDual.isSeqCompact_closedBall ℝ K (0 : StrongDual ℝ K) (R : ℝ)) hz
  let b : K := (InnerProductSpace.toDual ℝ K).symm w.toStrongDual
  let a : V := b
  refine ⟨a, φ, hφ, ?_, ?_⟩
  · have hw' : ‖w.toStrongDual‖ ≤ (R : ℝ) := by
      simpa only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] using hw
    simpa only [a, b, Submodule.norm_coe, (InnerProductSpace.toDual ℝ K).symm.norm_map]
      using hw'
  · intro l
    let q : StrongDual ℝ K := l.comp K.subtypeL
    let v : K := (InnerProductSpace.toDual ℝ K).symm q
    have heq (n : ℕ) : z n v = l (s n) := by
      calc
        z n v = ⟪t n, v⟫_ℝ := rfl
        _ = ⟪v, t n⟫_ℝ := real_inner_comm _ _
        _ = q (t n) := InnerProductSpace.toDual_symm_apply
        _ = l (s n) := rfl
    have hval : w v = l a := by
      calc
        w v = ⟪b, v⟫_ℝ := InnerProductSpace.toDual_symm_apply.symm
        _ = ⟪v, b⟫_ℝ := real_inner_comm _ _
        _ = q b := InnerProductSpace.toDual_symm_apply
        _ = l a := rfl
    simpa only [Function.comp_def, heq, hval] using
      ((WeakDual.eval_continuous v).tendsto w).comp hwlim

private lemma hilbert_weak_liminf
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (s : ℕ → V) {B : ℝ} (hB : 0 ≤ B) (hs : ∀ n, ‖s n‖ ^ 2 ≤ B) :
    ∃ (a : V) (σ : ℕ → ℕ), StrictMono σ ∧
      (∀ ℓ : V →L[ℝ] ℝ, Tendsto (fun n => ℓ (s (σ n))) atTop (𝓝 (ℓ a))) ∧
      ‖a‖ ^ 2 ≤ Filter.liminf (fun n => ‖s n‖ ^ 2) atTop ∧
      Filter.liminf (fun n => ‖s n‖ ^ 2) atTop ≤ B := by
  have hlo : IsBoundedUnder (· ≥ ·) atTop (fun n => ‖s n‖ ^ 2) :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall (fun n => sq_nonneg ‖s n‖))
  have hhi : IsBoundedUnder (· ≤ ·) atTop (fun n => ‖s n‖ ^ 2) :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall hs)
  obtain ⟨ψ, hψ, hψlim⟩ := (MapClusterPt.liminf hhi.isCoboundedUnder_ge hlo).tendsto_subseq
  let R : ℝ≥0 := ⟨Real.sqrt B, Real.sqrt_nonneg _⟩
  have hnorm (n : ℕ) : ‖s (ψ n)‖ ≤ (R : ℝ) := by
    have := hs (ψ n)
    have := Real.sq_sqrt hB
    have := Real.sqrt_nonneg B
    change ‖s (ψ n)‖ ≤ Real.sqrt B
    nlinarith [norm_nonneg (s (ψ n))]
  obtain ⟨a, θ, hθ, _, hweak⟩ := hilbert_weak_subsequence (fun n => s (ψ n)) R hnorm
  let σ := ψ ∘ θ
  have hsq : Tendsto (fun n => ‖s (σ n)‖ ^ 2) atTop
      (𝓝 (Filter.liminf (fun n => ‖s n‖ ^ 2) atTop)) := hψlim.comp hθ.tendsto_atTop
  have hainner : Tendsto (fun n => ⟪a, s (σ n)⟫_ℝ) atTop (𝓝 (‖a‖ ^ 2)) := by
    simpa only [innerSL_apply_apply, real_inner_self_eq_norm_sq, σ, Function.comp_def] using
      hweak (innerSL ℝ a)
  have hlower : ‖a‖ ^ 2 ≤ Filter.liminf (fun n => ‖s n‖ ^ 2) atTop := by
    have hp (n : ℕ) : 2*⟪a, s (σ n)⟫_ℝ ≤ ‖a‖ ^ 2 + ‖s (σ n)‖ ^ 2 := by
      have hh := sq_nonneg ‖a - s (σ n)‖
      rw [norm_sub_sq_real] at hh
      linarith
    have hh := le_of_tendsto_of_tendsto' (hainner.const_mul 2)
      (tendsto_const_nhds.add hsq) hp
    linarith
  exact ⟨a, σ, hψ.comp hθ, hweak, hlower,
    le_of_tendsto hψlim (Eventually.of_forall (fun n => hs (ψ n)))⟩

private lemma lp_square {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {μ : Measure α} (f : Lp V 2 μ) :
    (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

include hS hT hreg hscalar hb hA in
theorem exists_vectorGalerkinH1_weak_limit :
    ∃ A : ℝ, 1 ≤ A ∧
      ∀ (V : ℕ → Type uV) [∀ n, NormedAddCommGroup (V n)]
        [∀ n, InnerProductSpace ℝ (V n)] [∀ n, FiniteDimensional ℝ (V n)]
        (J : ∀ n, V n →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
        (hJ : ∀ n v, HasCompactSupport (J n v : ∀ x, TangentSpace I x))
        (hJi : ∀ n, Function.Injective (J n)) (u : TensorL2 1 0 (S.family.metric c)),
        let ν := volume.restrict (Icc (0 : ℝ) T)
        let Z := Lp (TensorH1Compl (S.family.metric c) 1 0) 2 ν
        let F := fun n => vectorGalerkinPath S (J n) (hJ n) hS (hJi n) hT hreg hscalar u
        let X := fun n t => smoothToTensorH1Compl (S.family.metric c) 1 0
          (vectorCoreToTensorH1 (S.family.metric c) (J n) (hJ n) (F n t))
        ∃ hX : ∀ n, MemLp (X n) 2 ν,
          let Y : ℕ → Z := fun n => (hX n).toLp (X n)
          ∃ (W : Z) (σ : ℕ → ℕ), StrictMono σ ∧
            (∀ ℓ : Z →L[ℝ] ℝ,
              Tendsto (fun n => ℓ (Y (σ n))) atTop (𝓝 (ℓ W))) ∧
            ‖W‖ ^ 2 ≤ Filter.liminf (fun n => ‖Y n‖ ^ 2) atTop ∧
            Filter.liminf (fun n => ‖Y n‖ ^ 2) atTop ≤ A * ‖u‖ ^ 2 := by
  obtain ⟨A, hApos, hbound⟩ := exists_vectorGalerkinH1_uniform_bound S hS hT
    hreg hscalar hb hA
  refine ⟨A, hApos, ?_⟩
  intro V instN instI instF J hJ hJi u ν Z F X
  have hX : ∀ n, MemLp (X n) 2 ν := fun n =>
    (@hbound (V n) (instN n) (instI n) (instF n) (J n) (hJ n) (hJi n) u).1
  refine ⟨hX, ?_⟩
  intro Y
  have hY (n : ℕ) : ‖Y n‖ ^ 2 ≤ A * ‖u‖ ^ 2 := by
    rw [← lp_square]
    have heq : (∫ t, ‖Y n t‖ ^ 2 ∂ν) = ∫ t, ‖X n t‖ ^ 2 ∂ν := by
      apply integral_congr_ae
      filter_upwards [(hX n).coeFn_toLp] with t ht
      rw [ht]
    rw [heq]
    exact (@hbound (V n) (instN n) (instI n) (instF n) (J n) (hJ n) (hJi n) u).2
  exact hilbert_weak_liminf Y (mul_nonneg (zero_le_one.trans hApos) (sq_nonneg _)) hY

end DifferentialGeometry.PDE.RicciFlow
