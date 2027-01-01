/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarH1Projection
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Weak compactness of the native scalar H¹ completion

A bounded native scalar H¹ sequence with a strong scalar L² limit has a unique
native preimage and a weakly convergent subsequence. The native norm and its
Dirichlet defect satisfy lower bounds using the original sequence's liminf.

Weak compactness is applied only in the closed separable span of the sequence.
The subsequence is first chosen to realize the original squared-norm liminf.
-/

noncomputable section
open Filter
open scoped Topology NNReal InnerProductSpace RealInnerProductSpace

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

open Bundle Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
/-- Use the native Borel structure for actual-volume scalar integration. -/
private local instance : MeasurableSpace M := borel M
/-- The chosen measurable structure is the Borel structure. -/
private local instance : BorelSpace M := ⟨rfl⟩

/-- Bounded native scalar H¹ sequences with a strong scalar L² limit admit a unique
native limit and a weakly converging subsequence, with sharp lower energy bounds. -/
theorem scalarH1_weak_subsequence_of_tendsto_L2
    (g : SmoothRiemannianMetric I M) (s : ℕ → TensorH1Compl g 0 0)
    (u : Lp ℝ 2 (riemannianVolumeMeasure I M g)) (R : ℝ≥0)
    (hs : ∀ n, ‖s n‖ ≤ (R : ℝ))
    (hu : Tendsto (fun n => scalarH1ToL2 g (s n)) atTop (𝓝 u)) :
    ∃ (a : TensorH1Compl g 0 0) (φ : ℕ → ℕ),
      StrictMono φ ∧ scalarH1ToL2 g a = u ∧
      (∀ c : TensorH1Compl g 0 0, scalarH1ToL2 g c = u → c = a) ∧
      (∀ l : TensorH1Compl g 0 0 →L[ℝ] ℝ,
        Tendsto (fun n => l (s (φ n))) atTop (𝓝 (l a))) ∧
      ‖a‖ ≤ (R : ℝ) ∧
      ‖a‖ ^ 2 ≤ Filter.liminf (fun n => ‖s n‖ ^ 2) atTop ∧
      ‖a‖ ^ 2 - ‖u‖ ^ 2 ≤
        Filter.liminf
          (fun n => ‖s n‖ ^ 2 - ‖scalarH1ToL2 g (s n)‖ ^ 2) atTop := by
  have hnorm0 (n : ℕ) : 0 ≤ ‖s n‖ ^ 2 := sq_nonneg _
  have hnormR (n : ℕ) : ‖s n‖ ^ 2 ≤ (R : ℝ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hs n) 2
  have hnlo : IsBoundedUnder (· ≥ ·) atTop (fun n => ‖s n‖ ^ 2) :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall hnorm0)
  have hnhi : IsBoundedUnder (· ≤ ·) atTop (fun n => ‖s n‖ ^ 2) :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall hnormR)
  obtain ⟨ψ, hψ, hψlim⟩ :=
    (MapClusterPt.liminf hnhi.isCoboundedUnder_ge hnlo).tendsto_subseq
  obtain ⟨a, θ, hθ, haR, hweak⟩ :=
    hilbert_weak_subsequence (fun n => s (ψ n)) R (fun n => hs (ψ n))
  let φ := ψ ∘ θ
  have hφ : StrictMono φ := hψ.comp hθ
  have hja : scalarH1ToL2 g a = u := by
    apply ext_inner_left ℝ
    intro v
    have hw := hweak ((innerSL ℝ v).comp (scalarH1ToL2 g))
    have ht := ((innerSL ℝ v).continuous.tendsto u).comp (hu.comp hφ.tendsto_atTop)
    exact tendsto_nhds_unique hw ht
  have hsq : Tendsto (fun n => ‖s (φ n)‖ ^ 2) atTop
      (𝓝 (Filter.liminf (fun n => ‖s n‖ ^ 2) atTop)) :=
    hψlim.comp hθ.tendsto_atTop
  have hainner : Tendsto (fun n => ⟪a, s (φ n)⟫_ℝ) atTop (𝓝 (‖a‖ ^ 2)) := by
    simpa only [innerSL_apply_apply, real_inner_self_eq_norm_sq, φ, Function.comp_def] using
      hweak (innerSL ℝ a)
  have hpoint (n : ℕ) : 2 * ⟪a, s (φ n)⟫_ℝ ≤ ‖a‖ ^ 2 + ‖s (φ n)‖ ^ 2 := by
    have h := sq_nonneg ‖a - s (φ n)‖
    rw [norm_sub_sq_real] at h
    linarith
  have halower : ‖a‖ ^ 2 ≤ Filter.liminf (fun n => ‖s n‖ ^ 2) atTop := by
    have h := le_of_tendsto_of_tendsto' (hainner.const_mul 2)
      (tendsto_const_nhds.add hsq) hpoint
    linarith
  have hj0 (n : ℕ) : 0 ≤ ‖scalarH1ToL2 g (s n)‖ ^ 2 := sq_nonneg _
  have hjle (n : ℕ) : ‖scalarH1ToL2 g (s n)‖ ^ 2 ≤ ‖s n‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_scalarH1ToL2_apply_le g (s n)) 2
  have hjR (n : ℕ) : ‖scalarH1ToL2 g (s n)‖ ^ 2 ≤ (R : ℝ) ^ 2 :=
    (hjle n).trans (hnormR n)
  have hd0 (n : ℕ) : 0 ≤ ‖s n‖ ^ 2 - ‖scalarH1ToL2 g (s n)‖ ^ 2 :=
    sub_nonneg.mpr (hjle n)
  have hdR (n : ℕ) : ‖s n‖ ^ 2 - ‖scalarH1ToL2 g (s n)‖ ^ 2 ≤ (R : ℝ) ^ 2 :=
    (sub_le_self _ (hj0 n)).trans (hnormR n)
  have hjlo : IsBoundedUnder (· ≥ ·) atTop
      (fun n => ‖scalarH1ToL2 g (s n)‖ ^ 2) :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall hj0)
  have hjhi : IsBoundedUnder (· ≤ ·) atTop
      (fun n => ‖scalarH1ToL2 g (s n)‖ ^ 2) :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall hjR)
  have hdlo : IsBoundedUnder (· ≥ ·) atTop
      (fun n => ‖s n‖ ^ 2 - ‖scalarH1ToL2 g (s n)‖ ^ 2) :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall hd0)
  have hdhi : IsBoundedUnder (· ≤ ·) atTop
      (fun n => ‖s n‖ ^ 2 - ‖scalarH1ToL2 g (s n)‖ ^ 2) :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall hdR)
  have hdefect : ‖a‖ ^ 2 - ‖u‖ ^ 2 ≤ Filter.liminf
      (fun n => ‖s n‖ ^ 2 - ‖scalarH1ToL2 g (s n)‖ ^ 2) atTop := by
    have h := liminf_add_le hjlo hjhi hdlo hdhi.isCoboundedUnder_ge
    have heq : (fun n => ‖scalarH1ToL2 g (s n)‖ ^ 2 +
        (‖s n‖ ^ 2 - ‖scalarH1ToL2 g (s n)‖ ^ 2)) =
        (fun n => ‖s n‖ ^ 2) := by funext n; ring
    change Filter.liminf (fun n => ‖scalarH1ToL2 g (s n)‖ ^ 2 +
      (‖s n‖ ^ 2 - ‖scalarH1ToL2 g (s n)‖ ^ 2)) atTop ≤ _ at h
    rw [heq, (hu.norm.pow 2).limsup_eq] at h
    linarith
  exact ⟨a, φ, hφ, hja,
    fun c hc => scalarH1ToL2_injective g (hc.trans hja.symm), hweak, haR, halower, hdefect⟩
end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
