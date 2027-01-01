/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.ReversedScalarUniformEnergy
import DifferentialGeometry.Analysis.InnerProductSpace.WeakCompactness
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! # Weak compactness of constructed reversed scalar Galerkin trajectories -/
noncomputable section
open Bundle Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology InnerProductSpace NNReal ENNReal
universe uW
namespace DifferentialGeometry.PDE.RicciFlow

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

private lemma finite_projection
    {W X : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (L : W →L[ℝ] X) (u : X) :
    ∃ v : W, ‖L v‖ ^ 2 ≤ ‖u‖ ^ 2 ∧ ∀ w : W, ⟪L v - u, L w⟫_ℝ = 0 := by
  let K := LinearMap.range L.toLinearMap
  let : CompleteSpace K := FiniteDimensional.complete ℝ K
  obtain ⟨v, hv⟩ := (K.orthogonalProjectionOnto u).property
  have he : L v = K.starProjection u := hv
  refine ⟨v, ?_, ?_⟩
  · rw [he]
    exact pow_le_pow_left₀ (norm_nonneg _) (K.norm_starProjection_apply_le u) 2
  · intro w
    rw [he, ← neg_sub, inner_neg_left]
    rw [K.starProjection_inner_eq_zero u (L w) ⟨w, rfl⟩, neg_zero]

private lemma toLp_square {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {T : ℝ} (f : ℝ → X) (hf : MemLp f 2 (timeMeasure T)) :
    ‖hf.toLp f‖ ^ 2 = ∫ t, ‖f t‖ ^ 2 ∂timeMeasure T := by
  rw [← lp_square]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with t ht
  rw [ht]

private lemma initial_bound_mono {a b k t : ℝ} (h : a ≤ b) :
    a * Real.exp (k * t) ≤ b * Real.exp (k * t) :=
  mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

private local instance {M : Type*} [TopologicalSpace M] : MeasurableSpace M := borel M
private local instance {M : Type*} [TopologicalSpace M] : BorelSpace M := ⟨rfl⟩

/-- Actual physical L2 projections and scalar paths have one native H1 weak subsequence. -/
theorem exists_reversed_scalarGalerkin_weak_limit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C KS : ℝ} (hT : 0 < T) (hKS : 0 ≤ KS)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS)
    (W : ℕ → Type uW) [∀ n, NormedAddCommGroup (W n)]
    [∀ n, InnerProductSpace ℝ (W n)] [∀ n, FiniteDimensional ℝ (W n)]
    (J : ∀ n, W n →L[ℝ] TensorH1Compl (S.family.metric c) 0 0)
    (hJ : ∀ n, Function.Injective (J n))
    (u : Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric c))) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let K := Icc (0 : ℝ) T
    let pt : ℝ → K := projIcc 0 T hT.le
    let m := scalarMetricFamilyMass q g hb
    let e := scalarMetricFamilyEnergy q g hb
    let j := scalarH1ToL2 q
    let B := (Real.sqrt (C ^ Module.finrank ℝ E) * C) * (T + 1 / 2) *
      (‖u‖ ^ 2 * Real.exp (KS * T))
    ∃ γ : ∀ n, ℝ → W n,
      (∀ n,
        ‖j (J n (γ n 0))‖ ^ 2 ≤ ‖u‖ ^ 2 ∧
        (∀ v : W n, ⟪j (J n (γ n 0)) - u, j (J n v)⟫_ℝ = 0) ∧
        ContinuousOn (γ n) K ∧
        Integrable (fun r => e (pt r) (J n (γ n r)) (J n (γ n r))) (timeMeasure T) ∧
        (∀ t : K,
          m t (J n (γ n t)) (J n (γ n t)) +
            2 * (∫ r in (0 : ℝ)..(t : ℝ), e (pt r) (J n (γ n r)) (J n (γ n r))) ≤
              ‖u‖ ^ 2 * Real.exp (KS * (t : ℝ))) ∧
        ((∫ r, ‖J n (γ n r)‖ ^ 2 ∂timeMeasure T) ≤ B) ∧
        ∀ (t : ℝ) (_ht : t ∈ K), ∃ w : W n,
          HasDerivWithinAt (γ n) w K t ∧
          (∀ v : W n,
            Integrable (fun x => metricScalarAt (g t) x *
              (j (J n (γ n t)) x * j (J n v) x)) (riemannianVolumeMeasure I M (g t)) ∧
            m (pt t) (J n w) (J n v) + e (pt t) (J n (γ n t)) (J n v) +
              (∫ x, metricScalarAt (g t) x * (j (J n (γ n t)) x * j (J n v) x)
                ∂riemannianVolumeMeasure I M (g t)) = 0) ∧
          (∀ v : W n,
            HasDerivWithinAt (fun r => m (pt r) (J n (γ n r)) (J n v))
              (-e (pt t) (J n (γ n t)) (J n v)) K t) ∧
          HasDerivWithinAt (fun r => m (pt r) (J n (γ n r)) (J n (γ n r)))
            (-2 * e (pt t) (J n (γ n t)) (J n (γ n t)) -
              (∫ x, metricScalarAt (g t) x * (j (J n (γ n t)) x * j (J n (γ n t)) x)
                ∂riemannianVolumeMeasure I M (g t))) K t) ∧
      ∃ hX : ∀ n, MemLp (fun t => J n (γ n t)) 2 (timeMeasure T),
        let Y := fun n => (hX n).toLp (fun t => J n (γ n t))
        ∃ (U : Lp (TensorH1Compl q 0 0) 2 (timeMeasure T)) (σ : ℕ → ℕ),
          StrictMono σ ∧
          (∀ ℓ : Lp (TensorH1Compl q 0 0) 2 (timeMeasure T) →L[ℝ] ℝ,
            Tendsto (fun n => ℓ (Y (σ n))) atTop (𝓝 (ℓ U))) ∧
          ‖U‖ ^ 2 ≤ Filter.liminf (fun n => ‖Y n‖ ^ 2) atTop ∧
          Filter.liminf (fun n => ‖Y n‖ ^ 2) atTop ≤ B := by
  classical
  intro q g K pt m e j B
  have hinit (n : ℕ) : ∃ v : W n, ‖j (J n v)‖ ^ 2 ≤ ‖u‖ ^ 2 ∧
      ∀ w : W n, ⟪j (J n v) - u, j (J n w)⟫_ℝ = 0 :=
    finite_projection (j.comp (J n)) u
  choose v₀ hv₀ ho₀ using hinit
  have hpaths (n : ℕ) := exists_reversed_scalarGalerkin_uniform_energy
    S hS hT hKS hreg hb hSc (J n) (hJ n) (v₀ n)
  choose γ hγ0 hγc hX hEi hEn hN hEq using hpaths
  let L := Real.sqrt (C ^ Module.finrank ℝ E) * C * (T + 1 / 2)
  have hC : 0 ≤ C := zero_le_one.trans (hb 0 ⟨le_rfl, hT.le⟩).1
  have hL : 0 ≤ L := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hC)
    (by linarith [hT])
  have hB : 0 ≤ B := mul_nonneg hL (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  have hnorm (n : ℕ) : (∫ t, ‖J n (γ n t)‖ ^ 2 ∂timeMeasure T) ≤ B :=
    (hN n).trans (mul_le_mul_of_nonneg_left (initial_bound_mono (hv₀ n)) hL)
  refine ⟨γ, ?_, hX, ?_⟩
  · intro n
    refine ⟨?_, ?_, hγc n, hEi n, ?_, hnorm n, hEq n⟩
    · simpa only [hγ0] using hv₀ n
    · simpa only [hγ0] using ho₀ n
    · intro t
      exact (hEn n t).trans (initial_bound_mono (hv₀ n))
  · intro Y
    have hn (n : ℕ) : ‖Y n‖ ^ 2 ≤ B := by
      rw [toLp_square]
      exact hnorm n
    exact hilbert_weak_liminf Y hB hn

end DifferentialGeometry.PDE.RicciFlow
