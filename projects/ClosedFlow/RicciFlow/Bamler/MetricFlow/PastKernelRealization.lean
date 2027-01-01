/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PastEndpointKernel
import RicciFlow.Bamler.MetricFlow.PastKernelLimit
/-! # Actual simultaneous old-past kernel data from a continuous endpoint -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow
/-- A realized continuous endpoint produces actual kernels into every old-past
slice together. For each pair of supported new points, one original-point sequence
approximates their distance and all these kernel rows simultaneously. The
comparison with every old future point is retained. -/
theorem exists_pastKernelLimit_of_endpoint_realization
    {I : Set ℝ} (F : MetricFlow.{u} I) (a : ℝ)
    (G : MetricFlow.{u} ({a} ∪ (I ∩ Ioi a)))
    {H : ℝ≥0} (hG : G.IsHConcentrated H)
    (hc : G.IsFutureContinuousAt ⟨a, Or.inl rfl⟩)
    (r : ℕ → I) (har : ∀ n, a < (r n : ℝ))
    (hr : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 a))
    (e : ∀ T : {t : I // a < (t : ℝ)},
      F.Slice T.1 ≃ᵢ G.Slice ⟨T.1, Or.inr ⟨T.1.property, T.property⟩⟩)
    (i : ∀ n, F.Slice (r n) → G.Slice ⟨a, Or.inl rfl⟩)
    (hi : ∀ n, Isometry (i n))
    (hlim : ∀ T : {t : I // a < (t : ℝ)},
      ∃ (N : ℕ) (hN : ∀ n, N ≤ n → r n ≤ T.1), ∀ x,
        Tendsto (fun n => wassersteinOnePrimal
          ((F.kernelProbability (r (n + N)) T.1
            (hN (n + N) (Nat.le_add_left N n)) x).map (i (n + N)))
          (G.kernelProbability ⟨a, Or.inl rfl⟩
            ⟨T.1, Or.inr ⟨T.1.property, T.property⟩⟩ T.property.le (e T x)))
          atTop (𝓝 0))
    (T : {t : I // a < (t : ℝ)}) (w : F.Slice T.1)
 :
    ∃ K : PastKernelLimit F a (G.sliceSupport ⟨a, Or.inl rfl⟩),
      ∀ (S : {s : I // (s : ℝ) < a}) (U : {t : I // a < (t : ℝ)})
        (y : F.Slice U.1) (x : G.sliceSupport ⟨a, Or.inl rfl⟩),
        wassersteinOnePrimal (F.kernelProbability S.1 U.1 (S.property.trans U.property).le y)
          (K.kernel S x).toProbabilityMeasure ≤
          wassersteinOnePrimal (G.kernelProbability ⟨a, Or.inl rfl⟩
            ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩ U.property.le (e U y))
            (Measure.dirac x.1).toProbabilityMeasure := by
  have hex (S : {s : I // (s : ℝ) < a}) :=
    F.exists_past_kernel_of_endpoint_realization a G hG hc r har hr e i hi hlim T w S.1 S.property
  choose κ hκ hLip hcross hseq using hex
  have : ∀ S, IsMarkovKernel (κ S) := hκ
  have happ (x y : G.sliceSupport ⟨a, Or.inl rfl⟩) :
      ∃ (U : ℕ → I) (haU : ∀ n, a < (U n : ℝ)) (p q : ∀ n, F.Slice (U n)),
        Tendsto (fun n => (U n : ℝ)) atTop (𝓝 a) ∧
        Tendsto (fun n => dist (p n) (q n)) atTop (𝓝 (dist x y)) ∧
        ∀ S, Tendsto (fun n => wassersteinOnePrimal
            (F.kernelProbability S.1 (U n) (S.property.trans (haU n)).le (p n))
            (κ S x).toProbabilityMeasure) atTop (𝓝 0) ∧
          Tendsto (fun n => wassersteinOnePrimal
            (F.kernelProbability S.1 (U n) (S.property.trans (haU n)).le (q n))
            (κ S y).toProbabilityMeasure) atTop (𝓝 0) := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hr).2 (T.1 : ℝ) T.property)
    let t (n : ℕ) : ({a} ∪ (I ∩ Ioi a) : Set ℝ) :=
      ⟨r (n + N), Or.inr ⟨(r (n + N)).property, har (n + N)⟩⟩
    obtain ⟨p', q', hp, hq, hd⟩ :=
      G.exists_two_point_approximations_of_futureContinuous_of_terminal hG
        ⟨a, Or.inl rfl⟩ ⟨T.1, Or.inr ⟨T.1.property, T.property⟩⟩
        T.property hc t (fun n => (har (n + N)).le)
        (fun n => (hN (n + N) (Nat.le_add_left N n)).le)
        (hr.comp (tendsto_add_atTop_nat N)) (e T w) x.1 y.1 x.2 y.2
    let U (n : ℕ) : {t : I // a < (t : ℝ)} := ⟨r (n + N), har (n + N)⟩
    let p (n : ℕ) : F.Slice (U n).1 := (e (U n)).symm (p' n)
    let q (n : ℕ) : F.Slice (U n).1 := (e (U n)).symm (q' n)
    have hpG : Tendsto (fun n => wassersteinOnePrimal
        (G.kernelProbability ⟨a, Or.inl rfl⟩
          ⟨(U n).1, Or.inr ⟨(U n).1.property, (U n).property⟩⟩
          (U n).property.le (e (U n) (p n))) (Measure.dirac x.1).toProbabilityMeasure)
        atTop (𝓝 0) := by
      simpa only [p, IsometryEquiv.apply_symm_apply] using hp
    have hqG : Tendsto (fun n => wassersteinOnePrimal
        (G.kernelProbability ⟨a, Or.inl rfl⟩
          ⟨(U n).1, Or.inr ⟨(U n).1.property, (U n).property⟩⟩
          (U n).property.le (e (U n) (q n))) (Measure.dirac y.1).toProbabilityMeasure)
        atTop (𝓝 0) := by
      simpa only [q, IsometryEquiv.apply_symm_apply] using hq
    refine ⟨fun n => r (n + N), fun n => har (n + N), p, q,
      hr.comp (tendsto_add_atTop_nat N), ?_, fun S => ⟨hseq S x U p hpG, hseq S y U q hqG⟩⟩
    have he (n : ℕ) : dist (p n) (q n) = dist (p' n) (q' n) :=
      (e (U n)).symm.isometry.dist_eq _ _
    change Tendsto (fun n => dist (p n) (q n)) atTop (𝓝 (dist x.1 y.1))
    simpa only [he] using hd
  let K : PastKernelLimit F a (G.sliceSupport ⟨a, Or.inl rfl⟩) :=
    ⟨κ, hκ, happ⟩
  exact ⟨K, hcross⟩
end Bamler.MetricFlow
