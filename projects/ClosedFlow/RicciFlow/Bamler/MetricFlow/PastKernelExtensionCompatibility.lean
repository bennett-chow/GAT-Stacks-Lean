/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PastKernelExtension
import RicciFlow.Probability.Kernel.DiracApproximationMap
/-! # Compatibility of endpoint kernels with old-flow embeddings -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v w
namespace Bamler.MetricFlow
/-- Common approximating Dirac models and their cross-distance bounds force
exact agreement of the original past kernels under every old-slice isometry.
No concentration, endpoint flow or completeness of the source is required. -/
theorem pastKernelLimit_map_eq_of_dirac_bounds
    {I J : Set ℝ} (F : MetricFlow.{u} I) (P : MetricFlow.{u} J)
    (hIJ : I ⊆ J) (f : FlowIsometricEmbedding F P hIJ) (a : ℝ)
    {X : Type v} [MetricSpace X] [MeasurableSpace X]
    {Z : Type w} [PseudoMetricSpace Z] [MeasurableSpace Z]
    (i : X → Z)
    (μ : ∀ U : {t : I // a < (t : ℝ)}, F.Slice U.1 → ProbabilityMeasure Z)
    (happrox : ∀ x : X, ∃ (U : ℕ → {t : I // a < (t : ℝ)})
      (p : ∀ n, F.Slice (U n).1),
      Tendsto (fun n => wassersteinOnePrimal (μ (U n) (p n))
        (Measure.dirac (i x)).toProbabilityMeasure) atTop (𝓝 0))
    (K : PastKernelLimit F a X) (L : PastKernelLimit P a X)
    (hK : ∀ (S : {s : I // (s : ℝ) < a}) (U : {t : I // a < (t : ℝ)})
      (p : F.Slice U.1) (x : X),
      wassersteinOnePrimal (F.kernelProbability S.1 U.1 (S.property.trans U.property).le p)
        (K.kernel S x).toProbabilityMeasure ≤
        wassersteinOnePrimal (μ U p) (Measure.dirac (i x)).toProbabilityMeasure)
    (hL : ∀ (S : {s : J // (s : ℝ) < a}) (U : {t : I // a < (t : ℝ)})
      (p : F.Slice U.1) (x : X),
      wassersteinOnePrimal (P.kernelProbability S.1 ⟨U.1, hIJ U.1.property⟩
        (S.property.trans U.property).le (f.slice U.1 p))
        (L.kernel S x).toProbabilityMeasure ≤
        wassersteinOnePrimal (μ U p) (Measure.dirac (i x)).toProbabilityMeasure) :
    ∀ S : {s : I // (s : ℝ) < a},
      (K.kernel S).map (f.slice S.1) =
        L.kernel ⟨⟨S.1, hIJ S.1.property⟩, S.property⟩ := by
  intro S
  let A := Σ U : {t : I // a < (t : ℝ)}, F.Slice U.1
  have : IsMarkovKernel (L.kernel ⟨⟨S.1, hIJ S.1.property⟩, S.property⟩) := L.markov _
  have : IsMarkovKernel (K.kernel S) := K.markov S
  let g : F.Slice S.1 → P.Slice ⟨S.1, hIJ S.1.property⟩ := f.slice S.1
  have hg : Isometry g := (f.slice S.1).isometry
  change (K.kernel S).map g = L.kernel ⟨⟨S.1, hIJ S.1.property⟩, S.property⟩
  apply Kernel.map_eq_of_dirac_approximation_bounds g hg
    i (fun p : A => μ p.1 p.2)
    (fun p : A => F.kernelProbability S.1 p.1.1 (S.property.trans p.1.property).le p.2)
  · intro x
    obtain ⟨U, p, hp⟩ := happrox x
    exact ⟨fun n => ⟨U n, p n⟩, hp⟩
  · intro p x
    exact hK S p.1 p.2 x
  · intro p x
    have he : (F.kernelProbability S.1 p.1.1 (S.property.trans p.1.property).le p.2).map
        g = P.kernelProbability ⟨S.1, hIJ S.1.property⟩
          ⟨p.1.1, hIJ p.1.1.property⟩ (S.property.trans p.1.property).le (f.slice p.1.1 p.2) := by
      apply ProbabilityMeasure.toMeasure_injective
      exact f.map_kernel S.1 p.1.1 (S.property.trans p.1.property).le p.2
    exact (congrArg (fun q : ProbabilityMeasure (P.Slice ⟨S.1, hIJ S.1.property⟩) =>
      wassersteinOnePrimal q
        (L.kernel ⟨⟨S.1, hIJ S.1.property⟩, S.property⟩ x).toProbabilityMeasure) he).le.trans
      (hL ⟨⟨S.1, hIJ S.1.property⟩, S.property⟩ p.1 p.2 x)
/-- Extend a chosen endpoint kernel family into the entire earlier part of
an old-flow extension. The actual extended family retains every cross bound
and agrees with every chosen original kernel through the old-slice maps.
The comparison is tied to one fixed realized endpoint; it does not assert
independence across different ambient choices or multi-new-time composition. -/
theorem exists_compatible_pastKernelLimit_in_extension
    {I J : Set ℝ} (F : MetricFlow.{u} I) (P : MetricFlow.{u} J)
    (hIJ : I ⊆ J) (f : FlowIsometricEmbedding F P hIJ) (a : ℝ)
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
    (K : PastKernelLimit F a (G.sliceSupport ⟨a, Or.inl rfl⟩))
    (hK : ∀ (S : {s : I // (s : ℝ) < a}) (U : {t : I // a < (t : ℝ)})
        (y : F.Slice U.1) (x : G.sliceSupport ⟨a, Or.inl rfl⟩),
        wassersteinOnePrimal (F.kernelProbability S.1 U.1 (S.property.trans U.property).le y)
          (K.kernel S x).toProbabilityMeasure ≤
          wassersteinOnePrimal (G.kernelProbability ⟨a, Or.inl rfl⟩
            ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩ U.property.le (e U y))
            (Measure.dirac x.1).toProbabilityMeasure) :
    ∃ L : PastKernelLimit P a (G.sliceSupport ⟨a, Or.inl rfl⟩),
      (∀ (S : {s : J // (s : ℝ) < a}) (U : {t : I // a < (t : ℝ)})
        (y : F.Slice U.1) (x : G.sliceSupport ⟨a, Or.inl rfl⟩),
        wassersteinOnePrimal (P.kernelProbability S.1 ⟨U.1, hIJ U.1.property⟩
          (S.property.trans U.property).le (f.slice U.1 y))
          (L.kernel S x).toProbabilityMeasure ≤
          wassersteinOnePrimal (G.kernelProbability ⟨a, Or.inl rfl⟩
            ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩ U.property.le (e U y))
            (Measure.dirac x.1).toProbabilityMeasure) ∧
      ∀ S : {s : I // (s : ℝ) < a},
        (K.kernel S).map (f.slice S.1) =
          L.kernel ⟨⟨S.1, hIJ S.1.property⟩, S.property⟩ := by
  obtain ⟨L, hL⟩ := F.exists_pastKernelLimit_in_extension P hIJ f a G hG hc
    r har hr e i hi hlim T w
  refine ⟨L, hL, ?_⟩
  apply F.pastKernelLimit_map_eq_of_dirac_bounds P hIJ f a
    (Subtype.val : G.sliceSupport ⟨a, Or.inl rfl⟩ → _)
    (fun U y => G.kernelProbability ⟨a, Or.inl rfl⟩
      ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩ U.property.le (e U y))
    ?_ K L hK hL
  intro x
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hr).2 (T.1 : ℝ) T.property)
  let t (n : ℕ) : ({a} ∪ (I ∩ Ioi a) : Set ℝ) :=
    ⟨r (n + N), Or.inr ⟨(r (n + N)).property, har (n + N)⟩⟩
  obtain ⟨p, _, hp, _, _⟩ :=
    G.exists_two_point_approximations_of_futureContinuous_of_terminal hG
      ⟨a, Or.inl rfl⟩ ⟨T.1, Or.inr ⟨T.1.property, T.property⟩⟩
      T.property hc t (fun n => (har (n + N)).le)
      (fun n => (hN (n + N) (Nat.le_add_left N n)).le)
      (hr.comp (tendsto_add_atTop_nat N)) (e T w) x.1 x.1 x.2 x.2
  let U (n : ℕ) : {t : I // a < (t : ℝ)} := ⟨r (n + N), har (n + N)⟩
  refine ⟨U, (fun n => (e (U n)).symm (p n)), ?_⟩
  simpa only [IsometryEquiv.apply_symm_apply] using hp
end Bamler.MetricFlow
