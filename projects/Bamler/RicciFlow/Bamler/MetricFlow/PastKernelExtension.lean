/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PastKernelModels
import RicciFlow.Bamler.MetricFlow.PastKernelRealization
import RicciFlow.Bamler.MetricFlow.FlowIsometry
/-! # Backward endpoint kernels into every past slice of an old-flow extension -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v w
namespace Bamler.MetricFlow
/-- A fixed realized endpoint of F produces simultaneous backward kernels into
every earlier slice of any extension P preserving F, including newly added
past slices. The original approaching times still supply all approximations.
No concentration of P or restriction on its additional time set is needed
for existence; its concentration and Gaussian laws pass through PastKernelLimit. -/
theorem exists_pastKernelLimit_in_extension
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
 :
    ∃ K : PastKernelLimit P a (G.sliceSupport ⟨a, Or.inl rfl⟩),
      ∀ (S : {s : J // (s : ℝ) < a}) (U : {t : I // a < (t : ℝ)})
        (y : F.Slice U.1) (x : G.sliceSupport ⟨a, Or.inl rfl⟩),
        wassersteinOnePrimal (P.kernelProbability S.1 ⟨U.1, hIJ U.1.property⟩
          (S.property.trans U.property).le (f.slice U.1 y))
          (K.kernel S x).toProbabilityMeasure ≤
          wassersteinOnePrimal (G.kernelProbability ⟨a, Or.inl rfl⟩
            ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩ U.property.le (e U y))
            (Measure.dirac x.1).toProbabilityMeasure := by
  let j (t : I) : J := ⟨t, hIJ t.property⟩
  let μ (U : {t : I // a < (t : ℝ)}) (z : P.Slice (j U.1)) :=
    G.kernelProbability ⟨a, Or.inl rfl⟩
      ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩ U.property.le
      (e U ((f.slice U.1).symm z))
  let iP (n : ℕ) : P.Slice (j (r n)) → G.Slice ⟨a, Or.inl rfl⟩ :=
    i n ∘ (f.slice (r n)).symm
  have hiP (n : ℕ) : Isometry (iP n) := (hi n).comp (f.slice (r n)).symm.isometry
  have hmap (n : ℕ) (U : {t : I // a < (t : ℝ)}) (h : r n ≤ U.1)
      (z : P.Slice (j U.1)) :
      (P.kernelProbability (j (r n)) (j U.1) h z).map (iP n) =
        (F.kernelProbability (r n) U.1 h ((f.slice U.1).symm z)).map (i n) := by
    obtain ⟨y, rfl⟩ := (f.slice U.1).surjective z
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map, kernelProbability,
      Measure.coe_toProbabilityMeasure, IsometryEquiv.symm_apply_apply]
    have he := f.map_kernel (r n) U.1 h y
    change (F.kernel (r n) U.1 h y).map (f.slice (r n)) =
      P.kernel (j (r n)) (j U.1) h (f.slice U.1 y) at he
    rw [← he]
    exact (Measure.map_map (hiP n).continuous.measurable
      (f.slice (r n)).continuous.measurable).trans
        (congrArg (fun g : F.Slice (r n) → G.Slice ⟨a, Or.inl rfl⟩ =>
          (F.kernel (r n) U.1 h y).map g)
          (funext fun z => congrArg (i n) ((f.slice (r n)).symm_apply_apply z)))
  have hbound (S : {s : J // (s : ℝ) < a})
      (U V : {t : I // a < (t : ℝ)})
      (p : P.Slice (j U.1)) (q : P.Slice (j V.1)) :
      wassersteinOnePrimal
          (P.kernelProbability S.1 (j U.1) (S.property.trans U.property).le p)
          (P.kernelProbability S.1 (j V.1) (S.property.trans V.property).le q) ≤
        wassersteinOnePrimal (μ U p) (μ V q) := by
    apply P.wassersteinOnePrimal_kernel_le_of_limit_tails S.1 (j U.1) (j V.1)
      (S.property.trans U.property).le (S.property.trans V.property).le
      (fun n => j (r n)) (fun n => (S.property.trans (har n)).le) iP hiP p q
    · obtain ⟨N, hN, hh⟩ := hlim U
      refine ⟨N, hN, ?_⟩
      simpa only [hmap, μ] using hh ((f.slice U.1).symm p)
    · obtain ⟨N, hN, hh⟩ := hlim V
      refine ⟨N, hN, ?_⟩
      simpa only [hmap, μ] using hh ((f.slice V.1).symm q)
  have happ (x y : G.sliceSupport ⟨a, Or.inl rfl⟩) :
      ∃ (U : ℕ → {t : I // a < (t : ℝ)})
        (p q : ∀ n, P.Slice (j (U n).1)),
        Tendsto (fun n => (j (U n).1 : ℝ)) atTop (𝓝 a) ∧
        Tendsto (fun n => dist (p n) (q n)) atTop (𝓝 (dist x y)) ∧
        Tendsto (fun n => wassersteinOnePrimal (μ (U n) (p n))
          (Measure.dirac x.1).toProbabilityMeasure) atTop (𝓝 0) ∧
        Tendsto (fun n => wassersteinOnePrimal (μ (U n) (q n))
          (Measure.dirac y.1).toProbabilityMeasure) atTop (𝓝 0) := by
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
    let p (n : ℕ) : P.Slice (j (U n).1) :=
      f.slice (U n).1 ((e (U n)).symm (p' n))
    let q (n : ℕ) : P.Slice (j (U n).1) :=
      f.slice (U n).1 ((e (U n)).symm (q' n))
    refine ⟨U, p, q, hr.comp (tendsto_add_atTop_nat N), ?_, ?_, ?_⟩
    · have he (n : ℕ) : dist (p n) (q n) = dist (p' n) (q' n) := by
        exact ((f.slice (U n).1).isometry.dist_eq _ _).trans
          ((e (U n)).symm.isometry.dist_eq _ _)
      change Tendsto (fun n => dist (p n) (q n)) atTop (𝓝 (dist x.1 y.1))
      simpa only [he] using hd
    · simpa only [μ, p, IsometryEquiv.symm_apply_apply, IsometryEquiv.apply_symm_apply] using hp
    · simpa only [μ, q, IsometryEquiv.symm_apply_apply, IsometryEquiv.apply_symm_apply] using hq
  obtain ⟨K, hK⟩ := P.exists_pastKernelLimit_of_dirac_models a
    (Subtype.val : G.sliceSupport ⟨a, Or.inl rfl⟩ → _) isometry_subtype_coe
    (fun U : {t : I // a < (t : ℝ)} => j U.1) (fun U => U.property) μ hbound happ
  refine ⟨K, ?_⟩
  intro S U y x
  simpa only [μ, IsometryEquiv.symm_apply_apply] using hK S U (f.slice U.1 y) x
end Bamler.MetricFlow
