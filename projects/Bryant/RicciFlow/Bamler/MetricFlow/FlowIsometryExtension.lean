/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.EndpointIsometry
import Mathlib.Probability.Kernel.Composition.CompMap
/-! # Unique flow isometry extension over qualified right-limit times -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
private theorem map_kernel_through_intermediate
    {L : Set ℝ} (P Q : MetricFlow.{u} L) (s r t : L) (hsr : s ≤ r) (hrt : r ≤ t)
    (js : P.Slice s ≃ᵢ Q.Slice s) (jr : P.Slice r ≃ᵢ Q.Slice r)
    (jt : P.Slice t ≃ᵢ Q.Slice t)
    (hs : ∀ x, (P.kernel s r hsr x).map js = Q.kernel s r hsr (jr x))
    (ht : ∀ x, (P.kernel r t hrt x).map jr = Q.kernel r t hrt (jt x))
    (x : P.Slice t) :
    (P.kernel s t (hsr.trans hrt) x).map js = Q.kernel s t (hsr.trans hrt) (jt x) := by
  have hs' : (P.kernel s r hsr).map js =
      (Q.kernel s r hsr).comap jr jr.continuous.measurable := by
    apply Kernel.ext
    intro y
    exact (Kernel.map_apply _ js.continuous.measurable y).trans (hs y)
  have ht' : (P.kernel r t hrt).map jr =
      (Q.kernel r t hrt).comap jt jt.continuous.measurable := by
    apply Kernel.ext
    intro y
    exact (Kernel.map_apply _ jr.continuous.measurable y).trans (ht y)
  have he : (P.kernel s t (hsr.trans hrt)).map js =
      (Q.kernel s t (hsr.trans hrt)).comap jt jt.continuous.measurable := by
    rw [← P.kernel_comp s r t hsr hrt, Kernel.map_comp, hs',
      ← Kernel.comp_map _ _ jr.continuous.measurable, ht',
      ← Kernel.comp_deterministic_eq_comap, ← Kernel.comp_assoc,
      Q.kernel_comp, Kernel.comp_deterministic_eq_comap]
  exact (Kernel.map_apply _ js.continuous.measurable x).symm.trans
    (congrArg (fun κ : Kernel (P.Slice t) (Q.Slice s) => κ x) he)

/-- Extend the given old slice identifications uniquely across any common set of
qualified right-limit times, retaining all kernel maps and every old point map. -/
theorem existsUnique_flowIsometryOver_of_futureContinuous
    {I J K L : Set ℝ} (F : MetricFlow.{u} I) (P : MetricFlow.{u} J)
    (Q : MetricFlow.{u} K) {HP HQ : ℝ≥0}
    (hP : P.IsHConcentrated HP) (hQ : Q.IsHConcentrated HQ)
    (hIL : I ⊆ L) (hLJ : L ⊆ J) (hLK : L ⊆ K) (hLR : L ⊆ rightLimitClosure I)
    (f : FlowIsometricEmbedding F P (hIL.trans hLJ))
    (g : FlowIsometricEmbedding F Q (hIL.trans hLK))
    (hcP : ∀ t : L, (t : ℝ) ∉ I → P.IsFutureContinuousAt ⟨t, hLJ t.property⟩)
    (hcQ : ∀ t : L, (t : ℝ) ∉ I → Q.IsFutureContinuousAt ⟨t, hLK t.property⟩)
    (hsP : ∀ t : L, (t : ℝ) ∉ I → P.sliceSupport ⟨t, hLJ t.property⟩ = univ)
    (hsQ : ∀ t : L, (t : ℝ) ∉ I → Q.sliceSupport ⟨t, hLK t.property⟩ = univ)
    (hfuture : ∀ t : L, (t : ℝ) ∉ I → ∃ T : I, (t : ℝ) < T ∧ Nonempty (F.Slice T)) :
    ∃! ψ : FlowIsometryOver P Q hLJ hLK,
      ∀ (T : I) (w : F.Slice T), ψ.slice ⟨T, hIL T.property⟩ (f.slice T w) =
        g.slice T w := by
  classical
  let fp (t : I) : F.Slice t ≃ᵢ P.Slice ⟨t, hLJ (hIL t.property)⟩ := f.slice t
  let gq (t : I) : F.Slice t ≃ᵢ Q.Slice ⟨t, hLK (hIL t.property)⟩ := g.slice t
  let old : FlowIsometry (P.restrict (hIL.trans hLJ))
      (Q.restrict (hIL.trans hLK)) := f.symm.trans g
  have hnew (t : L) (ht : (t : ℝ) ∉ I) :=
    existsUnique_endpoint_isometry F P Q hP hQ (hIL.trans hLJ) (hIL.trans hLK) f g
      (hLJ t.property) (hLK t.property) (hLR t.property) ht
      (hcP t ht) (hcQ t ht) (hsP t ht) (hsQ t ht) (hfuture t ht)
  let j (t : L) : P.Slice ⟨t, hLJ t.property⟩ ≃ᵢ Q.Slice ⟨t, hLK t.property⟩ :=
    if ht : (t : ℝ) ∈ I then (fp ⟨t, ht⟩).symm.trans (gq ⟨t, ht⟩)
    else (hnew t ht).exists.choose
  have hjold (t : L) (ht : (t : ℝ) ∈ I) :
      j t = (fp ⟨t, ht⟩).symm.trans (gq ⟨t, ht⟩) := by
    simp only [j, dite_eq_left ht]
  have hjnew (t : L) (ht : (t : ℝ) ∉ I) :
      (∀ (T : I) (htT : (t : ℝ) < T) (w : F.Slice T),
        (P.kernel ⟨t, hLJ t.property⟩ ⟨T, hLJ (hIL T.property)⟩ htT.le (fp T w)).map
          (j t) = Q.kernel ⟨t, hLK t.property⟩ ⟨T, hLK (hIL T.property)⟩ htT.le (gq T w)) ∧
      (∀ (S : I) (hSt : (S : ℝ) < t) (x : P.Slice ⟨t, hLJ t.property⟩),
        (P.kernel ⟨S, hLJ (hIL S.property)⟩ ⟨t, hLJ t.property⟩ hSt.le x).map
          ((fp S).symm.trans (gq S)) =
            Q.kernel ⟨S, hLK (hIL S.property)⟩ ⟨t, hLK t.property⟩ hSt.le (j t x)) := by
    have he : j t = (hnew t ht).exists.choose := by
      simp only [j, dite_eq_right ht]
    constructor
    · intro T htT w
      rw [he]
      exact (hnew t ht).exists.choose_spec.1 T htT w
    · intro S hSt x
      rw [he]
      exact (hnew t ht).exists.choose_spec.2 S hSt x
  have hin (s : L) (T : I) (hsT : (s : ℝ) < T) (w : F.Slice T) :
      (P.kernel ⟨s, hLJ s.property⟩ ⟨T, hLJ (hIL T.property)⟩ hsT.le (fp T w)).map
        (j s) = Q.kernel ⟨s, hLK s.property⟩ ⟨T, hLK (hIL T.property)⟩ hsT.le (gq T w) := by
    by_cases hs : (s : ℝ) ∈ I
    · rw [hjold s hs]
      have hh := old.map_kernel ⟨s, hs⟩ T hsT.le (fp T w)
      change (P.kernel ⟨s, hLJ s.property⟩ ⟨T, hLJ (hIL T.property)⟩ hsT.le (fp T w)).map
        ((fp ⟨s, hs⟩).symm.trans (gq ⟨s, hs⟩)) =
        Q.kernel ⟨s, hLK s.property⟩ ⟨T, hLK (hIL T.property)⟩ hsT.le
          (gq T ((fp T).symm (fp T w))) at hh
      simpa only [IsometryEquiv.symm_apply_apply] using hh
    · exact (hjnew s hs).1 T hsT w
  have hout (t : L) (S : I) (hSt : (S : ℝ) < t)
      (x : P.Slice ⟨t, hLJ t.property⟩) :
      (P.kernel ⟨S, hLJ (hIL S.property)⟩ ⟨t, hLJ t.property⟩ hSt.le x).map
        ((fp S).symm.trans (gq S)) =
          Q.kernel ⟨S, hLK (hIL S.property)⟩ ⟨t, hLK t.property⟩ hSt.le (j t x) := by
    by_cases ht : (t : ℝ) ∈ I
    · rw [hjold t ht]
      exact old.map_kernel S ⟨t, ht⟩ hSt.le x
    · exact (hjnew t ht).2 S hSt x
  have hjmap (s t : L) (hst : s ≤ t) (x : P.Slice ⟨t, hLJ t.property⟩) :
      (P.kernel ⟨s, hLJ s.property⟩ ⟨t, hLJ t.property⟩ hst x).map (j s) =
        Q.kernel ⟨s, hLK s.property⟩ ⟨t, hLK t.property⟩ hst (j t x) := by
    by_cases he : s = t
    · subst t
      rw [P.kernel_refl, Q.kernel_refl, Kernel.id_apply, Kernel.id_apply]
      exact Measure.map_dirac' (j s).continuous.measurable x
    have hlt : (s : ℝ) < t := lt_of_le_of_ne hst (fun h => he (Subtype.ext h))
    by_cases hs : (s : ℝ) ∈ I
    · rw [hjold s hs]
      exact hout t ⟨s, hs⟩ hlt x
    · obtain ⟨R, hRI, hsR, hRt⟩ := mem_rightLimitClosure_iff.mp (hLR s.property)
        ((t : ℝ) - s) (sub_pos.mpr hlt)
      have hsR' : (s : ℝ) < R := lt_of_le_of_ne hsR (fun h => hs (h ▸ hRI))
      have hRt' : R < (t : ℝ) := by linarith
      let R' : I := ⟨R, hRI⟩
      let R₀ : L := ⟨R, hIL hRI⟩
      have hmid : j R₀ = (fp R').symm.trans (gq R') := hjold R₀ hRI
      apply map_kernel_through_intermediate (P.restrict hLJ) (Q.restrict hLK)
        s R₀ t hsR'.le hRt'.le (j s) (j R₀) (j t) _ _ x
      · intro y
        have h := hin s R' hsR' ((fp R').symm y)
        rw [hmid]
        rw [(fp R').apply_symm_apply y] at h
        exact h
      · intro y
        rw [hmid]
        exact hout t R' hRt' y
  let ψ : FlowIsometryOver P Q hLJ hLK := ⟨j, hjmap⟩
  have hψold (T : I) (w : F.Slice T) :
      ψ.slice ⟨T, hIL T.property⟩ (fp T w) = gq T w := by
    change j ⟨T, hIL T.property⟩ (fp T w) = gq T w
    rw [hjold _ T.property]
    exact congrArg (gq T) ((fp T).symm_apply_apply w)
  refine ⟨ψ, hψold, ?_⟩
  intro χ hχ
  have hχold (T : I) : χ.slice ⟨T, hIL T.property⟩ = (fp T).symm.trans (gq T) := by
    apply IsometryEquiv.ext
    intro x
    have hh := hχ T ((fp T).symm x)
    change χ.slice ⟨T, hIL T.property⟩ (fp T ((fp T).symm x)) =
      gq T ((fp T).symm x) at hh
    rw [(fp T).apply_symm_apply x] at hh
    exact hh
  apply FlowIsometry.ext
  intro t
  change χ.slice t = j t
  by_cases ht : (t : ℝ) ∈ I
  · exact (hχold ⟨t, ht⟩).trans (hjold t ht).symm
  · apply (hnew t ht).unique
    · constructor
      · intro T htT w
        have hh := χ.map_kernel t ⟨T, hIL T.property⟩ htT.le (fp T w)
        rw [hχold T] at hh
        change (P.kernel ⟨t, hLJ t.property⟩ ⟨T, hLJ (hIL T.property)⟩ htT.le
          (fp T w)).map (χ.slice t) =
          Q.kernel ⟨t, hLK t.property⟩ ⟨T, hLK (hIL T.property)⟩ htT.le
            (gq T ((fp T).symm (fp T w))) at hh
        rw [(fp T).symm_apply_apply w] at hh
        exact hh
      · intro S hSt x
        have hh := χ.map_kernel ⟨S, hIL S.property⟩ t hSt.le x
        rw [hχold S] at hh
        exact hh
    · exact hjnew t ht
end Bamler.MetricFlow
