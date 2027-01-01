/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box211DiagonalLimit
import RicciFlow.Bamler.Structure.Box211NashBasedCore
import RicciFlow.Bamler.Structure.Thm1560WorldlineWiring

/-! # The Nash entropy at the added final point is the based Nash entropy

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.646–648 and l.670
(`ν_{x_max;t} = μ_{∞,t}`); Bamler II, arXiv:2003.07708v2, Theorem 9.12(f) and the reproduction
formula.

`box211LimitNashBased` proves `Box211LimitNashBasedStatement` (`Box211DiagonalLimit.lean`).

Proof. Let `Q` be the pair over `(-∞, 0]` with the singleton slice `{x'}` at `0`, and
`L.limit = Q|_{(-∞,0)}`.
* `μ_0 = δ_{x'}` (a probability measure on a one-point slice), so the reproduction formula gives
  `μ_{-τ} = ν_{x';-τ}`.
* The regular slices and the regular-part heat kernels of `Q|_{(-∞,0)}` at negative times are those
  of `Q` (`isRegularPoint_restrict_iff`, `regularPartHeatKernel_restrict_eq`), so `𝒩_{x_∞}(τ)` is
  the integral of `-log ∫ K(y; ·) dμ_{-τ/2}(y) - c` over `ℛ_{-τ}` of `Q`.
* On `ℛ_{-τ}`, `∫ K(y; ·) dμ_{-τ/2}(y) = K(x'; ·)` `μ_{-τ}`-a.e.
  (`setIntegral_reproduction_eq_of_kernel`), which turns it into `𝒩_{x'}(τ)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Topology ENNReal NNReal

namespace RicciFlow.Bamler.Structure

universe u

/-- A probability measure on a subsingleton space is the point mass at any of its points. -/
theorem eq_dirac_of_subsingleton {X : Type*} [MeasurableSpace X] [Subsingleton X]
    (m : Measure X) [IsProbabilityMeasure m] (x : X) : m = Measure.dirac x := by
  ext A hA
  by_cases hx : x ∈ A
  · have hA' : A = univ := eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx
    subst hA'
    simp
  · have hA' : A = ∅ := eq_empty_of_forall_notMem fun y hy => hx (Subsingleton.elim y x ▸ hy)
    subst hA'
    simp

variable {I : Set ℝ}

/-- `limitPointedNash` at a time `s = 𝔱(x) - τ` given as a point of `I`. -/
theorem limitPointedNash_eq_of_time (F : MetricFlow.{u} I) (n : ℕ) (x : F.SpaceTime) {τ : ℝ}
    (hτ : 0 < τ) (s : I) (hs : (s : ℝ) = x.time - τ) (hsx : s ≤ x.time) :
    limitPointedNash F n x τ =
      (∫ z in regularSlice F s,
          (-Real.log (F.regularPartHeatKernel x ⟨s, z⟩) - (n : ℝ) / 2 * Real.log (4 * Real.pi * τ))
        ∂F.kernel s x.time hsx x.point) - (n : ℝ) / 2 := by
  obtain ⟨s, hsI⟩ := s
  change s = (x.time : ℝ) - τ at hs
  subst hs
  rw [limitPointedNash, dite_eq_left_of_eq_true (eq_true ⟨hτ, hsI⟩)]

/-- The reproduction entropy integral is unchanged by an open time restriction. -/
theorem setIntegral_reproduction_restrict {J : Set ℝ} {F : MetricFlow.{u} I} (hJI : J ⊆ I)
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (hJ : J.OrdConnected)
    (hopen : IsOpen (Subtype.val ⁻¹' J : Set I))
    (hleft : ∀ t : J, IsLeftAccumulationTime J t) (μ : F.ConjugateHeatFlow) (s t : J) (c : ℝ) :
    ∫ z in regularSlice (F.restrict hJI) s,
        (-Real.log (∫ y, (F.restrict hJI).regularPartHeatKernel ⟨t, y⟩ ⟨s, z⟩
          ∂((μ.restrict F hJI).probability t : Measure ((F.restrict hJI).Slice t))) - c)
      ∂((μ.restrict F hJI).probability s : Measure ((F.restrict hJI).Slice s)) =
    ∫ z in regularSlice F ⟨s, hJI s.2⟩,
        (-Real.log (∫ y, F.regularPartHeatKernel ⟨⟨t, hJI t.2⟩, y⟩ ⟨⟨s, hJI s.2⟩, z⟩
          ∂(μ.probability ⟨t, hJI t.2⟩ : Measure (F.Slice ⟨t, hJI t.2⟩))) - c)
      ∂(μ.probability ⟨s, hJI s.2⟩ : Measure (F.Slice ⟨s, hJI s.2⟩)) := by
  have hset : regularSlice (F.restrict hJI) s = regularSlice F ⟨s, hJI s.2⟩ := by
    ext y
    exact isRegularPoint_restrict_iff hJI hJ hopen hleft ⟨s, y⟩
  have hfun : (fun z : (F.restrict hJI).Slice s =>
      -Real.log (∫ y, (F.restrict hJI).regularPartHeatKernel ⟨t, y⟩ ⟨s, z⟩
          ∂((μ.restrict F hJI).probability t : Measure ((F.restrict hJI).Slice t))) - c) =
      fun z : F.Slice ⟨s, hJI s.2⟩ =>
      -Real.log (∫ y, F.regularPartHeatKernel ⟨⟨t, hJI t.2⟩, y⟩ ⟨⟨s, hJI s.2⟩, z⟩
          ∂(μ.probability ⟨t, hJI t.2⟩ : Measure (F.Slice ⟨t, hJI t.2⟩))) - c := by
    funext z
    simp only [regularPartHeatKernel_restrict_eq hJI hI hIl hJ hopen hleft]
    rfl
  rw [hfun, hset]
  rfl

/-- **`Box211LimitNashBasedStatement`**: `𝒩_{x_∞}(τ) = 𝒩_{x'_∞}(τ)`. See the module docstring. -/
theorem box211LimitNashBased : Box211LimitNashBasedStatement := by
  intro n _ Y₀ τ₀ L Q hQ hfull _ _ hL τ hτ
  have hQt : Q.times = Iic 0 := Q.subset.antisymm hfull
  have hI : Q.times.OrdConnected := by rw [hQt]; exact ordConnected_Iic
  have hIl : ∀ t ∈ Q.times, ∃ s ∈ Q.times, s < t := fun t ht => by
    rw [hQt] at ht ⊢
    exact ⟨t - 1, by simp only [mem_Iic] at ht ⊢; linarith, by linarith⟩
  have hJ : (limitTimes ⊤ ∩ Q.times).OrdConnected := (limitTimes_ordConnected ⊤).inter hI
  have hopen : IsOpen (Subtype.val ⁻¹' (limitTimes ⊤ ∩ Q.times) : Set Q.times) := by
    have he : (Subtype.val ⁻¹' (limitTimes ⊤ ∩ Q.times) : Set Q.times) =
        {t : Q.times | (t : ℝ) < 0} := by
      ext t
      exact ⟨fun h => h.1.1, fun h => ⟨⟨h, ENNReal.ofReal_lt_top⟩, t.2⟩⟩
    rw [he]
    exact isOpen_lt continuous_subtype_val continuous_const
  have hmem : ∀ r : ℝ, r < 0 → r ∈ limitTimes ⊤ ∩ Q.times := fun r hr =>
    ⟨⟨hr, ENNReal.ofReal_lt_top⟩, hfull (mem_Iic.2 hr.le)⟩
  have hleft : ∀ t : (limitTimes ⊤ ∩ Q.times : Set ℝ),
      IsLeftAccumulationTime (limitTimes ⊤ ∩ Q.times) t := by
    intro t
    have ht : (t : ℝ) < 0 := t.2.1.1
    exact isLeftAccumulationTime_of_ordConnected hJ t
      ⟨⟨(t : ℝ) - 1, hmem _ (by linarith)⟩, show (t : ℝ) - 1 < t by linarith⟩
  have hm1 := hmem (-τ) (by linarith)
  have hm2 := hmem (-(τ / 2)) (by linarith)
  set c : ℝ := (n : ℝ) / 2 * Real.log (4 * Real.pi * τ) with hc
  have hLHS : L.limitNash τ =
      (∫ z in regularSlice Q.flow ⟨-τ, hm1.2⟩,
          (-Real.log (∫ y, Q.flow.regularPartHeatKernel ⟨⟨-(τ / 2), hm2.2⟩, y⟩ ⟨⟨-τ, hm1.2⟩, z⟩
            ∂(Q.conjugate.probability ⟨-(τ / 2), hm2.2⟩ : Measure (Q.flow.Slice _))) - c)
        ∂(Q.conjugate.probability ⟨-τ, hm1.2⟩ : Measure (Q.flow.Slice _))) - (n : ℝ) / 2 := by
    cases L
    subst hL
    rw [NoncollapsedRFLimit.limitNash,
      dite_eq_left_of_eq_true (eq_true (show 0 < τ ∧
        -τ ∈ (Q.restrict limitTimes_top_subset_Iic_zero).times ∧
        -(τ / 2) ∈ (Q.restrict limitTimes_top_subset_Iic_zero).times from ⟨hτ, hm1, hm2⟩))]
    congr 1
    exact setIntegral_reproduction_restrict inter_subset_right hI hIl hJ hopen hleft
      Q.conjugate ⟨-τ, hm1⟩ ⟨-(τ / 2), hm2⟩ c
  set x' : Q.flow.Slice ⟨0, hQ.1⟩ := Classical.choice (Q.nonempty_slice ⟨0, hQ.1⟩) with hx'
  set x : Q.flow.SpaceTime := ⟨⟨0, hQ.1⟩, x'⟩ with hx
  have hst : (⟨-τ, hm1.2⟩ : Q.times) < ⟨-(τ / 2), hm2.2⟩ :=
    Subtype.mk_lt_mk.2 (by linarith)
  have htx : (⟨-(τ / 2), hm2.2⟩ : Q.times) ≤ x.time :=
    Subtype.mk_le_mk.2 (show -(τ / 2) ≤ 0 by linarith)
  have hsx : (⟨-τ, hm1.2⟩ : Q.times) ≤ x.time := hst.le.trans htx
  have hdirac : (Q.conjugate.probability ⟨0, hQ.1⟩ : Measure (Q.flow.Slice ⟨0, hQ.1⟩)) =
      Measure.dirac x' := by
    have := hQ.2
    exact eq_dirac_of_subsingleton _ x'
  have hμs : (Q.conjugate.probability ⟨-τ, hm1.2⟩ : Measure (Q.flow.Slice _)) =
      Q.flow.kernel ⟨-τ, hm1.2⟩ x.time (hst.le.trans htx) x.point := by
    rw [Q.conjugate.reproduction _ ⟨0, hQ.1⟩ hsx, hdirac,
      Measure.dirac_bind (ProbabilityTheory.Kernel.measurable _)]
  rw [hLHS, MetricFlowPair.basedNash,
    limitPointedNash_eq_of_time Q.flow n x hτ ⟨-τ, hm1.2⟩ (show -τ = (0 : ℝ) - τ by ring) hsx]
  congr 1
  exact setIntegral_reproduction_eq_of_kernel hI hIl Q.conjugate x _ _ hst htx hμs c

end RicciFlow.Bamler.Structure
