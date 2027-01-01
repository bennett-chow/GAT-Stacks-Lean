/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.ClosedParameterRegularity
import RicciFlow.Analysis.Parabolic.LocalCylinder.ParameterJets

/-! # Actual parameter within-jets through closed parameter faces -/

noncomputable section
open Set
open scoped ContDiff
namespace RicciFlow.Analysis.Parabolic.LocalCylinder
open RicciFlow.Analysis.Calculus
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

/-- The actual parabolic operator is jointly smooth even at a separate parameter
boundary. Its time derivative remains within the original closed time slab. -/
theorem cylinderOperator_contDiffOn_closed_parameter
    {a b : ℝ} (hab : a < b) {U : Set E} {K : Set F}
    (hU : IsOpen U) (hK : UniqueDiffOn ℝ K)
    (e : ι → E) (A : ℝ → E → Matrix ι ι ℝ) (drift : ℝ → E → E)
    (u : ℝ → E × F → ℝ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc a b ×ˢ (U ×ˢ K)))
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun q : ℝ × E => A q.1 q.2 i j) (Icc a b ×ˢ U))
    (hB : ContDiffOn ℝ ∞ (Function.uncurry drift) (Icc a b ×ˢ U)) :
    ContDiffOn ℝ ∞
      (fun q : ℝ × (E × F) => cylinderOperator a b e A drift
        (fun s x => u s (x, q.2.2)) q.1 q.2.1) (Icc a b ×ˢ (U ×ˢ K)) := by
  have ht := contDiffOn_time_derivWithin_closed_parameter (uniqueDiffOn_Icc hab) hU hK hu
  have hd := contDiffOn_spatial_fderiv_closed_parameter (uniqueDiffOn_Icc hab) hU hK hu
  have hdd := contDiffOn_spatial_fderiv_closed_parameter
    (u := fun t z => fderiv ℝ (fun x => u t (x, z.2)) z.1)
    (uniqueDiffOn_Icc hab) hU hK hd
  have hp : ContDiff ℝ ∞ (fun q : ℝ × (E × F) => (q.1, q.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hcoeff (i j) : ContDiffOn ℝ ∞
      (fun q : ℝ × (E × F) => A q.1 q.2.1 i j) (Icc a b ×ˢ (U ×ˢ K)) :=
    (hA i j).comp hp.contDiffOn (fun q hq => ⟨hq.1, hq.2.1⟩)
  have hdiff : ContDiffOn ℝ ∞
      (fun q : ℝ × (E × F) => ∑ i, ∑ j, A q.1 q.2.1 i j *
        fderiv ℝ (fderiv ℝ (fun x => u q.1 (x, q.2.2))) q.2.1 (e i) (e j))
      (Icc a b ×ˢ (U ×ˢ K)) :=
    ContDiffOn.sum (fun i _ => ContDiffOn.sum (fun j _ =>
      (hcoeff i j).mul ((hdd.clm_apply contDiffOn_const).clm_apply contDiffOn_const)))
  have hb : ContDiffOn ℝ ∞ (fun q : ℝ × (E × F) => drift q.1 q.2.1)
      (Icc a b ×ˢ (U ×ˢ K)) :=
    hB.comp hp.contDiffOn (fun q hq => ⟨hq.1, hq.2.1⟩)
  exact (ht.sub hdiff).sub (hd.clm_apply hb)

/-- All finite actual parameter within-jets satisfy the same homogeneous
parabolic equation on a parameter set contained in the closure of its interior.
The endpoint equation is proved by continuity of the actual operator. -/
theorem parameter_within_jet_smooth_and_equation
    {a b : ℝ} (hab : a < b) {U : Set E} {K : Set F}
    (hU : IsOpen U) (hK : UniqueDiffOn ℝ K) (hacc : K ⊆ closure (interior K))
    (e : ι → E) (A : ℝ → E → Matrix ι ι ℝ) (drift : ℝ → E → E)
    (u : ℝ → E × F → ℝ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc a b ×ˢ (U ×ˢ K)))
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun q : ℝ × E => A q.1 q.2 i j) (Icc a b ×ˢ U))
    (hB : ContDiffOn ℝ ∞ (Function.uncurry drift) (Icc a b ×ˢ U))
    (heq : ∀ t ∈ Icc a b, ∀ x ∈ U, ∀ y ∈ K,
      cylinderOperator a b e A drift (fun s z => u s (z, y)) t x = 0)
    (k : ℕ) (v : Fin k → F) :
    ContDiffOn ℝ ∞
      (fun q : ℝ × (E × F) => iteratedFDerivWithin ℝ k
        (fun y => u q.1 (q.2.1, y)) K q.2.2 v) (Icc a b ×ˢ (U ×ˢ K)) ∧
    ∀ t ∈ Icc a b, ∀ x ∈ U, ∀ y ∈ K,
      cylinderOperator a b e A drift
        (fun s z => iteratedFDerivWithin ℝ k (fun w => u s (z, w)) K y v) t x = 0 := by
  have hs : ContDiffOn ℝ ∞
      (fun q : ℝ × (E × F) => iteratedFDerivWithin ℝ k
        (fun y => u q.1 (q.2.1, y)) K q.2.2 v) (Icc a b ×ˢ (U ×ˢ K)) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => F) ℝ v).contDiff.comp_contDiffOn
    (contDiffOn_parameter_within_jets (uniqueDiffOn_Icc hab) hU hK hu k)
  have hAi (t : ℝ) (ht : t ∈ Icc a b) (x : E) (hx : x ∈ U) (i j) :
      DifferentiableAt ℝ (fun z => A t z i j) x :=
    (((hA i j).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun z hz => ⟨ht, hz⟩)).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hBi (t : ℝ) (ht : t ∈ Icc a b) (x : E) (hx : x ∈ U) :
      DifferentiableAt ℝ (drift t) x :=
    ((hB.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun z hz => ⟨ht, hz⟩)).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hi := parameter_jet_smooth_and_equation hab hU isOpen_interior e A drift u
    (hu.mono (fun q hq => ⟨hq.1, hq.2.1, interior_subset hq.2.2⟩)) hAi hBi
    (fun t ht x hx y hy => heq t ht x hx y (interior_subset hy)) k v
  have hid (s : ℝ) (hs : s ∈ Icc a b) (x : E) (hx : x ∈ U)
      (y : F) (hy : y ∈ interior K) :
      iteratedFDerivWithin ℝ k (fun w => u s (x, w)) K y v =
        iteratedFDeriv ℝ k (fun w => u s (x, w)) y v := by
    have hslice : ContDiffAt ℝ ∞ (fun w => u s (x, w)) y :=
      ((hu.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn
        (fun w hw => ⟨hs, hx, hw⟩)).mono interior_subset).contDiffAt
          (isOpen_interior.mem_nhds hy)
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hK (hslice.of_le (by simp)) (interior_subset hy)]
  refine ⟨hs, ?_⟩
  intro t ht x hx y hy
  have hop := cylinderOperator_contDiffOn_closed_parameter hab hU hK e A drift
    (fun s z => iteratedFDerivWithin ℝ k (fun w => u s (z.1, w)) K z.2 v) hs hA hB
  have hc : ContinuousOn
      (fun z => cylinderOperator a b e A drift
        (fun s x => iteratedFDerivWithin ℝ k (fun w => u s (x, w)) K z v) t x) K :=
    hop.continuousOn.comp (f := fun z : F => (t, (x, z)))
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
      (fun z hz => ⟨ht, hx, hz⟩)
  apply ((hc y hy).mono interior_subset).eq_const_of_mem_closure (hacc hy)
  intro z hz
  rw [cylinderOperator_congr_on hU e A drift _ _
    (fun s hs x hx => hid s hs x hx z hz) ht hx]
  exact hi.2 t ht x hx z hz
end RicciFlow.Analysis.Parabolic.LocalCylinder
