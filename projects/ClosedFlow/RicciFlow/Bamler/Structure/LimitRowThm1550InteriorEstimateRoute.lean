/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowThm1550ChartBoundsSplit
import RicciFlow.Analysis.Heat.DriftParabolicInteriorChildren

/-! # (Lc-1b) interior estimates for uniformly parabolic families, from the drift estimate

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50 (TeX 5331–5348, "standard
local derivative estimates").

`chartParabolicInteriorEstimate` proves the frozen child (Lc-1b)
`ChartParabolicInteriorEstimateStatement` (`LimitRowThm1550ChartBoundsSplit.lean`) outright.

*Route.* The library already has the Euclidean interior estimate for drift parabolic equations,
`RicciFlow.Analysis.Heat.DriftParabolic.driftParabolicJetFromSup` (proved; Bernstein gradient
bound and the cylinder bootstrap of `RicciFlow.Analysis.Parabolic.LocalCylinder`, no Schauder
theory). It is the same mechanism the window tied-limit tree uses (`limitRowHeatChartJet`). It is
stated time-last on `ℝ^m × ℝ` with a `DriftParabolicFamily` (open sets `W i` exhausting compacta).
The glue:

* for the compact `K ⊆ U` take `V`, `λ` from `UniformParabolicFamilyOn`; the order-`0` instance
  gives a threshold `N` after which the reads and coefficients are smooth on `V`, the equation
  holds on `V` and `A ≥ λ` on `V`;
* swap the coordinates by the linear isometry `(z, σ) ↦ (σ, z)` (`LinearIsometryEquiv.prodComm`)
  and use `W i = V'` for `i ≥ N`, `∅` before (`V'` the swapped `V`), so the family is a
  `DriftParabolicFamily` on `V'`;
* the swap preserves the norms of iterated derivatives, so the jet bounds of the swapped reads on
  the swapped `K` are the jet bounds of the reads on `K`.

`limitRowThm1550ChartBounds_of_driftInterior` is the add-only sibling of
`limitRowThm1550ChartBounds_of_children` with (Lc-1b) discharged.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open RicciFlow.Analysis.Heat.DriftParabolic
open scoped ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-- Iterated derivatives of a composition with a continuous linear equivalence on the right. -/
theorem iteratedFDeriv_comp_continuousLinearEquiv {G E F : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (g : G ≃L[ℝ] E) (f : E → F) (x : G) (i : ℕ) :
    iteratedFDeriv ℝ i (f ∘ g) x =
      (iteratedFDeriv ℝ i f (g x)).compContinuousLinearMap fun _ => (g : G →L[ℝ] E) := by
  simp only [← iteratedFDerivWithin_univ]
  simpa using g.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (mem_univ (g x)) i

/-- **(Lc-1b) proved**: interior estimates for uniformly parabolic families on `U ⊆ ℝ × ℝᵐ`,
from the drift interior estimate `driftParabolicJetFromSup` after swapping time to the end. -/
theorem chartParabolicInteriorEstimate : ChartParabolicInteriorEstimateStatement := by
  intro m U u hfam hC0 K hK hKU r
  obtain ⟨A, b, hloc⟩ := hfam
  obtain ⟨V, hVo, hKV, hVU, lam, hlam, hV⟩ := hloc K hK hKU
  obtain ⟨B0, hB0⟩ := hV 0
  obtain ⟨N, hN⟩ := eventually_atTop.1 hB0
  set sw := LinearIsometryEquiv.prodComm ℝ (EuclideanSpace ℝ (Fin m)) ℝ with hsw
  set V' : Set (EuclideanSpace ℝ (Fin m) × ℝ) := sw ⁻¹' V with hV'
  have hV'o : IsOpen V' := hVo.preimage sw.continuous
  set W : ℕ → Set (EuclideanSpace ℝ (Fin m) × ℝ) := fun i => if N ≤ i then V' else ∅ with hW
  have hWN : ∀ i, N ≤ i → W i = V' := fun i hi => by simp [hW, hi]
  have hW0 : ∀ i, ¬ N ≤ i → W i = ∅ := fun i hi => by simp [hW, hi]
  have hsm : ∀ {F : ℝ × EuclideanSpace ℝ (Fin m) → ℝ}, ContDiffOn ℝ ∞ F V →
      ContDiffOn ℝ ∞ (F ∘ sw) V' := fun hF =>
    hF.comp sw.contDiff.contDiffOn fun x hx => hx
  have hlift : ∀ {F : ℝ × EuclideanSpace ℝ (Fin m) → ℝ} (i : ℕ), (N ≤ i → ContDiffOn ℝ ∞ F V) →
      ContDiffOn ℝ ∞ (F ∘ sw) (W i) := by
    intro F i hF
    by_cases hi : N ≤ i
    · rw [hWN i hi]; exact hsm (hF hi)
    · rw [hW0 i hi]; exact contDiffOn_empty
  have hnorm : ∀ (F : ℝ × EuclideanSpace ℝ (Fin m) → ℝ) (x) (k : ℕ),
      ‖iteratedFDeriv ℝ k (F ∘ sw) x‖ = ‖iteratedFDeriv ℝ k F (sw x)‖ := fun F x k =>
    sw.norm_iteratedFDeriv_comp_right F x k
  have hP : DriftParabolicFamily V' W (fun i j l => A i j l ∘ sw) (fun i j => b i j ∘ sw)
      (fun i => u i ∘ sw) := by
    refine
      { isOpen := fun i => ?_
        subset := fun i => ?_
        exhausts := fun K' _ _ => ?_
        smooth_A := fun i j l => hlift i fun hi => (hN i hi).2.1 j l
        smooth_b := fun i j => hlift i fun hi => (hN i hi).2.2.1 j
        eqn := fun i x hx => ?_
        bound := fun K' _ hK' k => ?_
        elliptic := fun K' _ hK' => ?_ }
    · by_cases hi : N ≤ i
      · rw [hWN i hi]; exact hV'o
      · rw [hW0 i hi]; exact isOpen_empty
    · by_cases hi : N ≤ i
      · rw [hWN i hi]
      · rw [hW0 i hi]; exact empty_subset _
    · exact eventually_atTop.2 ⟨N, fun i hi => by rwa [hWN i hi]⟩
    · by_cases hi : N ≤ i
      · rw [hWN i hi] at hx
        have he := ((hN i hi).2.2.2 (sw x) hx).1
        have h2 := iteratedFDeriv_comp_continuousLinearEquiv sw.toContinuousLinearEquiv (u i) x 2
        have h1 := sw.toContinuousLinearEquiv.comp_right_fderiv (f := u i) (x := x)
        simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv] at h1 h2
        simp only [h1, h2, ContinuousLinearMap.comp_apply,
          ContinuousMultilinearMap.compContinuousLinearMap_apply,
          ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
          Function.comp_apply]
        have hv : ∀ j l : Fin m,
            (fun t : Fin 2 => (![(EuclideanSpace.single j (1 : ℝ), (0 : ℝ)),
              (EuclideanSpace.single l (1 : ℝ), 0)] t).swap) =
              ![((0 : ℝ), EuclideanSpace.single j (1 : ℝ)), (0, EuclideanSpace.single l 1)] := by
          intro j l; funext t; fin_cases t <;> rfl
        simp only [hsw, LinearIsometryEquiv.prodComm_apply, Prod.swap_prod_mk]
        simp only [hv]
        exact he
      · rw [hW0 i hi] at hx; exact absurd hx (notMem_empty x)
    · obtain ⟨Bk, hBk⟩ := hV k
      refine ⟨Bk, (hBk.and (eventually_ge_atTop N)).mono fun i hi x hx => ?_⟩
      have hq := hi.1.2.2.2 (sw x) (hK' hx)
      exact ⟨fun j l => by rw [hnorm]; exact hq.2.1 j l, fun j => by rw [hnorm]; exact hq.2.2.1 j⟩
    · refine ⟨lam, hlam, eventually_atTop.2 ⟨N, fun i hi x hx ξ => ?_⟩⟩
      exact ((hN i hi).2.2.2 (sw x) (hK' hx)).2.2.2 ξ
  have hf : ∀ i, ContDiffOn ℝ ∞ (u i ∘ sw) (W i) := fun i => hlift i fun hi => (hN i hi).1
  have hC0' : ∀ K', IsCompact K' → K' ⊆ V' → ∃ C : ℝ, ∀ᶠ i in atTop, ∀ x ∈ K',
      |(u i ∘ sw) x| ≤ C := by
    intro K' hK' hK'V
    obtain ⟨C, hC⟩ := hC0 (sw '' K') (hK'.image sw.continuous)
      ((image_subset_iff.2 hK'V).trans hVU)
    exact ⟨C, hC.mono fun i hi x hx => hi (sw x) (mem_image_of_mem _ hx)⟩
  have hKc : IsCompact (sw.symm '' K) := hK.image sw.symm.continuous
  have hKsub : sw.symm '' K ⊆ V' := by
    rintro _ ⟨q, hq, rfl⟩
    change sw (sw.symm q) ∈ V
    rw [LinearIsometryEquiv.apply_symm_apply]; exact hKV hq
  obtain ⟨C, hC⟩ := driftParabolicJetFromSup m V' W _ _ _ hV'o hP hf hC0' _ hKc hKsub r
  refine ⟨C, hC.mono fun i hi q hq => ?_⟩
  have h := hi (sw.symm q) (mem_image_of_mem _ hq)
  rwa [hnorm, LinearIsometryEquiv.apply_symm_apply] at h

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **(Lc-1) over (Lc-1a), (Lc-1c) and (Lc-1d)**, every `k`: the add-only sibling of
`limitRowThm1550ChartBounds_of_children` with (Lc-1b) discharged by
`chartParabolicInteriorEstimate`. -/
theorem limitRowThm1550ChartBounds_of_driftInterior {k : ℕ}
    (hA : LimitRowThm1550ChartC0BoundsStatement.{u} E k)
    (hC : LimitRowThm1550ChartParabolicStatement.{u} E k)
    (hD : LimitRowThm1550SliceBoundsStatement.{u} E k) :
    LimitRowThm1550ChartBoundsStatement.{u} E k :=
  limitRowThm1550ChartBounds_of_children hA chartParabolicInteriorEstimate hC hD

end RicciFlow.Bamler.Structure
