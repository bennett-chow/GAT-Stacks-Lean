/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevWidePotentialRepair

/-! # The slab rows are almost static and almost selfsimilar

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_weak_bckwds_pseudo` hypotheses (ii),
(iii) (l.7169–7171).

* `weakBckwdsDevSlabRowsAlmostStatic`: the call-site child
  `WeakBckwdsDevSlabRowsAlmostStaticStatement` of the (PW-P) repair. Take
  `δ j = max (ε i) (D i)⁻¹` at `i = L.subsequence (ξ j)`. Then `δ → 0`, `δ < 1`, the row binders
  `h.static`, `h.selfsimilar` pass from `ε i` to `δ j` by the `.mono` lemmas, and the band
  `[T - δ⁻¹, T] ⊆ [T - D i, T] ⊆ [kernelStart, T]` lies in the slab of the limit row. The slab
  row is `(X i).data.S.timeRestrict _`, which has the source base metric, so all other fields
  transfer unchanged.
* `weakBckwdsDevNoExpansionCurvPastWidePotential'_of_leaves''`: the frozen (PW-P) over (PW-R),
  (PW-W), (T), (K′), (G′) only.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The slab rows are almost static and almost selfsimilar** (Bamler III
`Lem_weak_bckwds_pseudo` (ii), (iii), l.7169–7171), with `δ j = max (ε i) (D i)⁻¹` at
`i = L.subsequence (ξ j)`. Only the row binders `h.static`, `h.selfsimilar`, `h.kernel_start`,
`h.window_tendsto` and `h.tolerance_tendsto` are used. -/
theorem weakBckwdsDevSlabRowsAlmostStatic :
    WeakBckwdsDevSlabRowsAlmostStaticStatement.{u} E := by
  intro n Y X D ε y U ψ h t L ξ hξ hD
  have hσ : Tendsto (fun j => L.subsequence (ξ j)) atTop atTop :=
    (L.strictMono.comp hξ).tendsto_atTop
  refine ⟨fun j => max (ε (L.subsequence (ξ j))) (D (L.subsequence (ξ j)))⁻¹, ?_, fun j => ?_⟩
  · have h1 := h.tolerance_tendsto.comp hσ
    have h2 := (tendsto_inv_atTop_zero.comp h.window_tendsto).comp hσ
    have h3 := h1.max h2
    rw [max_self] at h3
    exact h3
  · have hDj : 1 < D (L.subsequence (ξ j)) := hD j
    have hε1 : ε (L.subsequence (ξ j)) < 1 := (h.static (L.subsequence (ξ j))).epsilon_lt_one
    have hδ1 : max (ε (L.subsequence (ξ j))) (D (L.subsequence (ξ j)))⁻¹ < 1 :=
      max_lt hε1 (inv_lt_one_of_one_lt₀ hDj)
    have hst := (h.static (L.subsequence (ξ j))).mono (le_max_left _ _) hδ1
    have hss := (h.selfsimilar (L.subsequence (ξ j))).mono (le_max_left _ _) hδ1
    have hinv : (max (ε (L.subsequence (ξ j))) (D (L.subsequence (ξ j)))⁻¹)⁻¹ ≤
        D (L.subsequence (ξ j)) :=
      inv_le_of_inv_le₀ (by linarith) (le_max_right _ _)
    have hks := h.kernel_start (L.subsequence (ξ j))
    have hdom : Icc (splittingStart (X (L.subsequence (ξ j))).time
        (max (ε (L.subsequence (ξ j))) (D (L.subsequence (ξ j)))⁻¹) 1)
        (X (L.subsequence (ξ j))).time ⊆
        Icc (X (L.subsequence (ξ j))).kernelStart (X (L.subsequence (ξ j))).time := by
      refine Icc_subset_Icc_left ?_
      simp only [splittingStart, one_pow, mul_one]
      linarith
    exact ⟨⟨hst.epsilon_pos, hst.epsilon_lt_one, hst.radius_pos, hdom, hst.ricci_energy,
      hst.scalar_upper, hst.scalar_lower⟩,
      ⟨hss.epsilon_pos, hss.epsilon_lt_one, hss.radius_pos, hdom, hss.tensor_error,
      hss.scalar_error, hss.scalar_lower⟩⟩

/-- **The frozen (PW-P) over (PW-R), (PW-W), (T), (K′) and (G′)**: J100's
`weakBckwdsDevNoExpansionCurvPastWidePotential_of_leaves'` with the slab-row child discharged by
`weakBckwdsDevSlabRowsAlmostStatic`. -/
theorem weakBckwdsDevNoExpansionCurvPastWidePotential'_of_leaves''
    (hrad : WeakBckwdsDevNoExpansionCurvPastWideRadiusStatement.{u} E)
    (hW : WeakBckwdsDevNoExpansionCurvPastWideKernelW1Statement.{u} E)
    (htr : LimitRowRadiusW1TransportStatement.{u} E)
    (hpk : LimitRowRadiusW1PointKernelStatement'.{u} E)
    (hreg : LimitRowRadiusW1LimitRegularStatement'.{u} E) :
    WeakBckwdsDevNoExpansionCurvPastWidePotentialStatement.{u} E :=
  weakBckwdsDevNoExpansionCurvPastWidePotential_of_leaves' hrad hW
    weakBckwdsDevSlabRowsAlmostStatic htr hpk hreg

end RicciFlow.Bamler.Structure
