/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgeExistence
import RicciFlow.Analysis.Heat.Evolving.OneFormUniqueness
import RicciFlow.Analysis.Heat.Evolving.OneFormSolutionLinear

/-! The one-form heat propagator is selected from the proved classical
existence theorem. Its actual equation, initial value, uniqueness and
linearity are consequences of the construction. -/

noncomputable section
open Set Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M]

variable (g : ℝ → SmoothRiemannianMetric I M) {s t : ℝ} (hst : s < t)
  (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (univ ×ˢ Icc s t))
  (hflow : ∀ r ∈ Icc s t, ∀ x (v w : TangentSpace I x),
    HasDerivWithinAt (fun a => (g a).inner x v w)
      (-2 * ricciTensor (g r) x v w) (Icc s t) r)

/-- A selected actual classical evolution of the prescribed smooth datum.
Values outside the given time interval have no asserted meaning. -/
def oneFormHeatEvolution (η : Tensor0SField (I := I) (M := M) ∞ 1) :
    ℝ → Tensor0SField (I := I) (M := M) ∞ 1 :=
  (exists_oneForm_heat_solution g hst hg hflow η).choose

/-- The constructed evolution starts from the original smooth one-form. -/
theorem oneFormHeatEvolution_initial (η : Tensor0SField (I := I) (M := M) ∞ 1) :
    oneFormHeatEvolution g hst hg hflow η s = η :=
  (exists_oneForm_heat_solution g hst hg hflow η).choose_spec.1

/-- The selected evolution has actual joint smoothness and the pointwise
one-form heat equation on the original closed interval. -/
theorem oneFormHeatEvolution_isSolution (η : Tensor0SField (I := I) (M := M) ∞ 1) :
    IsOneFormHeatSolution g s t (oneFormHeatEvolution g hst hg hflow η) :=
  (exists_oneForm_heat_solution g hst hg hflow η).choose_spec.2

/-- Every classical solution with the same initial value agrees with the
constructed evolution throughout the closed interval. -/
theorem oneFormHeatEvolution_unique
    (η : Tensor0SField (I := I) (M := M) ∞ 1)
    {alpha : ℝ → Tensor0SField (I := I) (M := M) ∞ 1}
    (ha : IsOneFormHeatSolution g s t alpha) (hinit : alpha s = η) :
    EqOn alpha (oneFormHeatEvolution g hst hg hflow η) (Icc s t) := by
  apply ha.eqOn_of_initial_eq_of_contMDiffOn
    (hg.comp (contMDiffOn_snd.prodMk contMDiffOn_fst) (fun _ hp => ⟨hp.2, hp.1⟩))
    (oneFormHeatEvolution_isSolution g hst hg hflow η)
  · intro r hr x v w
    exact (hflow r ⟨hr.1.le, hr.2.le⟩ x v w).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
  · rw [oneFormHeatEvolution_initial]
    exact hinit

include hst hg hflow in
/-- Classical existence and uniqueness on the specified closed interval.
Uniqueness is equality on that interval, not at unspecified outside times. -/
theorem exists_unique_oneForm_heat_solution
    (η : Tensor0SField (I := I) (M := M) ∞ 1) :
    ∃ alpha : ℝ → Tensor0SField (I := I) (M := M) ∞ 1,
      alpha s = η ∧ IsOneFormHeatSolution g s t alpha ∧
        ∀ beta, IsOneFormHeatSolution g s t beta → beta s = η → EqOn beta alpha (Icc s t) := by
  exact ⟨oneFormHeatEvolution g hst hg hflow η,
    oneFormHeatEvolution_initial g hst hg hflow η,
    oneFormHeatEvolution_isSolution g hst hg hflow η,
    fun _ hb hb0 => oneFormHeatEvolution_unique g hst hg hflow η hb hb0⟩

/-- The actual terminal-time one-form heat propagator as a real linear map
on smooth covectors. Its linearity follows from the proved equation and
uniqueness; it is not included as an assumption. -/
def oneFormHeatMap :
    Tensor0SField (I := I) (M := M) ∞ 1 →ₗ[ℝ] Tensor0SField (I := I) (M := M) ∞ 1 where
  toFun η := oneFormHeatEvolution g hst hg hflow η t
  map_add' η ζ := by
    have h := oneFormHeatEvolution_unique g hst hg hflow (η + ζ)
      ((oneFormHeatEvolution_isSolution g hst hg hflow η).add
        (oneFormHeatEvolution_isSolution g hst hg hflow ζ))
      (by rw [oneFormHeatEvolution_initial, oneFormHeatEvolution_initial])
    exact (h ⟨hst.le, le_rfl⟩).symm
  map_smul' c η := by
    have h := oneFormHeatEvolution_unique g hst hg hflow (c • η)
      ((oneFormHeatEvolution_isSolution g hst hg hflow η).smul c)
      (by rw [oneFormHeatEvolution_initial])
    exact (h ⟨hst.le, le_rfl⟩).symm

/-- The propagator's value is the terminal value of the constructed
classical solution. -/
theorem oneFormHeatMap_apply (η : Tensor0SField (I := I) (M := M) ∞ 1) :
    oneFormHeatMap g hst hg hflow η = oneFormHeatEvolution g hst hg hflow η t := rfl

end RicciFlow.Analysis.Heat.Evolving
