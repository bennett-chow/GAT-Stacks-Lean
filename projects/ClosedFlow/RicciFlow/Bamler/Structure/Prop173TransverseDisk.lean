/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173Skeleton

/-! # Transverse disks for Proposition 17.3

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_Slicing`
(lines ~6425–6452) and the main proof of `Prop_eps_reg_codim_4_weaker`
(lines ~7290–7346); see the project notes,
"Selection from the quantitative slicing proof".

The frozen `TwoSplitTransverseDiskStatement` asks only for the composite
`z ↦ y_t(Ψ t z)` to be differentiable and `C¹`-close to the identity on the closed
radius-three disk, with no regularity of `Ψ` itself. It therefore follows from a
covering statement: on a tail, at every time `t ∈ [-2,-1]`, every point of the open
radius-four disk is a value of the two coordinates at a point of one fixed potential
sublevel. Choosing such a preimage for each value makes the composite equal to the
identity on the open radius-four disk, so its derivative is exactly the identity.

The covering statement is the named open child
`TwoSplitCoordinateCoverStatement`. Its source proof is the limit argument: the
normalized rows subconverge, the tolerances tend to zero so the limit is static and
splits off `ℝ²` with the coordinates converging to the `ℝ²` coordinate, a compact
section `{p∞} × B̄(0,4) × [-2,-1]` lies in the regular part, and smooth convergence
together with the quantitative inverse function theorem gives the covering and one
potential bound on the witnesses.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- **Child (coordinate covering).** Bamler III, main proof of
`Prop_eps_reg_codim_4_weaker` (`RF-30-arxiv-2.tex` ~7322: the limit splits off
`\mathbb{R}^2` and the coordinates `y_i` converge smoothly to the projection) and
the choice of a regular value with nonempty fiber in `Prop_Slicing` (~6425–6452).
On a tail of normalized rows, at every time `t ∈ [-2,-1]`, every point `z` of the
open radius-four disk equals `y_t(x)` for some `x` with
`f(x,t) ≤ F₀`, for one fixed `F₀`. Source argument: by contradiction pass to an
`𝔽`-convergent subsequence; the limit is static and splits off `ℝ²` with
`y → ` the `ℝ²` coordinate; a compact section `{p∞} × B̄(0,4) × [-2,-1]` lies in
the regular part; smooth convergence makes `y_t` composed with the convergence
charts `C¹`-close to the identity there, the quantitative inverse function theorem
gives the covering, and convergence of the potentials gives `F₀`. -/
def TwoSplitCoordinateCoverStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ),
  NormalizedTwoSplitRows A X δ y →
  ∃ F₀ : ℝ, ∀ᶠ i in atTop, ∀ t ∈ Icc (-2 : ℝ) (-1),
    ∀ z : EuclideanSpace ℝ (Fin 2), ‖z‖ < 4 →
      ∃ x : (X i).data.M, WithLp.toLp 2 (fun j => y i j t x) = z ∧
        kernelPotential (X i).data.S.base.metric (X i).kernel t 0 (X i).data.basepoint x
          ≤ F₀

/-- The transverse disks from the coordinate covering: choose one witness for each
value of the open radius-four disk. -/
theorem twoSplitTransverseDisk_of_cover
    (hCover : TwoSplitCoordinateCoverStatement.{u} E) :
    TwoSplitTransverseDiskStatement.{u} E := by
  classical
  intro hdim A X δ y hrows
  obtain ⟨F₀, hev⟩ := hCover hdim A X δ y hrows
  refine ⟨F₀, hev.mono fun i hi => ?_⟩
  let Ψ : ℝ → EuclideanSpace ℝ (Fin 2) → (X i).data.M := fun t z =>
    if h : t ∈ Icc (-2 : ℝ) (-1) ∧ ‖z‖ < 4 then (hi t h.1 z h.2).choose
    else (X i).data.basepoint
  have hΨval (t : ℝ) (ht : t ∈ Icc (-2 : ℝ) (-1)) (z : EuclideanSpace ℝ (Fin 2))
      (hz : ‖z‖ < 4) : WithLp.toLp 2 (fun j => y i j t (Ψ t z)) = z := by
    have h : t ∈ Icc (-2 : ℝ) (-1) ∧ ‖z‖ < 4 := ⟨ht, hz⟩
    have hΨ : Ψ t z = (hi t ht z hz).choose := dite_eq_left_of_eq_true (eq_true h)
    rw [hΨ]
    exact (hi t ht z hz).choose_spec.1
  have hΨpot (t : ℝ) (ht : t ∈ Icc (-2 : ℝ) (-1)) (z : EuclideanSpace ℝ (Fin 2))
      (hz : ‖z‖ < 4) :
      kernelPotential (X i).data.S.base.metric (X i).kernel t 0 (X i).data.basepoint
        (Ψ t z) ≤ F₀ := by
    have h : t ∈ Icc (-2 : ℝ) (-1) ∧ ‖z‖ < 4 := ⟨ht, hz⟩
    have hΨ : Ψ t z = (hi t ht z hz).choose := dite_eq_left_of_eq_true (eq_true h)
    rw [hΨ]
    exact (hi t ht z hz).choose_spec.2
  have hlt (z : EuclideanSpace ℝ (Fin 2)) (hz : z ∈ Metric.closedBall 0 3) : ‖z‖ < 4 := by
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    linarith
  have heq (t : ℝ) (ht : t ∈ Icc (-2 : ℝ) (-1)) (z : EuclideanSpace ℝ (Fin 2))
      (hz : z ∈ Metric.closedBall 0 3) :
      (fun z => WithLp.toLp 2 (fun j => y i j t (Ψ t z))) =ᶠ[𝓝 z] id := by
    have hopen : {w : EuclideanSpace ℝ (Fin 2) | ‖w‖ < 4} ∈ 𝓝 z :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds (hlt z hz)
    filter_upwards [hopen] with w hw
    exact hΨval t ht w hw
  have hderiv (t : ℝ) (ht : t ∈ Icc (-2 : ℝ) (-1)) (z : EuclideanSpace ℝ (Fin 2))
      (hz : z ∈ Metric.closedBall 0 3) :
      HasFDerivAt (fun z => WithLp.toLp 2 (fun j => y i j t (Ψ t z)))
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) z :=
    (hasFDerivAt_id z).congr_of_eventuallyEq (heq t ht z hz)
  refine ⟨Ψ, fun t ht z hz => (hderiv t ht z hz).differentiableAt, ?_, ?_, ?_⟩
  · intro t ht z hz
    rw [(hderiv t ht z hz).fderiv, sub_self, norm_zero]
    norm_num
  · intro t ht
    rw [hΨval t ht 0 (by simp)]
    simp
  · exact fun t ht z hz => hΨpot t ht z (hlt z hz)

end RicciFlow.Bamler.Structure
