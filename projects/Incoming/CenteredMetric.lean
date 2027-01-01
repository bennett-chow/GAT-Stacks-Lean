/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import CenteredInputs

/-! # Constructing the Kähler metric of a regular elliptic output -/

noncomputable section

open Set MeasureTheory Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.ComplexDifferential FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof
open scoped Manifold ContDiff Topology ENNReal

open Filter MeasureTheory.RegularMassChart
open private real_dir imag_dir from RicciFlow.Analysis.Elliptic.ChartDisks
open private closed_add ddc_closed from RicciFlow.Analysis.Complex.LocalPotentialEnergyConvergence

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    [T2Space G] [SigmaCompactSpace G]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩

local notation "I" => 𝓘(ℝ, E)
local notation "JJ" => canonicalRealTangentJ (E := E) (M := G)

open Matrix
open scoped Matrix ComplexOrder
local notation "d" => Module.finrank ℂ E
local notation "ι" => Fin d

variable {S : Type*}

omit [T2Space G] [SigmaCompactSpace G] in
private theorem centered_smooth {C : RegularMassChart G S d} {A : Form E G 2}
    {e : G → Module.Basis ι ℂ E} (chart : CenteredChart C A e)
    {u : G → ℝ} (sm : ∀ x, ContDiffAt ℝ ∞ (u ∘ C.chart x) 0) :
    ContMDiff I 𝓘(ℝ) ∞ u := by
  intro x
  let c := extChartAt I x
  let L := (e x).equivFun.toContinuousLinearEquiv
  let p := fun y => L (c y - c x)
  have hp : ContMDiffAt I 𝓘(ℝ, ι → ℂ) ∞ p x :=
    (L.contDiff.restrict_scalars ℝ).contMDiff.contMDiffAt.comp x
      (contMDiffAt_extChartAt.sub contMDiffAt_const)
  have hp0 : p x = 0 := by simp [p]
  have hu : ContDiffAt ℝ ∞ (u ∘ C.chart x) (p x) := hp0.symm ▸ sm x
  refine (hu.contMDiffAt.comp x hp).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_extChartAt_source («I» := I) x).mem_nhds (mem_extChartAt_source x)]
    with y hy
  simp only [Function.comp_apply, (chart x).1, p]
  change u y = u (c.symm (c x + (e x).equivFun.symm ((e x).equivFun (c y - c x))))
  rw [LinearEquiv.symm_apply_apply, add_sub_cancel, c.left_inv hy]

omit [FiniteDimensional ℂ E] in
private theorem affine_second (f : E → ℝ) (a : E) (e : Module.Basis ι ℂ E)
    (w : ι → ℂ) :
    let g := fun z => f (a + e.equivFun.symm z)
    fderiv ℝ (fderiv ℝ g) 0 w w =
      fderiv ℝ (fderiv ℝ f) a (e.equivFun.symm w) (e.equivFun.symm w) := by
  let R := e.equivFun.symm.toContinuousLinearEquiv
  let L : (ι → ℂ) ≃L[ℝ] E :=
    { R.toLinearEquiv.restrictScalars ℝ with
      continuous_toFun := R.continuous
      continuous_invFun := R.symm.continuous }
  let F := fun z => f (a + z)
  change fderiv ℝ (fderiv ℝ (F ∘ L)) 0 w w = _
  have h : fderiv ℝ F = fun z => fderiv ℝ f (a + z) := funext fun _ => fderiv_comp_add_left a
  rw [ContinuousLinearEquiv.comp_right_fderiv_fderiv L, map_zero, h,
    fderiv_comp_add_left, add_zero]
  rfl

omit [T2Space G] [SigmaCompactSpace G] in
/-- The preferred coordinates identify the two real Hessian directions.
The translation and the change of basis have no second derivative term. -/
theorem centered_levi (C : RegularMassChart G S d) (A : Form E G 2)
    (e : G → Module.Basis ι ℂ E) : CenteredLevi C A e := by
  intro chart u sm
  have hu := centered_smooth chart sm
  refine ⟨hu, fun x v => ?_⟩
  let F := fun z : E => u ((extChartAt I x).symm z)
  let a := extChartAt I x x
  have hess (w : ι → ℂ) : fderiv ℝ (fderiv ℝ (u ∘ C.chart x)) 0 w w =
      fderiv ℝ (fderiv ℝ F) a ((e x).equivFun.symm w) ((e x).equivFun.symm w) := by
    rw [show u ∘ C.chart x = fun z => F (a + (e x).equivFun.symm z) from
      funext fun z => congrArg u ((chart x).1 z)]
    exact affine_second F a (e x) w
  have dc : manifoldDdc JJ u hu x ![v, JJ x v] =
      (fderiv ℝ (fderiv ℝ F) a v v +
        fderiv ℝ (fderiv ℝ F) a (Complex.I • v) (Complex.I • v)) / 2 := by
    refine (manifoldDdc_eq_modelDdc u hu x v (JJ x v)).trans ?_
    change modelDdc F a v (JJ x v) = _
    rw [FCapacityNineConsumers.canonicalRealTangentJ_eq_smul (E := E) x v,
      modelDdc, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
    ring
  change A x ![v, JJ x v] + manifoldDdc JJ u hu x ![v, JJ x v] = _
  rw [(chart x).2, dc, spatialMatrix, Matrix.chartValue, Matrix.chartValue, add_mulVec,
    dotProduct_add, Complex.add_re, Real.chartLevi_quadratic (sm x), real_dir, imag_dir]
  simp only [star_star, Real.axisHessian, Real.axisDerivative_eq_second (sm x), hess,
    map_smul, LinearEquiv.symm_apply_apply, Complex.ofReal_re]
  ring

variable [TopologicalSpace S] [MeasurableSpace S] [T2Space S] [BorelSpace S]

/-- The regular node determines a Kähler metric. Both its quadratic
evaluation and its mass come from the very same spatial matrix. -/
theorem centered_metric (C : RegularMassChart G S d) (A : Form E G 2)
    (e : G → Module.Basis ι ℂ E) : CenteredMetric C A e := by
  intro chart closed Λ V _ _ L σ μ r P m model frame u ru hu h herm form vol v rv
  obtain ⟨_, du⟩ := centered_levi C A e chart u ru.1
  obtain ⟨hv, dv⟩ := centered_levi C A e chart v rv.1
  let B := A + manifoldDdc JJ v hv
  have hB : IsClosedReal11 B := closed_add _ _ closed (ddc_closed ⟨v, hv⟩)
  have pos (x : G) : PosAt B x := by
    intro w hw
    refine (dv x w).symm ▸ ?_
    have hn : star ((e x).equivFun w) ≠ 0 :=
      star_ne_zero.mpr ((e x).equivFun.map_ne_zero_iff.mpr hw)
    exact mul_pos two_pos (Complex.lt_def.mp ((rv.2.1 x).dotProduct_mulVec_pos hn)).1
  let g := formMetric B hB.2 pos
  have mg : MetricOfForm g B := metricOfForm_formMetric B hB.2 pos
  have eg := metricOfForm_canonicalFundamentalForm mg
  have pg (x : G) : FrameQuadratic (e x) g x (C.spatialMatrix v x) :=
    fun w => (mg x w w).trans (dv x w)
  have ph (x : G) : FrameQuadratic (e x) h x (C.spatialMatrix u x) := by
    intro w
    refine Eq.trans ?_ (du x w)
    rw [← form]
    exact ((canonicalFundamentalForm_apply h herm x w (JJ x w)).trans (herm x w w)).symm
  refine ⟨g, hv, ⟨metricOfForm_hermitian mg, ?_⟩, eg, ?_, pg⟩
  · rw [eg]
    exact hB.1
  · exact chart_top_volume C h g L σ μ r P m model frame u ru v rv vol
      (fun x => ⟨e x, ph x, pg x⟩)

end MMPCheck.Projective
end
