/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import FrameRealization

/-! # Matching the same smoothed metrics to the interior jets -/

noncomputable section

open Bundle Set Filter Manifold ComplexManifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
open scoped Manifold ContDiff BigOperators

open MeasureTheory DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Topology ENNReal

open MeasureTheory.RegularMassChart
open Matrix

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    {B : Type*} [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℂ, F) ∞ B]

local notation "I" => 𝓘(ℝ, E)
local notation "IF" => 𝓘(ℝ, F)

variable [T2Space G] [CompactSpace G] [T2Space B]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "vol" => riemannianVolumeMeasure I G

open ContinuousLinearMap
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open MixedTrace
open ComplexManifold.PotentialCurrent
open FCapacityCanonicalApproximation FCapacityPotentialRicciFlow
open FCapacityReferenceVolumeRicciProof FCapacityPotentialRicciFlowProof
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow

open scoped Matrix ComplexOrder

local notation "n" => Module.finrank ℂ E
local notation "κ" => Fin n

variable {S : Type*}
private local instance (Ω : TopologicalSpace.Opens G) : MeasurableSpace Ω := borel Ω
private local instance (Ω : TopologicalSpace.Opens G) : BorelSpace Ω := ⟨rfl⟩


omit [T2Space G] [CompactSpace G] in
private theorem restrict_ddc (Ω : TopologicalSpace.Opens G) (u : C^∞⟮I, G; ℝ⟯)
    (sm : ContMDiff I 𝓘(ℝ) ∞ (u ∘ (Subtype.val : Ω → G))) (x : Ω) (v w : E) :
    manifoldDdc J u u.contMDiff x.val ![v,w] =
      manifoldDdc J _ sm x ![v,w] := by
  have eq : (fun z => u ((extChartAt I x.val).symm z)) =ᶠ[𝓝 (extChartAt I x.val x.val)]
      (fun z => u ((extChartAt I x).symm z).val) :=
    (Ω.chartAt_subtype_val_symm_eventuallyEq (H := E) (x := x)).fun_comp u
  have sec : fderiv ℝ (fderiv ℝ (fun z => u ((extChartAt I x.val).symm z)))
      (extChartAt I x.val x.val) =
      fderiv ℝ (fderiv ℝ (fun z => u ((extChartAt I x).symm z).val))
        (extChartAt I x.val x.val) := eq.fderiv.fderiv_eq
  refine (manifoldDdc_eq_modelDdc u u.contMDiff x.val v w).trans (Eq.trans ?_
    (manifoldDdc_eq_modelDdc _ sm x v w).symm)
  change modelDdc (fun z => u ((extChartAt I x.val).symm z)) (extChartAt I x.val x.val) v w = _
  rw [modelDdc, sec]
  rfl

omit [T2Space G] [CompactSpace G] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ G] in
private theorem smooth_chart (x : G) (e : Module.Basis κ ℂ E) (u : G → ℝ)
    (sm : ContMDiff I 𝓘(ℝ) ∞ u) :
    ContDiffAt ℝ ∞ (fun z => u ((extChartAt I x).symm
      (extChartAt I x x + e.equivFun.symm z))) 0 := by
  let c := extChartAt I x
  have hs : ContMDiffAt I I ∞ c.symm (c x) :=
    (contMDiffWithinAt_extChartAt_symm_range_self («I» := I) x).contMDiffAt
      (by change range (id : E → E) ∈ 𝓝 _; simp)
  let L := e.equivFun.symm.toContinuousLinearEquiv
  have ht := (sm.contMDiffAt.comp (c x) hs).contDiffAt
  have hn : ContDiffAt ℝ ∞ (fun z => c x + L z) 0 :=
    contDiffAt_const.add (L.contDiff.restrict_scalars ℝ).contDiffAt
  have out := (show ContDiffAt ℝ ∞ (u ∘ c.symm) (c x + L 0) by simpa using ht).comp 0 hn
  exact out

omit [T2Space G] [CompactSpace G] in
/-- The same compact metric gives the chosen jet on the original open.
The extra matrix is linear in the scalar thickening parameter. -/
theorem compact_jet (Ω : TopologicalSpace.Opens G) (C : RegularMassChart Ω S n)
    (e : Ω → Module.Basis κ ℂ E) (A : Form E G 2) (A' : Form E Ω 2)
    (h g : SmoothRiemannianMetric I G) (u : C^∞⟮I, G; ℝ⟯) (V : S → ℝ) (δ : ℝ) :
    CompactJet Ω C e A A' h g u V δ := by
  intro chart agree pot hh hg form x H pair v
  let w := u ∘ (Subtype.val : Ω → G)
  have sm : ContMDiff I 𝓘(ℝ) ∞ w := u.contMDiff.comp contMDiff_subtype_val
  have hs (y : Ω) : ContDiffAt ℝ ∞ (w ∘ C.chart y) 0 := by
    rw [show w ∘ C.chart y = fun z => w ((extChartAt I y).symm
      (extChartAt I y y + (e y).equivFun.symm z)) from
        funext fun z => congrArg w ((chart y).1 z)]
    exact smooth_chart y (e y) w sm
  obtain ⟨sw, quad⟩ := centered_levi C A' e chart w hs
  have ev := quad x v
  change A' x ![v,J x v] + manifoldDdc J w sw x ![v,J x v] = _ at ev
  have fv : C.chartValue x V = w ∘ C.chart x := funext fun z => (pot (C.chart x z)).symm
  have gv : g.inner x.val v v = canonicalFundamentalForm g x.val ![v,J x.val v] := by
    erw [canonicalFundamentalForm_apply g hg, hg]
  have hv : canonicalFundamentalForm h x.val ![v,J x.val v] =
      2 * H.chartValue (star ((e x).equivFun v)) := by
    erw [canonicalFundamentalForm_apply h hh, hh]
    exact pair v
  have hj : (J x.val v : E) = (J x v : E) :=
    (FCapacityNineConsumers.canonicalRealTangentJ_eq_smul (E := E) x.val v).trans
      (FCapacityNineConsumers.canonicalRealTangentJ_eq_smul (E := E) x v).symm
  erw [gv, form, form_add_apply, form_add_apply, form_smul_apply, hv, agree,
    restrict_ddc Ω u sw x v (J x.val v), hj]
  change A' x ![v,J x v] + δ * _ + manifoldDdc J w sw x ![v,J x v] = _
  rw [jetMatrix, fv, add_right_comm (C.background x), ← spatialMatrix,
    Matrix.chartValue, Matrix.chartValue, add_mulVec, dotProduct_add, Complex.add_re]
  simp only [smul_mulVec, dotProduct_smul, Complex.smul_re, smul_eq_mul]
  unfold Matrix.chartValue at ev
  linarith only [ev]

end MMPCheck.Projective
end
