/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeKahlerConnection
import OriginalKahlerSwapSources
import RicciFlow.Analysis.Complex.CanonicalKahlerParallelism
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback

/-! # Real connection on each actual chart -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold

local notation "II" => 𝓘(ℝ, E)
local notation "JJ" => ComplexManifold.canonicalRealTangentJ (E := E) (M := M)

open FCapacityCanonicalApproximation

open ComplexManifold

/-- Use precisely the original pulled-back entries in each chart. -/
def nativeChartConnectionContract : Prop :=
  ∀ Ω : DifferentialForm II M 2, IsReal11 Ω → (∀ y, PosAt Ω y) →
    DifferentialForm.exteriorDerivative Ω = 0 → ∀ x : M,
    let c := chartAt E x
    let α := DifferentialForm.chartPullback c Ω
    ∃ G : E → E →L[ℝ] E →L[ℝ] ℝ, (∀ z a b, G z a b = α z ![a, Complex.I • b]) ∧
      nativePositiveChart c.target G ∧ nativeConnectionData c.target G

open IsManifold ComplexManifold.PotentialCurrent
local notation "Alt" => (E [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Bilin" => (E →L[ℝ] E →L[ℝ] ℝ)

private def chart_twist : Alt →L[ℝ] Bilin where
  toFun α := LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (twistedForm α (J₀ E)))
  map_add' _ _ := by ext a b; rfl
  map_smul' _ _ := by ext a b; rfl
  cont := by
    refine continuous_clm_apply.mpr fun a => continuous_clm_apply.mpr fun b => ?_
    exact (ContinuousAlternatingMap.apply ℝ E ℝ ![a, Complex.I • b]).continuous

/-- The positive twisted form has a smooth inverse on the chart.
Raising there uses exactly its real entries in the original coordinates. -/
theorem native_chart_connection : nativeChartConnectionContract (E := E) (M := M) := by
  intro Ω ho hp hc x c α
  let G := fun z => chart_twist (α z)
  have hG (z a b : E) : G z a b = α z ![a, Complex.I • b] := rfl
  suffices h : nativePositiveChart c.target G from
    ⟨G, hG, h, native_kahler_connection E c.target G h⟩
  refine ⟨(native_chart_swap Ω ho hc x).1, ?_⟩
  intro z hz
  have hr : c ∈ maximalAtlas II ∞ M := chart_mem_maximalAtlas x
  have hj : c ∈ maximalAtlas 𝓘(ℂ, E) ∞ M := chart_mem_maximalAtlas x
  have hs := contMDiffOn_symm_of_mem_maximalAtlas hr
  have hd : ContDiffAt ℝ ∞ α z :=
    (DifferentialForm.contDiffOn_chartPullback c hs Ω).contDiffAt
      (c.open_target.mem_nhds hz)
  refine ⟨(chart_twist (E := E)).contDiff.contDiffAt.comp z hd, ?_⟩
  intro v hv
  have hm : c.MDifferentiable II II := mdifferentiable_chart x
  let m := mfderiv II II c.symm z
  have hn : m v ≠ 0 := by
    have hi : Function.Injective m := (hm.symm.mfderiv hz).injective
    exact fun h => hv (hi (h.trans (map_zero m).symm))
  have h₁ : JJ (c.symm z) (m v) = m (Complex.I • v) :=
    canonicalJ_mfderiv_symm hj hz v
  have h₂ : G z v v = Ω (c.symm z) ![m v, JJ (c.symm z) (m v)] := by
    rw [h₁, hG]
    change Ω (c.symm z) (fun i => m (![v, Complex.I • v] i)) = _
    apply congrArg (Ω (c.symm z))
    funext i
    fin_cases i <;> rfl
  rw [h₂]
  exact hp _ _ hn

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_chart_connection))

end DifferentialGeometry.PDE.RicciFlow
end
