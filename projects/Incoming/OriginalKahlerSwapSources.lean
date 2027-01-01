/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeKahlerSwap
import OriginalKahlerForcingSources
import RicciFlow.Analysis.Complex.CanonicalKahlerParallelism
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback

/-! # The line interchange for original closed (1,1) forms -/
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

/-- Derive the chart identities for the actual form.
The interchange remains valid even without positivity. -/
def nativeChartSwapContract : Prop :=
  ∀ Ω : DifferentialForm II M 2, IsReal11 Ω →
    DifferentialForm.exteriorDerivative Ω = 0 → ∀ x : M,
    let c := chartAt E x
    let α := DifferentialForm.chartPullback c Ω
    let G := fun (z u v : E) => α z ![u, Complex.I • v]
    nativeClosedChart c.target G ∧
      ∀ z ∈ c.target, ∀ v w, nativeKahlerForcing (fun p => G p w w) v v z =
        nativeKahlerForcing (fun p => G p v v) w w z

open IsManifold ComplexManifold.PotentialCurrent

omit [FiniteDimensional ℂ E] in
/-- Closedness and type (1,1) on M give the Euclidean identities
on the entire open chart target. -/
theorem native_chart_swap : nativeChartSwapContract (E := E) (M := M) := by
  intro Ω ho hc x c α G
  have hr : c ∈ maximalAtlas II ∞ M := chart_mem_maximalAtlas x
  have hj : c ∈ maximalAtlas 𝓘(ℂ, E) ∞ M := chart_mem_maximalAtlas x
  have he := contMDiffOn_of_mem_maximalAtlas hr
  have hs := contMDiffOn_symm_of_mem_maximalAtlas hr
  have hd (z : E) (hz : z ∈ c.target) : ContDiffAt ℝ ∞ α z :=
    (DifferentialForm.contDiffOn_chartPullback c hs Ω).contDiffAt
      (c.open_target.mem_nhds hz)
  have hi (z : E) (hz : z ∈ c.target) (a b : E) :
      α z ![Complex.I • a, Complex.I • b] = α z ![a, b] := by
    let m := mfderiv II II c.symm z
    have hpair (u v : E) : α z ![u, v] = Ω (c.symm z) ![m u, m v] := by
      change Ω (c.symm z) (fun i => m (![u, v] i)) = _
      apply congrArg (Ω (c.symm z))
      funext i
      fin_cases i <;> rfl
    have hm (u : E) : JJ (c.symm z) (m u) = m (Complex.I • u) :=
      canonicalJ_mfderiv_symm hj hz u
    rw [hpair, hpair, ← hm a, ← hm b]
    exact ho _ _ _
  suffices h : nativeClosedChart c.target G from ⟨h, native_kahler_swap E c.target G h⟩
  refine ⟨c.open_target, ?_, ?_, ?_, ?_⟩
  · intro z hz a b
    exact (ContinuousAlternatingMap.apply ℝ E ℝ ![a, Complex.I • b]).contDiff.contDiffAt.comp
      z (hd z hz)
  · intro z hz a b
    exact twistedForm_symm (α z) (J₀ E) J₀_J₀ (hi z hz) a b
  · intro z hz a b
    exact hi z hz a (Complex.I • b)
  · intro z hz a b u
    have hzero : extDeriv α z = 0 := by
      unfold α
      rw [← DifferentialForm.chartPullback_exteriorDerivative c he hs Ω hz, hc]
      rfl
    have h₁ := CanonicalKahler.extDeriv_two α z
      ((hd z hz).differentiableAt (by simp)) a b (Complex.I • u)
    rw [hzero] at h₁
    have h₂ : (fun p => G p a (Complex.I • b)) = fun p => -α p ![a, b] := by
      funext p
      simp only [G, smul_smul, Complex.I_mul_I, neg_one_smul]
      simpa [update_pair_one] using (α p).map_update_smul ![a, b] 1 (-1 : ℝ) b
    rw [h₂, fderiv_fun_neg]
    change (0 : ℝ) = _ at h₁
    change fderiv ℝ (fun p => α p ![b, Complex.I • u]) z a =
      fderiv ℝ (fun p => α p ![a, Complex.I • u]) z b +
        -(fderiv ℝ (fun p => α p ![a, b]) z (Complex.I • u))
    linarith only [h₁]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_chart_swap))

end DifferentialGeometry.PDE.RicciFlow
end
