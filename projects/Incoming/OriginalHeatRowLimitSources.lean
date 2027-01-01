/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeHeatRowLimit
import OriginalRowDifferenceSources

/-! # Completed physical rows from proper scalar heat -/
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
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- One original source time. Only the regular scalar heat and its
pointwise terminal values are supplied. No kernel, Jensen inequality,
or Lipschitz estimate is a premise. -/
def nativeRegularToRowsContract {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D)
    {G X : Type*} [MetricSpace X] (j : G → M) (i : G → X) : Prop :=
  IsSolutionOn S → DenseRange i → ∀ s T : ℝ, s < T → nativeVarianceGeometry S s T →
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M (S.family.metric s)
    IsFiniteMeasure μ →
    ∀ (A : ℝ → ℝ) (K : ℝ), Tendsto A (𝓝[<] T) (𝓝 K) →
      (∀ r ∈ Ioo s T, 0 ≤ A r) →
      (∀ x y, ∃ (l : ℝ → ℝ) (δ : ℝ), Tendsto l (𝓝[<] T) (𝓝 δ) ∧
        δ ≤ dist (i x) (i y) ∧ ∀ᶠ r in 𝓝[<] T, 0 ≤ l r ∧
          riemannianEDistOf (S.family.metric r) (j x) (j y) ≤ ENNReal.ofReal (l r)) →
      ∀ (L : ℝ → M → (M →ᵇ ℝ) →ₗ[ℝ] ℝ) (u : (M →ᵇ ℝ) → ℝ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯),
        (∀ r ∈ Ioo s T, ∀ x, nativeHeatFunctional μ (A r) (L r x)) →
        (∀ f, nativeInteriorHeat S s T (u f)) →
        (∀ f, ∀ r ∈ Ioo s T, ∀ x, u f r x = L r x f) →
        ∀ F : G → (M →ᵇ ℝ) → ℝ,
          (∀ y f, Tendsto (fun r => u f r (j y)) (𝓝[<] T) (𝓝 (F y f))) →
          ∃! k : X → Lp ℝ 2 μ, nativeHeatRowFamily μ i K (T - s) F k

/-- A fixed original source and a regular terminal trace give one
completed probability family with both change-of-pole bounds. -/
theorem native_regular_to_rows {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D)
    {G X : Type*} [MetricSpace X] (j : G → M) (i : G → X) :
    nativeRegularToRowsContract S j i := by
  intro hS hi s T hs hG
  dsimp only
  intro hμ A K hlim ha hd L u hL hu he F hf
  let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M (S.family.metric s)
  have ht : ∀ᶠ r in 𝓝[<] T, r ∈ Ioo s T := Ioo_mem_nhdsLT hs
  have hk : 0 ≤ K := ge_of_tendsto hlim (ht.mono ha)
  have hp (y : G) : ∃ P : (M →ᵇ ℝ) →ₗ[ℝ] ℝ, nativeHeatFunctional μ K P ∧
      ∀ f, P f = F y f := by
    refine native_heat_limit μ T A K hlim (fun r => L r (j y))
      (ht.mono fun r hr => hL r hr (j y)) (F y) ?_
    intro f
    exact (hf y f).congr' (ht.mono fun r hr => he f r hr (j y))
  choose P hP hval using hp
  have hF : F = fun y f => P y f := funext fun y => funext fun f => (hval y f).symm
  rw [hF]
  refine native_completed_variation (S.family.metric s) i hi (T - s) K
    (sub_pos.mpr hs) hk P hP ?_
  intro f
  have hm (r : ℝ) (hr : r ∈ Ioo s T) (x : M) :=
    native_heat_moment μ (A r) (ha r hr) (L r x) (hL r hr x) f
  have hj (r : ℝ) (hr : r ∈ Ioo s T) (x : M) :
      u f r x ^ 2 ≤ u (f * f) r x := by
    rw [he f r hr, he (f * f) r hr]
    exact (hm r hr x).1
  have hb (r : ℝ) (hr : r ∈ Ioo s T) (x : M) : |u f r x| ≤ ‖f‖ := by
    rw [he f r hr]
    exact (hm r hr x).2.1
  have hpair (a : ℝ → ℝ) (c : ℝ) (hc : Tendsto a (𝓝[<] T) (𝓝 c))
      (hh : ∀ r ∈ Ioo s T, 0 ≤ a r ∧ ∀ x, L r x (f * f) ≤ a r ^ 2) :
      ∀ x y, |P x f - P y f| ≤ c / Real.sqrt (2 * (T - s)) * dist (i x) (i y) := by
    have hbound : ∀ᶠ r in 𝓝[<] T, 0 ≤ a r ∧ ∀ x, u (f * f) r x ≤ a r ^ 2 :=
      ht.mono fun r hr => ⟨(hh r hr).1,
        fun x => (he (f * f) r hr x).trans_le ((hh r hr).2 x)⟩
    obtain ⟨V, hV, _⟩ := native_terminal_evaluation S j i hS hi s T hs hG
      (u f) (u (f * f)) (hu f) (hu (f * f)) hj ‖f‖ (norm_nonneg _) hb
      a c hc hbound hd (fun y => F y f) (fun y => hf y f)
    intro x y
    rw [hval, hval, ← hV.1 x, ← hV.1 y]
    exact hV.2 _ _
  intro x y
  let N := ‖BoundedContinuousFunction.toLp 2 μ ℝ f‖
  exact ⟨hpair (fun _ => ‖f‖) ‖f‖ tendsto_const_nhds
      (fun r hr => ⟨norm_nonneg _, fun z => (hm r hr z).2.2.1⟩) x y,
    hpair (fun r => Real.sqrt (A r) * N) (Real.sqrt K * N)
      ((Real.continuous_sqrt.continuousAt.tendsto.comp hlim).mul_const N)
      (fun r hr => ⟨mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _),
        fun z => (hm r hr z).2.2.2⟩) x y⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_regular_to_rows))

end DifferentialGeometry.PDE.RicciFlow
end
