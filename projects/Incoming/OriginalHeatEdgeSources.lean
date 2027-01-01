/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeHeatEdge
import OriginalTraceFatouSources

/-! # The regular edge at the limiting distance -/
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

/-- The distance bound tends to the actual projected distance. There is
no substitution of the intrinsic terminal distance for that limit. -/
def nativeRegularEdgeContract {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) {G : Type*} (j : G → M) : Prop :=
  IsSolutionOn S → ∀ s T : ℝ, s < T → nativeVarianceGeometry S s T →
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M (S.family.metric s)
    IsFiniteMeasure μ →
    ∀ (A : ℝ → ℝ) (L : ℝ → M → (M →ᵇ ℝ) →ₗ[ℝ] ℝ) (u : (M →ᵇ ℝ) → ℝ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯),
      (∀ r ∈ Ioo s T, 0 ≤ A r ∧ ∀ z, nativeHeatFunctional μ (A r) (L r z)) →
      (∀ f, nativeInteriorHeat S s T (u f)) →
      (∀ f, ∀ r ∈ Ioo s T, ∀ z, u f r z = L r z f) →
      ∀ F : G → (M →ᵇ ℝ) → ℝ,
        (∀ y f, Tendsto (fun r => u f r (j y)) (𝓝[<] T) (𝓝 (F y f))) →
        ∀ x y : G, ∀ (l : ℝ → ℝ) (δ : ℝ), Tendsto l (𝓝[<] T) (𝓝 δ) →
        (∀ᶠ r in 𝓝[<] T, 0 ≤ l r ∧
          riemannianEDistOf (S.family.metric r) (j x) (j y) ≤ ENNReal.ofReal (l r)) →
        ∀ f : M →ᵇ ℝ, let q := T - s
                      (F y f - F x f) ^ 2 ≤ δ ^ 2 * ((F x (f * f) - F x f ^ 2) / (2 * q) +
                        3 * ‖f‖ ^ 2 * δ / (2 * q * Real.sqrt (2 * q)))

/-- The fourth moment is needed only on proper slices. At the terminal
clock only the first moment at both ends and second at the start occur. -/
theorem native_regular_edge {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) {G : Type*} (j : G → M) :
    nativeRegularEdgeContract S j := by
  intro hS s T hs hg
  dsimp only
  intro hμ A L u hL hu he F hf x y l δ hl hd f
  let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M (S.family.metric s)
  have hm (a : M →ᵇ ℝ) (r : ℝ) (hr : r ∈ Ioo s T) (z : M) :=
    native_heat_moment μ (A r) (hL r hr).1 (L r z) ((hL r hr).2 z) a
  have hj (a : M →ᵇ ℝ) (r : ℝ) (hr : r ∈ Ioo s T) (z : M) :
      u a r z ^ 2 ≤ u (a * a) r z := by
    rw [he a r hr, he (a * a) r hr]
    exact (hm a r hr z).1
  have hb (a : M →ᵇ ℝ) (r : ℝ) (hr : r ∈ Ioo s T) (z : M) : |u a r z| ≤ ‖a‖ := by
    rw [he a r hr]
    exact (hm a r hr z).2.1
  have hr (a : M →ᵇ ℝ) := native_log_variance S hS s T hg (u a) (u (a * a))
    (hu a) (hu _) (hj a) ‖a‖ (norm_nonneg _) (hb a)
  have hq : Tendsto (fun t => 2 * (t - s)) (𝓝[<] T) (𝓝 (2 * (T - s))) :=
    ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).sub_const s).const_mul 2
  have hp := mul_pos two_pos (sub_pos.mpr hs)
  have ht := (((hf x (f * f)).sub ((hf x f).pow 2)).div hq hp.ne').add
    ((hl.const_mul (3 * ‖f‖ ^ 2)).div (hq.mul hq.sqrt) (mul_pos hp (Real.sqrt_pos.mpr hp)).ne')
  apply le_of_tendsto_of_tendsto (((hf y f).sub (hf x f)).pow 2) ((hl.pow 2).mul ht)
  filter_upwards [Ioo_mem_nhdsLT hs, hd] with t h hv
  apply native_heat_edge (S.family.metric t) (t - s) ‖f‖ (sub_pos.mpr h.1) (norm_nonneg _)
    (u f t) (u (f * f) t) (u ((f * f) * (f * f)) t)
    ((u f t).contMDiff.of_le (by decide)) ((u (f * f) t).contMDiff.of_le (by decide))
    (hr f t h) (hr (f * f) t h) _ (j x) (j y) _ hv.1 hv.2
  intro z
  refine ⟨hj f t h z, ?_, ?_⟩
  · rw [he _ t h]
    exact (hm f t h z).2.2.1
  rw [he _ t h]
  refine (hm (f * f) t h z).2.2.1.trans ?_
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_mul_le f f).trans_eq (sq _).symm) 2

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_regular_edge))

end DifferentialGeometry.PDE.RicciFlow
end
