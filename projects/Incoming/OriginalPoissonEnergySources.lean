/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePoissonEnergy
import OriginalChartOpenMassSources
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback

/-! # Velocity energy in the fixed reference volume -/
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
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
variable [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open FCapacityCanonicalApproximation
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

open ComplexManifold

open scoped Matrix.Norms.Elementwise

local notation "Frame" => Module.Basis (Fin (Module.finrank ℝ E)) ℝ E
local notation "JJ" => canonicalRealTangentJ (E := E) (M := M)

/-- The same integrable majorant works in every chart and all
directions. The constant is fixed before the intermediate form. -/
def nativeVelocityEnergyContract : Prop :=
  ∀ (h θ : DifferentialForm II M 2) (B : Sc) (hh : IsReal11 h) (hp : ∀ y, PosAt h y),
    IsReal11 θ → (∀ y, PosAt θ y) → DifferentialForm.exteriorDerivative θ = 0 →
    ∀ {N : ℕ} (x : Fin N → M) (r : Fin N → ℝ),
    let c := fun i => chartAt E (x i)
    let U := fun i => Metric.ball (c i (x i)) (r i)
    let V := fun i => Metric.ball (c i (x i)) (2 * r i)
    let p := fun i => ((c i).symm : E → M)
    (∀ i, 0 < r i ∧ Metric.closedBall (c i (x i)) (3 * r i) ⊆ (c i).target) →
    (∀ y : M, ∃ i z, z ∈ U i ∧ p i z = y) →
    let q := metricOfPositiveReal11Form JJ h canonicalRealTangentJ_sq hh hp
    let μ := riemannianVolumeMeasure II M q
    let A := volumeRatio θ h
    ∀ β S : ℝ, 0 < β → 0 < S → ∃ P : ℝ, 0 ≤ P ∧ ∀ u : Sc,
      let Ω := θ + manifoldDdc JJ u u.contMDiff
      ∀ (ho : IsReal11 Ω) (hop : ∀ y, PosAt Ω y),
      let G := volumeRatio Ω h
      let g := metricOfPositiveReal11Form JJ Ω canonicalRealTangentJ_sq ho hop
      (∀ y, β ≤ G y) → nativeCoverJets U p G S →
      ∀ (w : Sc) (X : ℝ), (∀ y, ‖w y‖ ≤ X) →
        (∀ y, ΔG g w y = 2 * (B y - A y) / G y) →
        ∃ H : M → ℝ, Integrable H μ ∧ (∀ y, 0 ≤ H y) ∧ (∫ y, H y ∂μ) ≤ P * X ∧
          ∀ i, ∀ z ∈ V i, ∀ v : E, ‖v‖ ≤ 1 → ‖fderiv ℝ (w ∘ p i) z v‖ ^ 2 ≤ H (p i z)

open IsManifold ComplexManifold.PotentialCurrent

omit [T2Space M] [Nontrivial E] [CompactSpace M] [ConnectedSpace M] in
private theorem chart_gradient_square (Ω : DifferentialForm II M 2) (ho : IsReal11 Ω)
    (hop : ∀ y, PosAt Ω y) (w : Sc) (x : M) (z v : E) (hz : z ∈ (chartAt E x).target) :
    let c := chartAt E x
    let g := metricOfPositiveReal11Form JJ Ω canonicalRealTangentJ_sq ho hop
    let y := c.symm z
    ‖fderiv ℝ (w ∘ c.symm) z v‖ ^ 2 ≤ g.inner y (gradFun g w y) (gradFun g w y) *
      DifferentialForm.chartPullback c Ω z ![v, Complex.I • v] := by
  intro c g y
  have hr : c ∈ maximalAtlas II ∞ M := chart_mem_maximalAtlas x
  have hj : c ∈ maximalAtlas 𝓘(ℂ, E) ∞ M := chart_mem_maximalAtlas x
  let m := mfderiv II II c.symm z
  have he : g.inner y (m v) (m v) =
      DifferentialForm.chartPullback c Ω z ![v, Complex.I • v] := by
    rw [metricOfPositiveReal11Form_inner JJ Ω canonicalRealTangentJ_sq ho hop,
      show JJ y (m v) = m (Complex.I • v) from canonicalJ_mfderiv_symm hj hz v]
    change _ = Ω y (fun i => m (![v, Complex.I • v] i))
    apply congrArg (Ω y)
    funext i
    fin_cases i <;> rfl
  have hd := mvfderiv_comp_apply z (w.contMDiff.mdifferentiable (by simp) y)
    ((contMDiffAt_symm_of_mem_maximalAtlas hr hz).mdifferentiableAt (by simp)) v
  rw [mvfderiv_eq_fderiv] at hd
  change fderiv ℝ (w ∘ c.symm) z v = mfderiv II 𝓘(ℝ, ℝ) w y (m v) at hd
  have hcs := SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq g y (gradFun g w y) (m v)
  rw [he, inner_gradFun] at hcs
  rw [Real.norm_eq_abs, sq_abs, hd]
  exact hcs

/-- Keep the density weight on the geometric gradient and
absorb the uniform order and density floor into one constant. -/
theorem native_velocity_energy : nativeVelocityEnergyContract (E := E) (M := M) := by
  intro h θ B hh hp ht htp hc N x r c U V p hr hcov q μ A β S hβ hS
  obtain ⟨R, hR, _, hfirst⟩ := native_first_ball_derivative h θ (Module.finBasis ℝ E)
    hh hp ht htp hc x r hr hcov β S hβ hS
  let q₀ := metricOfPositiveReal11Form JJ θ canonicalRealTangentJ_sq ht htp
  have ha : riemannianVolumeDensity q q₀ = A := funext
    (MixedTrace.gram_compatibility E M θ h h ht hh hh htp hp).2.1
  have hA : ContMDiff II 𝓘(ℝ, ℝ) ∞ A := ha ▸ riemannianVolumeDensity_contMDiff q q₀
  let D : Sc := ⟨fun y => B y - A y, B.contMDiff.sub hA⟩
  have hr₀ := zero_le_one.trans hR
  have hrβ := div_nonneg hr₀ hβ.le
  refine ⟨R / β * (∫ y, |2 * D y| ∂μ), mul_nonneg hrβ (integral_nonneg fun _ => abs_nonneg _),
    ?_⟩
  intro u Ω ho hop G g hlo hj w X hw hΔ
  have he : riemannianVolumeDensity q g = G := funext
    (MixedTrace.gram_compatibility E M Ω h h ho hh hh hop hp).2.1
  have heq (y) : ΔG g w y = 2 * D y / riemannianVolumeDensity q g y := by
    rw [he]
    exact hΔ y
  obtain ⟨hi, hn, hE⟩ := native_poisson_energy q g D w X hw heq
  let Z := fun y => riemannianVolumeDensity q g y * g.inner y (gradFun g w y) (gradFun g w y)
  refine ⟨fun y => R / β * Z y, hi.const_mul _, fun y => mul_nonneg hrβ (hn y), ?_, ?_⟩
  · rw [integral_const_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hE hrβ
  intro i z hz v hv
  have hz' : z ∈ (c i).target := (hr i).2
    (Metric.closedBall_subset_closedBall (by linarith [(hr i).1] : 2 * r i ≤ 3 * r i)
      (Metric.ball_subset_closedBall hz))
  have h₁ := ((hfirst u ho hop hlo hj i z (Metric.ball_subset_closedBall hz)).1 v).2
  have h₂ := h₁.trans (mul_le_of_le_one_right hr₀
    (pow_le_one₀ (norm_nonneg _) hv))
  have h₃ : R ≤ R / β * riemannianVolumeDensity q g (p i z) := by
    rw [he, div_mul_eq_mul_div]
    exact (le_div_iff₀ hβ).mpr (mul_le_mul_of_nonneg_left (hlo _) hr₀)
  refine (chart_gradient_square Ω ho hop w (x i) z v hz').trans
    ((mul_le_mul_of_nonneg_left (h₂.trans h₃) (metric_inner_self_nonneg g (p i z)
      (gradFun g w (p i z)))).trans_eq ?_)
  dsimp only [Z, p, c]
  ring

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_velocity_energy))

end DifferentialGeometry.PDE.RicciFlow
end
