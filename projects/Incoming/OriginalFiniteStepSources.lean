/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeFiniteStep
import OriginalTrialCeilingSources

/-! # The scalar difference budget on the original sampled clocks -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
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

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

open DifferentialGeometry.Geometry DifferentialGeometry.Integral.DivergenceTheorem
local notation "Sc" => C^∞⟮II, M; ℝ⟯

local notation "PP" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
local notation "Vec" => Cₛ^∞⟮II; E, (fun p : M => TangentSpace II p)⟯

open Tensor0SBundle

local notation "Met" => SmoothRiemannianMetric II M

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- Keep the same physical poles, smooth density representatives,
terminal inclusion, and two scalar fields throughout the comparison. -/
def nativeSampleBudgetContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S →
  ∀ (α a T B : ℝ) (φ v : ℝ → Sc) (W : TopologicalSpace.Opens M)
      (h : SmoothRiemannianMetric II W) (ψ : M → ℝ),
    let g := S.family.metric
    let μ := fun s => riemannianVolumeMeasure II M (g s)
    let n : ℝ := Module.finrank ℂ E
    let m : ℝ := Module.finrank ℝ E
    α < a → a < T → 0 ≤ B → nativeAffinePotentialPath S α T φ v →
    (∀ t ∈ Ioo α T, ∀ x, -B ≤ S.scalar t x) →
    nativeUniformOpenLog S a T W → nativeTerminalMetricLimit S T W h →
    (∀ x ∈ (W : Set M), Tendsto (fun b => φ b x) (𝓝[<] T) (𝓝 (ψ x))) →
    (∀ s ∈ Ioo a T, IsFiniteMeasure (μ s) ∧ ∃ c : ℝ, 0 < c ∧ slabLogLaplacian S s c) →
    ∀ {X : Type*} [MetricSpace X] (ι : W → X),
      (∀ x y, edist (ι x) (ι y) ≤ riemannianEDistOf h x y) →
      ∀ (γ : ℝ → X) (l y Λ D₀ : ℝ), y ∈ Icc 0 l → 0 ≤ Λ →
        (∀ z ∈ Icc y l, z - y ≤ dist (γ y) (γ z) ∧ dist (γ y) (γ z) ≤ Λ * (z - y)) →
        ∀ (k : ∀ s, X → Lp ℝ 2 (μ s)) (ρ : ℝ → Sc) (f : M → ℝ),
          let ν := fun z s => nativeRowMeasure (μ s) (k s (γ z))
          (∀ x : W, f x = dist (γ y) (ι x)) →
          (∀ s ∈ Ioo a T, ⇑(ρ s) =ᵐ[μ s] k s (γ y) ∧
            (∀ x, 0 < ρ s x) ∧ hasRowCutoffs (g s) (ρ s) ∧
            ∃ C : ℝ, ν y s ≤ ENNReal.ofReal C • μ s) →
          (∀ z ∈ Icc y l, ∀ s ∈ Ioo a T,
            IsProbabilityMeasure (ν z s) ∧ (∀ᵐ x ∂ν z s, x ∈ (W : Set M)) ∧
            (∃ t : ℝ → M → ℝ, nativeJointTraceBound s T n B (ν z)
              (fun x => (T - s) * v s x + φ s x - ψ x + B * (T - s) ^ 2) t) ∧
            let A := dist (γ y) (γ z) / Real.sqrt (T - s)
            let F := fun x => min (f x / Real.sqrt (T - s)) A
            Measurable F ∧ (∀ x, F x ∈ Icc 0 A) ∧
            Integrable F (ν y s) ∧ Integrable (fun x => A - F x) (ν z s) ∧
            (∫ x, F x ∂ν y s) ≤ D₀ ∧ (∫ x, A - F x ∂ν z s) ≤ D₀) →
          ∀ (q w : ℕ → ℝ) (u V : ℕ → Sc) (C : ℝ),
            let t := fun i => T - q i
            let F := fun i => normGradSqFun (g (t i)) (fun x => Real.log (ρ (t i) x))
            let U := fun i x => (u i x - w i) / Real.sqrt (q i)
            let Z := fun i x => V i x / Real.sqrt (q i)
            let E₀ := fun i => nativeProfileEnergy (g (t i)) (ρ (t i)) (u i) (V i) (q i) (w i)
            Tendsto q atTop (𝓝 0) →
            (∀ i, 0 < q i ∧ t i ∈ Ioo a T ∧ (∀ x, normGradSqFun (g (t i)) (u i) x ≤ 1) ∧
              Integrable (F i) (ν y (t i)) ∧ q i * (∫ x, F i x ∂ν y (t i)) ≤ m / 2 + B * q i ∧
              Integrable (E₀ i) (ν y (t i))) →
            Tendsto (fun i => ∫ x, E₀ i x ∂ν y (t i)) atTop (𝓝 0) →
            nativeProfileControl (fun i z => ν z (t i)) U l y C q →
            (∀ᶠ i in atTop,
              1 / 2 ≤ (ν y (t i)).real {x | |U i x| ≤ 4 ∧ |Z i x| ≤ 4}) →
            Metric.ScalarDifferenceBudget γ y

/-- The full sequence is fixed before any plane parameter. The cutoff
and error estimates are uniform for all later admissible trial weights. -/
theorem native_sample_budget {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeSampleBudgetContract S := by
  intro hS α a T B φ v W h ψ g μ n m hα ha hB hφ hR ho hm hl hreg X inst ι hι
    γ l y Λ D₀ hy hΛ hdist k ρ f ν hf hρ hrows q w u V C t F U Z E₀ ht hs hE hshift hbox
  let N := n + B * (T - α)
  let P := 2 * n + 1 + B * (T - α)
  let σ := fun i => ν y (t i)
  have hP : 0 ≤ P := by
    have hT := sub_pos.mpr (hα.trans ha)
    unfold P n
    positivity
  have hy' : y ∈ Icc y l := ⟨le_rfl, hy.2⟩
  have htime (i : ℕ) : t i ∈ Ioo a T := (hs i).2.1
  have hclock (i : ℕ) : T - t i = q i := sub_sub_cancel _ _
  have hrow (i : ℕ) := hrows y hy' (t i) (htime i)
  obtain ⟨χ, hχ, hmass, hsmall⟩ := native_sampled_cutoffs S a T W ho q σ E₀
    (fun i => ⟨htime i, (hrow i).1, (hrow i).2.1, (hρ _ (htime i)).2.2.2⟩)
    (fun i => (hs i).2.2.2.2.2) hE
  let A₀ := fun i x => E₀ i x + q i * normGradSqFun (g (t i)) (χ i) x
  have htail := native_uniform_product (fun i => g (t i)) σ (fun i => ρ (t i)) q A₀ N
  have hdata (i : ℕ) :
      IsProbabilityMeasure (σ i) ∧ 0 < q i ∧ Integrable (A₀ i) (σ i) ∧
        (∀ x, 0 ≤ A₀ i x) ∧ Integrable (F i) (σ i) ∧ q i * (∫ x, F i x ∂σ i) ≤ N := by
    obtain ⟨hq, hi, hu, hiF, hqF, _⟩ := hs i
    obtain ⟨hg, hclosed⟩ := hφ.2.1 _ ⟨hα.trans hi.1, hi.2⟩
    refine ⟨(hrow i).1, hq, (hχ i).2.2.2.2.2.2, ?_, hiF, hqF.trans ?_⟩
    · intro x
      have hb := (native_physical_factors (g (t i)) hg hclosed (ρ (t i))
        (u i) (V i) (q i) (w i) hq x (hu x)).1
      exact add_nonneg hb (mul_nonneg hq.le (normGradSqFun_nonneg _ _ _))
    obtain ⟨h₁, h₂, _⟩ := native_trial_ceiling E α (t i) T B (hα.trans hi.1) hi.2 hB
    rw [h₁, ← hclock i]
    exact h₂
  have huTail := htail hdata hsmall
  obtain ⟨c, hc, hplanes⟩ := native_absorbed_slice (E := E) (M := M)
  obtain ⟨hscale, hbudget⟩ := native_finite_step γ y l Λ hy hdist
  apply hbudget q D₀ P c ht (fun i => (hs i).1) hP hc
  intro R hR'
  obtain ⟨C₁, hC₁, hlength⟩ := hplanes R hR'
  refine ⟨C₁, ?_⟩
  intro L _
  let H := Λ * (L : ℝ)
  have hH : 0 ≤ H := by unfold H; positivity
  obtain ⟨K, δ, hK, hδ, happly⟩ := hlength L H P hH hP
  have hprice := native_sampled_price _ _ _ _ _ _ hshift L H K hH hK.le
  filter_upwards [hprice, huTail K δ hδ, hmass.eventually_lt_const hδ, hbox]
    with i hpi hprod hloss hQ
  let j := y + L * Real.sqrt (q i)
  let A := dist (γ y) (γ j) / Real.sqrt (q i)
  let f₀ := fun x => min (f x / Real.sqrt (q i)) A
  obtain ⟨hq, hi, hu, hiF, hqF, _⟩ := hs i
  obtain ⟨hj, hprice'⟩ := hpi
  have hj' : j ∈ Icc y l := ⟨le_add_of_nonneg_right (by positivity), hj⟩
  have hA : A ∈ Icc (L : ℝ) H := hscale L (q i) (by positivity) hq hj
  obtain ⟨hν, _, _, hclip⟩ := hrows j hj' (t i) hi
  rw [hclock i] at hclip
  obtain ⟨hf₀, hb₀, hi₀, hi₁, hd₀, hd₁⟩ := hclip
  obtain ⟨hμ, hlog⟩ := hreg (t i) hi
  obtain ⟨he, hp, hcut, cap, hcap⟩ := hρ (t i) hi
  obtain ⟨hg, hclosed⟩ := hφ.2.1 _ ⟨hα.trans hi.1, hi.2⟩
  obtain ⟨hcomp, hsub, hχ', hχ0, hiχ, _⟩ := hχ i
  have htrial := native_selected_trial S hS α (t i) T B φ v (hα.trans hi.1) hi.2 hB
    hφ hR hμ hlog (k _ (γ y)) (ρ _) cap he hp hcut (hrow i).1 hcap hiF
  rw [hclock i] at htrial
  obtain ⟨Y, θ, τ, β, hβ, hyDist, hθ, hτ, hiθ, hgrad, htrace, hsquare⟩ :=
    htrial hqF W h ψ hm hl ι hι (γ y) (γ j) _ hcomp hsub K hK
  have hτ' (z : ℝ) (hz : z ∈ Icc y l) :
      Integrable τ (ν z (t i)) ∧ (∫ x, τ x ∂ν z (t i)) ≤ P ∧
      (∫ x, 1 - θ x ∂ν z (t i)) ≤ P / (2 * K) := by
    obtain ⟨_, hw, ⟨r, hr⟩, _⟩ := hrows z hz (t i) hi
    rw [hclock i] at hr
    exact htrace (ν z) r hw hr
  obtain ⟨_, hG, _, hG'⟩ := hprod θ τ hgrad.1 hgrad.2.1 hgrad.2.2.1 hgrad.2.2.2
  refine happly (g (t i)) hg hclosed (ρ _) (k _ (γ y)) hp he (hrow i).1
    (u i) (V i) (q i) (w i) hq hu Y (χ i) θ τ A β D₀ f₀ hA hβ hb₀ hcomp hχ' hχ0
    hθ hτ hloss.le (hτ' y hy').2.2 hG hG' ?_ ?_ ?_
  · intro x hx
    have hh := hyDist ⟨x, hsub hx⟩ hx
    unfold f₀
    rw [show f x = _ from hf ⟨x, hsub hx⟩]
    exact hh
  · intro x hx hU
    exact hsquare x hx _ _ _ (hu x) hU
  · intro hd
    have hU : Measurable (U i) :=
      (((u i).contMDiff.continuous.measurable.sub measurable_const).div_const _)
    have hZ : Measurable (Z i) := (V i).contMDiff.continuous.measurable.div_const _
    have hset : MeasurableSet {x | |U i x| ≤ 4 ∧ |Z i x| ≤ 4} :=
      (measurableSet_le hU.abs measurable_const).inter (measurableSet_le hZ.abs measurable_const)
    exact hprice' R c C₁ A D₀ P f₀ (χ i) θ τ _ (by linarith) hc (zero_le_one.trans hC₁)
      hA (hrow i).1 hν hU hf₀ τ.contMDiff.continuous.measurable hb₀ hτ
      hi₀ hi₁ hd₀ hd₁ (fun z hz => ⟨(hτ' z hz).1, (hτ' z hz).2.1⟩) hiχ hiθ hd hset hQ

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_sample_budget))

end DifferentialGeometry.PDE.RicciFlow
end
