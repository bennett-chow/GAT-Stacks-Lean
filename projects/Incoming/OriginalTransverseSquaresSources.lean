/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeTransverseSquares
import OriginalRestartTestingSources

/-! # Choose a compact transverse trial after both clocks -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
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

open DifferentialGeometry.Tensor.Coordinates

/-- Choose one adjoint first. Any two interior times satisfying the
one-sided divergence estimates then give a compact transverse source. -/
def nativeTransverseTrialContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ a T B K₀ d : ℝ, nativeVarianceGeometry S a T →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure II M (g t)
    ∀ (k : ∀ t, Lp ℝ 2 (μ t)) (ρ : ℝ → Sc) (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ),
    let ν := fun t => nativeRowMeasure (μ t) (k t)
    nativeFisherFamily S a T B K₀ d ρ → (∀ t ∈ Ioo a T, ⇑(ρ t) =ᵐ[μ t] k t) →
    nativeFixedPoleHeat a T ν P →
    (∀ s ∈ Ioo a T, ∀ e ∈ Ioo s T, nativeForcingHeat S s e T P) →
    ∀ b c : ℝ, a < b → b < c → c < T →
    ∀ Z : ∀ x : M, TangentSpace II x,
    @Measurable M (TangentBundle II M) (borel M) (borel (TangentBundle II M))
      (fun x => (⟨x, Z x⟩ : TangentBundle II M)) →
    (∀ᵐ x ∂μ c, (g c).inner x (Z x) (Z x) ≤ 1) →
    let m := ∫ x, ρ c x * (g c).inner x (Z x) (Z x) ∂μ c
    ∃ W, nativeAdjointDynamics g ρ b c Z W ∧
    ∀ s t : ℝ, b < s → s < t → t < c →
    ∃ A C : Vec, (∀ x, A x = W (c - s) x) ∧ (∀ x, C x = W (c - t) x) ∧
      let F := rowAdjointDivergence (g s) (ρ s) A
      let G := rowAdjointDivergence (g t) (ρ t) C
      Integrable (fun x => F x ^ 2) (ν s) ∧ Integrable (fun x => G x ^ 2) (ν t) ∧
      ∀ l η θ : ℝ, 0 < l → 0 < η → 0 ≤ θ → l / 8 ≤ t - s →
      (T - s) + (T - t) ≤ 21 * l / 16 →
      m - 2 * (T - s) * (∫ x, F x ^ 2 ∂ν s) ≤ 16 * θ →
      2 * (T - t) * (∫ x, G x ^ 2 ∂ν t) - m ≤ 16 * θ →
      ∃ (φ : Sc) (f : M →ᵇ ℝ), HasCompactSupport φ ∧ (∀ x, f x = φ x) ∧
        (∫ x, (φ x + 2 * (T - s) * F x) ^ 2 ∂ν s) ≤ l * η ∧
        ∃ v : Sc, (∀ x, v x = P s c f x) ∧
          let R := fun x => gradFun (g c) v x - Z x
          let err := fun x => ρ c x * (g c).inner x (R x) (R x)
          Integrable err (μ c) ∧ (∫ x, err x ∂μ c) ≤ 4 * η + 168 * θ

open private fisher_reweight from RicciFlow.Geometry.Flow.RicciFlow.NativeFisherAction

omit [SigmaCompactSpace M] [T2Space M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [FiniteDimensional ℂ E] in
private lemma scaled_source (σ : Measure M) (F : M → ℝ) (q δ : ℝ) (hδ : 0 < δ)
    (ha : ∃ h : ℕ → Sc, (∀ j, HasCompactSupport (h j)) ∧
      Tendsto (fun j => ∫ x, (F x - h j x) ^ 2 ∂σ) atTop (𝓝 0)) :
    ∃ (φ : Sc) (f : M →ᵇ ℝ), HasCompactSupport φ ∧ (∀ x, f x = φ x) ∧
      (∫ x, (φ x + 2 * q * F x) ^ 2 ∂σ) ≤ δ := by
  obtain ⟨h, hs, ht⟩ := ha
  have hlim := ht.const_mul ((2 * q) ^ 2)
  rw [mul_zero] at hlim
  obtain ⟨j, hj⟩ := (hlim.eventually (gt_mem_nhds hδ)).exists
  let φ : Sc := ⟨fun x => -(2 * q) * h j x, contMDiff_const.mul (h j).contMDiff⟩
  have hφ : HasCompactSupport φ :=
    HasCompactSupport.mul_left (f := fun _ => -(2 * q)) (hs j)
  obtain ⟨L, hL⟩ := (hφ : IsCompact (tsupport φ)).exists_bound_of_continuousOn
    φ.contMDiff.continuous.continuousOn
  have hb (x) : ‖φ x‖ ≤ max L 0 := by
    by_cases hx : x ∈ tsupport φ
    · exact (hL x hx).trans (le_max_left _ _)
    rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact le_max_right _ _
  refine ⟨φ, BoundedContinuousFunction.ofNormedAddCommGroup φ φ.contMDiff.continuous
    (max L 0) hb, hφ, fun _ => rfl, ?_⟩
  have he : (fun x => (φ x + 2 * q * F x) ^ 2) =
      fun x => (2 * q) ^ 2 * (F x - h j x) ^ 2 := by
    funext x
    change (-(2 * q) * h j x + 2 * q * F x) ^ 2 = _
    ring
  rw [he, integral_const_mul]
  exact hj.le

/-- Select the source after the two clocks. The two cross terms evaluate
one gradient of the same heat path against the same terminal vector. -/
theorem native_transverse_trial {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeTransverseTrialContract S := by
  intro hS a T B K₀ d hg g μ k ρ P ν hf he hν hP b c hb hbc hc Z hz hu m
  obtain ⟨W, hw, hdiv⟩ := native_fisher_adjoint S hS a T B K₀ d hg k ρ P hf he hν hP
    b c hb hbc hc Z hz hu
  refine ⟨W, hw, ?_⟩
  intro s t hs hst htc
  obtain ⟨A, hA, hF, _, ha, hps⟩ := hdiv s ⟨hs, hst.trans htc⟩
  obtain ⟨C, hC, hG, _, _, hpt⟩ := hdiv t ⟨hs.trans hst, htc⟩
  refine ⟨A, C, hA, hC, ?_⟩
  intro F G
  refine ⟨hF, hG, ?_⟩
  intro l η θ hl hη hθ hgap hsum h1 h2
  obtain ⟨φ, f, hφ, hfφ, herr⟩ :=
    scaled_source (ν s) F (T - s) (l * η) (mul_pos hl hη) ha
  refine ⟨φ, f, hφ, hfφ, herr, ?_⟩
  obtain ⟨e, hce, het⟩ := exists_between hc
  have hase := hb.trans hs
  have hste := hst.trans (htc.trans hce)
  have hs' : s ∈ Ioo a T := ⟨hase, hste.trans het⟩
  have ht' : t ∈ Ioo a T := ⟨hase.trans hst, (htc.trans hce).trans het⟩
  have hc' : c ∈ Ioo a T := ⟨hb.trans hbc, hc⟩
  have hpe := hP s hs' e ⟨hste, het⟩
  obtain ⟨u, hheat, hcont, h0, hm, L, hL⟩ := hpe s ⟨le_rfl, hste⟩ f φ hfφ
  have hinit (x) := (h0 x).trans (hfφ x).symm
  have hmatch := hm c ⟨hst.trans htc, hce.le⟩
  refine ⟨u c, hmatch, ?_⟩
  obtain ⟨hip, hiφF, hpair⟩ := hps φ hφ f hfφ (u c) hmatch
  have hp (r) (hr : r ∈ Ioo a T) (x) := ((hf.2.1 r hr).2 x).1.1
  have hmg : Measurable G :=
    (((ρ t).contMDiff.inv₀ fun x => (hp t ht' x).ne').mul
      (divergence_g_contMDiff (g t) C)).continuous.measurable
  have hshort : nativeInteriorHeat S t T u :=
    ⟨hheat.1.mono (prod_mono (Ioo_subset_Ioo_left hst.le) Subset.rfl),
      fun r hr => hheat.2 r ⟨hst.trans hr.1, hr.2⟩⟩
  obtain ⟨_, hiuG, hpair'⟩ := native_smooth_restart_pair S hS a T B K₀ d hg k ρ P hf he hν
    c hc' Z hz hu t e ht'.1 htc hce het (hP t ht' e ⟨htc.trans hce, het⟩) G hmg hG hpt
    (P s t f) u hshort (hcont.mono (prod_mono (Icc_subset_Icc_left hst.le) Subset.rfl))
    (hm t ⟨hst, (htc.trans hce).le⟩) ⟨L, fun r hr => hL r ⟨hst.trans hr.1, hr.2⟩⟩
  obtain ⟨hiV, hiu, hvar⟩ := native_transverse_variance S hS a T B K₀ d hg k ρ P hf he hν
    s t c e hs'.1 hst htc hce het hpe f u hheat hcont hinit ⟨L, hL⟩
  have hr := fisher_reweight (μ c) (k c) (he c hc') (hp c hc') (normGradSqFun (g c) (u c))
  have hz' := (native_terminal_pair_bound (g c) (ρ c) (hp c hc') (hf.2.1 c hc').1 Z hz hu).1
  have : IsProbabilityMeasure (ν s) := hν.1 s ⟨hs'.1.le, hs'.2⟩
  have hiφ : Integrable (fun x => φ x ^ 2) (ν s) := by
    simp only [← hfφ, sq]
    exact (f * f).integrable (ν s)
  have heq : T - s - (T - t) = t - s := by ring
  refine native_transverse_squares (g c) (ρ c) (fun x => (hp c hc' x).le) Z
    (gradFun (g c) (u c)) hz' (hr.1.mp hiV) hip (ν s) (ν t) φ F (u t) G
    hiφ hF hiφF hiu hG hiuG hpair hpair' (T - s) (T - t) l η θ hl hθ
    (sub_nonneg.mpr hs'.2.le) (sub_nonneg.mpr ht'.2.le) (heq.symm ▸ hgap)
    hsum ?_ h1 h2 herr
  rw [hr.2] at hvar
  rw [heq]
  simp only [hfφ] at hvar
  exact hvar

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_transverse_trial))

end DifferentialGeometry.PDE.RicciFlow
end
