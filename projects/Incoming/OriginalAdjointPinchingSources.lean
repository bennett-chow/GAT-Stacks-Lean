/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeAdjointPinching
import OriginalGoodClocksSources

/-! # A single transverse scalar source under preserved pairing -/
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

/-- Fix the adjoint and then the two times. Only the compact source
depends on the requested approximation accuracy. -/
def nativeTransverseSourceOfAlignmentContract {D : RealTimeInterval}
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
    ∃ W, nativeAdjointDynamics g ρ b c Z W ∧ nativeExactPairRate g c (c - b) W ∧
      nativeAdjointEnergySlices g ρ b c W ∧
    ∀ l : ℝ, 0 < l → b < T - 3 * l / 4 → T - l / 2 < c →
    let J := Ioc (T - 3 * l / 4) (T - l / 2)
    let H := fun r => nativeSolitonSquare (g r) (ρ r) (T - r)
    let A := fun r => ∫ x, H r x ∂ν r
    let θ := 1 - m + Real.sqrt (l * ∫ t in J, A t)
    (∀ᵐ t ∂volume.restrict J, Integrable (H t) (ν t)) → IntegrableOn A J →
    nativeAdjointAlignment g ρ (T - 3 * l / 4) (T - l / 2) c m W →
    ∃ s ∈ J, ∃ t ∈ J, T - s ∈ Icc (11 * l / 16) (12 * l / 16) ∧
      T - t ∈ Icc (8 * l / 16) (9 * l / 16) ∧ l / 8 ≤ t - s ∧
      ∀ η : ℝ, 0 < η →
      ∃ (φ : Sc) (f : M →ᵇ ℝ), HasCompactSupport φ ∧ (∀ x, f x = φ x) ∧
        ∃ v : Sc, (∀ x, v x = P s c f x) ∧
          let R := fun x => gradFun (g c) v x - Z x
          let err := fun x => ρ c x * (g c).inner x (R x) (R x)
          Integrable err (μ c) ∧ (∫ x, err x ∂μ c) ≤ 4 * η + 168 * θ

open private fisher_reweight from RicciFlow.Geometry.Flow.RicciFlow.NativeFisherAction
open private scaled_source from OriginalTransverseSquaresSources

/-- Keep the adjoint fixed before the window. The two separated times
work for every requested positive tolerance. -/
theorem native_transverse_source_of_alignment {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeTransverseSourceOfAlignmentContract S := by
  intro hS a T B K₀ d hg g μ k ρ P ν hf he hν hP b c hb hbc hc Z hz hu m
  obtain ⟨W, hw, hrate, hi⟩ :=
    native_fisher_adjoint_slices S hS a T B K₀ d ρ hg.1 hf b c hb hbc hc Z hz hu
  refine ⟨W, hw, hrate, hi, ?_⟩
  intro l hl hbl hlc J H action θ hS' hact halign
  have hρ (t) (ht : t ∈ Ioo b c) :
      (∀ x, 0 < ρ t x) ∧ (∫ x, ρ t x ∂μ t) = 1 := by
    have h := hf.2.1 t ⟨hb.trans ht.1, ht.2.trans hc⟩
    exact ⟨fun x => (h.2 x).1.1, h.1⟩
  obtain ⟨ha, hm', he'⟩ := native_adjoint_pinching g ρ b (T - 3 * l / 4) (T - l / 2) c
    hbl (by linarith only [hl]) hlc hρ Z W hw halign
  have hθ : 0 ≤ θ := add_nonneg ha (Real.sqrt_nonneg _)
  obtain ⟨s, hsJ, t, htJ, h₁, h₂, hgap, hsum, bs, bt⟩ :=
    native_adjoint_good_clocks S a T B K₀ d ρ hf k he (fun r hr => hν.1 r ⟨hr.1.le, hr.2⟩)
      b c l m (1 - m) hb hbl hlc hc hl ha Z W hw hi hS' hact
      (fun r hr => hm' r ⟨hr.1.le, hr.2⟩) he'
  refine ⟨s, hsJ, t, htJ, h₁, h₂, hgap, ?_⟩
  have hs := hbl.trans hsJ.1
  have hst : s < t := by linarith only [hl, hgap]
  have htc := htJ.2.trans_lt hlc
  have hdiv := native_given_adjoint_testing S hS a T B K₀ d hg k ρ P hf he hν hP
    b c hb hbc hc Z hz hu W hw hrate
  obtain ⟨A, hA, hF, _, ha, hps⟩ := hdiv s ⟨hs, hst.trans htc⟩
  obtain ⟨C, hC, hG, _, _, hpt⟩ := hdiv t ⟨hs.trans hst, htc⟩
  let F := rowAdjointDivergence (g s) (ρ s) A
  let G := rowAdjointDivergence (g t) (ρ t) C
  have h1 : m - 2 * (T - s) * (∫ x, F x ^ 2 ∂ν s) ≤ 16 * θ :=
    (le_abs_self _).trans ((abs_sub_comm _ _).le.trans (bs A hA hF))
  have h2 := (le_abs_self _).trans (bt C hC hG)
  intro η hη
  obtain ⟨φ, f, hφ, hfφ, herr⟩ :=
    scaled_source (ν s) F (T - s) (l * η) (mul_pos hl hη) ha
  refine ⟨φ, f, hφ, hfφ, ?_⟩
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

run_cmd
  Lean.Elab.Command.elabCommand (← `(command| #print axioms native_transverse_source_of_alignment))

end DifferentialGeometry.PDE.RicciFlow
end
