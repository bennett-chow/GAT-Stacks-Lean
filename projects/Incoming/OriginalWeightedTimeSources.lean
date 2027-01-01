/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeWeightedTime
import OriginalTerminalSamplingSources

/-! # One sampling time for the four tensor estimates -/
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

/-- A single sequence works for all four quantities in physical variables.
Full-measure restrictions may be imposed before making the choice. -/
def nativeTensorSamplingContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (a T B : ℝ), 0 ≤ B →
    (∀ t ∈ Ico a T, ∀ x, -B ≤ S.scalar t x) →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure II M (g t)
    ∀ {X : Type*} [MetricSpace X] (G : Set X) (j : G → M)
      (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ) (k : ∀ t, X → Lp ℝ 2 (μ t))
      (ρ : X → ℝ → C^∞⟮II, M; ℝ⟯),
    (∀ t ∈ Ico a T, nativeRegularClock S G j t T (k t) ∧
      CanonicalKahlerPotential.IsKahler (g t) ∧
      ∀ b ∈ Ioo t T, nativeForcingSlab S t b T ∧ nativeForcingHeat S t b T P) →
    (∀ s ∈ Ioo a T, ∀ b ∈ Ioo s T, nativeSublevelGeometry S s b) →
    (∀ z, nativeFixedPoleHeat a T (fun r => nativeRowMeasure (μ r) (k r z)) P) →
    (∀ z, ∀ r ∈ Ioo a T, ⇑(ρ z r) =ᵐ[μ r] k r z) →
    ∀ K₀ d : ℝ, (∀ z, nativeFisherFamily S a T B K₀ d (ρ z)) →
    ∀ z,
      let ν := fun r => nativeRowMeasure (μ r) (k r z)
      let m : ℝ := Module.finrank ℝ E
      let F := fun t => normGradSqFun (g t) (fun y => Real.log (ρ z t y))
      let R := fun t x => tensorSq (g t) (ricciBilinear (g t)) x
      let A := fun t => nativeSolitonSquare (g t) (ρ z t) (T - t)
      let I := fun l : ℝ => Ioc (T - 1 / 16 * l) (T - 1 / 32 * l)
      Tendsto (fun l => l * ∫ t in I l, ∫ x, A t x ∂ν t) (𝓝[>] 0) (𝓝 0) →
      ∀ (r lam δ : ℕ → ℝ) (u : ℕ → ℝ → Sc) (good : ℕ → Set ℝ),
      let H := fun i t => frobeniusSqGradVector (g t) (fun y => gradFun (g t) (u i t) y)
      let U := fun i t => ∫ x, normGradSqFun (g t) (u i t) x ∂ν t
      Tendsto lam atTop (𝓝 0) → Tendsto δ atTop (𝓝 1) →
      (∀ i, r i ∈ Ioo a T ∧ 0 < lam i ∧ lam i < (T - r i) / 4 ∧
        lam (i + 1) < lam i / 4) →
      (∀ i, ∀ t ∈ Ioo (r i) T, δ i ^ 2 ≤ U i t ∧ U i t ≤ 1) →
      (∀ i, ∀ s b, r i < s → s < b → b < T → nativeHeatHessianBound S ν (u i) s b) →
      (∀ i, ∀ᵐ t ∂volume.restrict (I (lam i)), t ∈ good i) →
      ∃ q : ℕ → ℝ, StrictAnti q ∧ Tendsto q atTop (𝓝[>] 0) ∧
        (∀ i, q i ∈ Icc (lam i / 32) (lam i / 16) ∧
          let t := T - q i
          t ∈ good i ∧ t ∈ Ioo (r i) T ∩ Ico (T - lam i / 4) T ∧
          Integrable (F t) (ν t) ∧ Integrable (R t) (ν t) ∧
          Integrable (H i t) (ν t) ∧ Integrable (A t) (ν t) ∧
          q i * (∫ x, F t x ∂ν t) ≤ m / 2 + B * q i ∧
          q i ^ 2 * (∫ x, R t x ∂ν t) ≤ 32 * (8 * m + B * (T - a) / 2 + 1)) ∧
        Tendsto (fun i => U i (T - q i)) atTop (𝓝 1) ∧
        Tendsto (fun i =>
          let t := T - q i
          q i * (∫ x, H i t x ∂ν t) + q i ^ 2 * ∫ x, A t x ∂ν t) atTop (𝓝 0)

open DifferentialGeometry.Tensor0SBundle

private lemma sampled_limit (C : ℝ) (lam d Z H A : ℕ → ℝ)
    (hl : Tendsto lam atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 1))
    (ha : Tendsto A atTop (𝓝 0))
    (hh : ∀ i, 0 ≤ H i ∧ 2 * H i ≤ 1 - d i ^ 2)
    (hz : ∀ i, 0 ≤ Z i ∧ Z i ≤ 32 * (C + 1) * (lam i + H i + A i)) :
    Tendsto Z atTop (𝓝 0) := by
  have hsq : Tendsto (fun i => (1 - d i ^ 2) / 2) atTop (𝓝 0) := by
    simpa only [one_pow, sub_self, zero_div] using ((hd.pow 2).const_sub 1).div_const 2
  have hh' : Tendsto H atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsq
      (fun i => (hh i).1) (fun i => by linarith only [(hh i).2])
  have h : Tendsto (fun i => 32 * (C + 1) * (lam i + H i + A i)) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using ((hl.add hh').add ha).const_mul (32 * (C + 1))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun i => (hz i).1) (fun i => (hz i).2)

/-- The Fisher estimate is available everywhere. The weighted selection
imposes the three spatial integrability conditions at the same time. -/
theorem native_tensor_sampling {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeTensorSamplingContract S := by
  intro hS a T B hB hl g μ X _ G j P k ρ hclock hsub hrow hver K₀ d hF z ν m F R A I
    hact r lam δ u good H U hlam hd hsrc he hh hg
  have hcap (s b) (ha : a < s) (hs : s < b) (hb : b < T) :
      ∃ K : ℝ, 0 ≤ K ∧ ∀ r ∈ Icc s b, ∀ w x, 0 < ρ w r x ∧ ρ w r x ≤ K := by
    refine ⟨K₀ / (T - b) ^ d, ((hF z).2.2 s b ha hs hb).1.1, ?_⟩
    intro r hr w x
    refine ⟨(((hF w).2.1 r ⟨ha.trans_le hr.1, hr.2.trans_lt hb⟩).2 x).1.1, ?_⟩
    have hc := ((((hF w).2.2 s b ha hs hb).1.2.2.1 (b - r)
      ⟨sub_nonneg.mpr hr.2, sub_le_sub_left hr.1 b⟩).2.2 x).1
    simpa only [sub_sub_cancel] using hc
  have hsharp := native_sharp_row_fisher S hS a T B hB hl G j P k ρ hclock hsub
    hrow hver hcap z
  have hric := native_row_ricci_action S hS a T B ν P (hrow z) hB hl
    (fun t ht => (hclock t ht).2.2)
  have hsol := (native_completed_soliton_action S hS a T B hB hl G j P k ρ hclock hsub
    hrow hver K₀ d hF z).2.2
  let C := 8 * m + B * (T - a) / 2
  let J := fun t => ∫ x, R t x ∂ν t
  let V := fun i t => ∫ x, H i t x ∂ν t
  let W := fun t => ∫ x, A t x ∂ν t
  let s := fun i => T - 1 / 16 * lam i
  let b := fun i => T - 1 / 32 * lam i
  let L := fun i => ∫ t in I (lam i), V i t
  let Y := fun i => lam i * ∫ t in I (lam i), W t
  let D₀ := fun i => {t | t ∈ good i ∧ Integrable (R t) (ν t) ∧
    Integrable (H i t) (ν t) ∧ Integrable (A t) (ν t)}
  have hwin (i) : r i < s i ∧ s i < b i ∧ b i < T := by
    obtain ⟨_, h₁, h₂, _⟩ := hsrc i
    unfold s b
    exact ⟨by linarith, by linarith, by linarith⟩
  have hH (i) := hh i (s i) (b i) (hwin i).1 (hwin i).2.1 (hwin i).2.2
  have hV (i t) : 0 ≤ V i t := integral_nonneg fun x =>
    Finset.sum_nonneg fun _ _ => metric_inner_self_nonneg (g t) x _
  have hW (t) : 0 ≤ W t := integral_nonneg (tensorSq_nonneg _ _)
  have hchoice (i) : ∃ q ∈ Icc (lam i / 32) (lam i / 16), T - q ∈ D₀ i ∧
      q ^ 2 * J (T - q) ≤ 32 * (C + 1) ∧
      q * V i (T - q) + q ^ 2 * W (T - q) ≤ 32 * (C + 1) * (lam i + L i + Y i) := by
    obtain ⟨hr, hp, hsmall, _⟩ := hsrc i
    obtain ⟨hrs, hsb, hbt⟩ := hwin i
    have has := hr.1.trans hrs
    obtain ⟨_, _, hrx, hri, _⟩ := hric.1 _ _ has.le hsb hbt
    obtain ⟨hax, hai, _⟩ := hsol _ ⟨has, hsb.trans hbt⟩ _ ⟨hsb, hbt⟩
    obtain ⟨_, _, _, _, hhx, hhi, _⟩ := hH i
    refine native_weighted_time T (lam i) C J (V i) W (D₀ i) hp hri hhi hai ?_ ?_
    · filter_upwards [hg i, hrx, hhx, hax] with t ht h₁ h₂ h₃
      exact ⟨integral_nonneg (tensorSq_nonneg _ _), hV i t, hW t, ht, h₁, h₂, h₃⟩
    · have hb := mul_le_mul_of_nonneg_left
        (show lam i ≤ T - a by linarith only [hr.1, hp, hsmall]) hB
      refine (hric.2 (1 / 32) (1 / 16) (lam i) (by norm_num) (by norm_num) hp has.le).trans ?_
      change m / (4 * (1 / 32)) + B * lam i / 2 ≤ 8 * m + B * (T - a) / 2
      rw [show m / (4 * (1 / 32)) = 8 * m by ring]
      exact add_le_add_right (div_le_div_of_nonneg_right hb zero_le_two) _
  choose q hq hgood hbound herr using hchoice
  obtain ⟨hq₁, hq₂, ht, hu⟩ :=
    native_terminal_sampling T r lam δ U hlam hd (fun i => (hsrc i).2) he q hq
  refine ⟨q, hq₁, hq₂, ?_, hu, ?_⟩
  · intro i
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hgood i
    have h := hsharp (T - q i) ⟨(hsrc i).1.1.trans (ht i).1.1, (ht i).1.2⟩
    exact ⟨hq i, h₁, ht i, h.1, h₂, h₃, h₄, by
      simpa only [sub_sub_cancel] using h.2.2.2, hbound i⟩
  · have hpos : Tendsto lam atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlam, Eventually.of_forall fun i => (hsrc i).2.1⟩
    refine sampled_limit C lam δ _ L Y hlam hd (hact.comp hpos) ?_ ?_
    · intro i
      obtain ⟨hrs, hsb, hbt⟩ := hwin i
      obtain ⟨_, _, _, _, _, _, hn, hle, _⟩ := hH i
      have hs := (he i _ ⟨hrs, hsb.trans hbt⟩).2
      have hb := (he i _ ⟨hrs.trans hsb, hbt⟩).1
      exact ⟨hn, hle.trans (sub_le_sub hs hb)⟩
    · intro i
      have h₀ : 0 ≤ q i := by linarith only [(hq i).1, (hsrc i).2.1]
      exact ⟨add_nonneg (mul_nonneg h₀ (hV i _)) (mul_nonneg (sq_nonneg _) (hW _)), herr i⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_tensor_sampling))

end DifferentialGeometry.PDE.RicciFlow
end
