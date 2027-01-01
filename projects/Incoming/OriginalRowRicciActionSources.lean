/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRowRicciAction
import OriginalRowScalarMassSources

/-! # Ricci action on one coherent family and shrinking windows -/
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
local notation "II" => 𝓘(ℝ, E)

/-- The constant uses the real dimension. The same actual family works
on all windows. The pole itself is never evaluated. -/
def nativeRowRicciActionContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S →
    ∀ (a T B : ℝ) (ν : ℝ → Measure M) (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ),
    nativeFixedPoleHeat a T ν P → 0 ≤ B →
    (∀ t ∈ Ico a T, ∀ x, -B ≤ S.scalar t x) →
    (∀ s ∈ Ico a T, ∀ b ∈ Ioo s T, nativeForcingSlab S s b T ∧ nativeForcingHeat S s b T P) →
    let g := S.family.metric
    let Q := fun t x => tensorSq (g t) (ricciBilinear (g t)) x
    let A := fun t => ∫ x, Q t x ∂ν t
    let R := fun t => ∫ x, S.scalar t x ∂ν t
    let m : ℝ := Module.finrank ℝ E
    (∀ s b : ℝ, a ≤ s → s < b → b < T →
      Integrable (S.scalar s) (ν s) ∧ Integrable (S.scalar b) (ν b) ∧
      (∀ᵐ t ∂volume.restrict (Ioc s b), Integrable (Q t) (ν t)) ∧
      IntegrableOn A (Ioc s b) ∧
      2 * (∫ t in Ioc s b, A t) ≤ R b - R s ∧ R b - R s ≤ m / (2 * (T - b)) + B) ∧
    ∀ c₁ c₂ l : ℝ, 0 < c₁ → c₁ < c₂ → 0 < l → a ≤ T - c₂ * l →
      l * (∫ t in Ioc (T - c₂ * l) (T - c₁ * l), A t) ≤ m / (4 * c₁) + B * l / 2

open Tensor0SBundle
open private real_cap_limit from OriginalDiagonalRicciActionSources
open private ricci_square from RicciFlow.Geometry.Flow.RicciFlow.NativeDirichletEnergyLimit

local notation "Sc" => C^∞⟮II, M; ℝ⟯
variable {D : RealTimeInterval}

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] in
private lemma endpoint_limit (ν : Measure M) [IsProbabilityMeasure ν]
    (R : M → ℝ) (B : ℝ) (hr : Integrable R ν) (hl : ∀ x, -B ≤ R x)
    (U : ℕ → Sc) (hu : ∀ j x,
      U j x = ((j : ℝ) + 1) / (j + 1 + (R x + B)) * (R x + B)) :
    Tendsto (fun j => ∫ x, U j x ∂ν) atTop (𝓝 ((∫ x, R x ∂ν) + B)) := by
  let F := fun x => R x + B
  have hf (x) : 0 ≤ F x := by unfold F; linarith [hl x]
  have he : (∫ x, F x ∂ν) = (∫ x, R x ∂ν) + B := by
    unfold F
    rw [integral_add hr (integrable_const B), integral_const, probReal_univ, one_smul]
  rw [← he]
  refine tendsto_integral_of_dominated_convergence F
    (fun j => (U j).contMDiff.continuous.aestronglyMeasurable)
    (hr.add (integrable_const B)) ?_ ?_
  · intro j
    filter_upwards [] with x
    rw [hu, Real.norm_eq_abs]
    have h := hf x
    change |((j : ℝ) + 1) / (j + 1 + F x) * F x| ≤ F x
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left h ((div_le_one (by positivity)).mpr (le_add_of_nonneg_right h))
  filter_upwards [] with x
  simp only [hu]
  simpa only [one_mul] using (real_cap_limit _ (hf x)).mul_const (F x)

private lemma row_square_cont (S : SolutionOn (I := II) (M := M) D) (hS : IsSolutionOn S) :
    let g := S.family.metric
    ContinuousOn (fun p : ℝ × M => tensorSq (g p.1) (ricciBilinear (g p.1)) p.2)
      (D.regular ×ˢ (univ : Set M)) := by
  intro g
  apply ((native_curvature_cost S hS).1.div_const 2).congr
  intro p _
  change _ = 2 * normSq0S (g p.1) p.2 2 (metricRicciAt (g p.1) p.2) / 2
  rw [ricci_square]
  ring

private lemma ricci_increment (S : SolutionOn (I := II) (M := M) D)
    (hS : IsSolutionOn S) {a T B s b : ℝ} {ν : ℝ → Measure M}
    {P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ} (hν : nativeFixedPoleHeat a T ν P)
    (hB : 0 ≤ B) (hl : ∀ t ∈ Ico a T, ∀ x, -B ≤ S.scalar t x)
    (ha : a ≤ s) (hs : s < b) (hb : b < T)
    (hg : nativeForcingSlab S s b T) (hp : nativeForcingHeat S s b T P)
    (hi : Integrable (S.scalar s) (ν s)) (hf : Integrable (S.scalar b) (ν b)) :
    let g := S.family.metric
    let Q := fun t x => tensorSq (g t) (ricciBilinear (g t)) x
    (∀ᵐ t ∂volume.restrict (Ioc s b), Integrable (fun x => 2 * Q t x) (ν t)) ∧
      IntegrableOn (fun t => ∫ x, 2 * Q t x ∂ν t) (Ioc s b) ∧
      (∫ t in Ioc s b, ∫ x, 2 * Q t x ∂ν t) ≤
        (∫ x, S.scalar b x ∂ν b) - ∫ x, S.scalar s x ∂ν s := by
  intro g Q
  let N := fun j : ℕ => (j : ℝ) + 1
  let F := fun t x => S.scalar t x + B
  let β := fun j t x => N j / (N j + F t x)
  let W := fun j t x => 2 * (β j t x) ^ 2 * Q t x
  have hN (j) : 0 < N j := by unfold N; positivity
  have hj : Icc s b ⊆ Ico s T := fun _ h => ⟨h.1, h.2.trans_lt hb⟩
  have hst : Ico s T ⊆ Ico a T := fun _ h => ⟨ha.trans h.1, h.2⟩
  have hlow (t) (h : t ∈ Ico s T) := hl t (hst h)
  have hF (t) (h : t ∈ Icc s b) (x) : 0 ≤ F t x := by
    unfold F
    linarith [hlow t (hj h) x]
  choose U Y hu _ hv hd _ using fun j =>
    native_ricci_quadratic S hS s b T B (N j) hs hb hB (hN j) hg.1 hlow
  refine native_continuous_forcing S hS a T s b ν P hν ha hs hb hg hp U W
    (fun t x => 2 * Q t x) _ hu ?_ ?_
    (fun j t h => hd j t ⟨h.1, h.2.trans_lt hb⟩) ?_ ?_
  · intro j
    have hsub := prod_mono (hj.trans hg.1) (Subset.refl (univ : Set M))
    have hc := ((scalar_joint S hS).continuousOn.mono hsub).add (continuousOn_const (c := B))
    have hβ : ContinuousOn (fun p : ℝ × M => β j p.1 p.2) (Icc s b ×ˢ (univ : Set M)) :=
      continuousOn_const.div (continuousOn_const.add hc)
        (fun p h => (add_pos_of_pos_of_nonneg (hN j) (hF p.1 h.1 p.2)).ne')
    exact (continuousOn_const.mul (hβ.pow 2)).mul ((row_square_cont S hS).mono hsub)
  · intro j t h x
    have hn := hN j
    have hz := hF t h x
    have hq : 0 ≤ Q t x := tensorSq_nonneg _ _ _
    have hβ : β j t x ≤ 1 := (div_le_one (by positivity : 0 < N j + F t x)).mpr
      (le_add_of_nonneg_right hz)
    have hβ' : 0 ≤ β j t x := by unfold β; positivity
    exact ⟨mul_nonneg (by positivity) hq, mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ hβ' hβ)) hq⟩
  · intro t h x
    simpa only [one_pow, mul_one] using
      (((real_cap_limit _ (hF t h x)).pow 2).const_mul 2).mul_const (Q t x)
  · let : IsProbabilityMeasure (ν s) := hν.1 s ⟨ha, hs.trans hb⟩
    let : IsProbabilityMeasure (ν b) := hν.1 b ⟨ha.trans hs.le, hb⟩
    have h₁ := endpoint_limit (ν s) _ B hi (hlow s ⟨le_rfl, hs.trans hb⟩)
      (fun j => U j s) (fun j x => (hv j s ⟨le_rfl, hs.trans hb⟩ x).1)
    have h₂ := endpoint_limit (ν b) _ B hf (hlow b ⟨hs.le, hb⟩)
      (fun j => U j b) (fun j x => (hv j b ⟨hs.le, hb⟩ x).1)
    simpa only [add_sub_add_right_eq_sub] using h₂.sub h₁

private lemma scale_action {T m B c l A : ℝ} (hc : 0 < c) (hl : 0 < l)
    (h : 2 * A ≤ m / (2 * (T - (T - c * l))) + B) :
    l * A ≤ m / (4 * c) + B * l / 2 := by
  rw [sub_sub_cancel] at h
  calc
    l * A = l / 2 * (2 * A) := by ring
    _ ≤ l / 2 * (m / (2 * (c * l)) + B) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp; ring

/-- No differentiability of a row density is needed for the two endpoint
inequality. The resulting bound is uniform on the indicated windows. -/
theorem native_row_ricci_action (S : SolutionOn (I := II) (M := M) D) :
    nativeRowRicciActionContract S := by
  intro hS a T B ν P hν hB hl hg g Q A R m
  have hm := native_row_scalar_mass S hS a T B ν P hν hB hl hg
  suffices h : ∀ s b : ℝ, a ≤ s → s < b → b < T →
      Integrable (S.scalar s) (ν s) ∧ Integrable (S.scalar b) (ν b) ∧
      (∀ᵐ t ∂volume.restrict (Ioc s b), Integrable (Q t) (ν t)) ∧
      IntegrableOn A (Ioc s b) ∧
      2 * (∫ t in Ioc s b, A t) ≤ R b - R s ∧ R b - R s ≤ m / (2 * (T - b)) + B by
    refine ⟨h, ?_⟩
    intro c₁ c₂ l hc hc' hd ha
    have hsb := sub_lt_sub_left (mul_lt_mul_of_pos_right hc' hd) T
    have hb := sub_lt_self T (mul_pos hc hd)
    obtain ⟨_, _, _, _, h₁, h₂⟩ := h _ _ ha hsb hb
    exact scale_action hc hd (h₁.trans h₂)
  intro s b ha hs hb
  have hst : s ∈ Ico a T := ⟨ha, hs.trans hb⟩
  let : IsProbabilityMeasure (ν s) := hν.1 s hst
  have hi := (hm s hst).1
  obtain ⟨hf, hupper⟩ := hm b ⟨ha.trans hs.le, hb⟩
  obtain ⟨hsl, hp⟩ := hg s hst b ⟨hs, hb⟩
  obtain ⟨hx, ht, hd⟩ := ricci_increment S hS hν hB hl ha hs hb hsl hp hi hf
  have he : (fun t => ∫ x, 2 * Q t x ∂ν t) = fun t => 2 * A t :=
    funext fun _ => integral_const_mul _ _
  rw [he] at ht hd
  rw [integral_const_mul] at hd
  refine ⟨hi, hf, ?_, ?_, hd, ?_⟩
  · filter_upwards [hx] with t h
    simpa only [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using h.div_const 2
  · unfold IntegrableOn
    simpa only [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using ht.div_const 2
  have hlow := integral_mono (integrable_const (-B)) hi (hl s hst)
  rw [integral_const, probReal_univ, one_smul] at hlow
  exact (sub_le_sub hupper hlow).trans_eq (sub_neg_eq_add _ _)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_row_ricci_action))

end DifferentialGeometry.PDE.RicciFlow
end
