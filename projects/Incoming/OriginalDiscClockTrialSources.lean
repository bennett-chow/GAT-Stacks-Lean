/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockTrial
import OriginalDiscClockMaximumSources

/-! # The affine metric comparison with a single pole -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

/-- Time comparison from the affine form identity and
a single initial order. The observation time stays proper. -/
def nativeDiscAffineTrialContract (h : SmoothRiemannianMetric II M) : Prop :=
  let J := canonicalRealTangentJ (E := E) (M := M)
  ∀ {ι : Type*} [Fintype ι] (f : ℝ → C^∞⟮II, M; ℝ⟯)
    (g : ℝ → SmoothRiemannianMetric II M) (R : M → ℝ) (A χ : DifferentialForm II M 2)
    (L : C^∞⟮II, M; ℝ⟯) (s a l : ι → ℝ) (T r b K η : ℝ),
    ContinuousOn (fun p : ℝ × M => f p.1 p.2) (Ioo 0 T ×ˢ univ) →
    (∀ x, 0 < R x) →
    (∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u => f u x)
      (2 * Real.log (riemannianVolumeDensity h (g t) x / R x)) t) →
    (∀ t ∈ Ioo 0 T, CanonicalKahler.Hermitian (g t) ∧
      canonicalFundamentalForm (g t) = A + t • χ + manifoldDdc J (f t) (f t).contMDiff) →
    (∀ p q : ℝ, 0 < p → p ≤ q → q < T →
      ∃ C : ℝ, ∀ t ∈ Icc p q, ∀ x, |f t x| ≤ C) →
    (∀ z : ℝ, IsCompact {x | z ≤ L x}) → (∀ x, L x ≤ 0) →
    0 < η → 0 ≤ b → 0 < r → r + b < T →
    (∀ i, 0 ≤ a i) → (∀ i, 0 < l i) → (∑ i, a i * l i) = 1 →
    (∀ i, 0 < s i) → (∀ i, s i + l i * b < T) →
    (∀ x, (∑ i, a i * f (s i) x) ≤ f r x + K) →
    (∀ x, ∀ u : TangentSpace II x, let e := ![u, J x u]
      (∑ i, a i * (A x e + s i * χ x e)) ≤
        A x e + r * χ x e + η * manifoldDdc J L L.contMDiff x e) →
    let D := ∑ i, a i * l i * ((Module.finrank ℝ E : ℝ) * Real.log (l i))
    ∀ x, (∑ i, a i * f (s i + l i * b) x) + η * L x ≤ f (r + b) x + (K + b * (D + η))

open private clock_range from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockTrial

local notation "FN" => C^∞⟮II, M; ℝ⟯
local notation "JJ" => canonicalRealTangentJ (E := E) (M := M)

private def trial_levi (x : M) (u : TangentSpace II x) : FN →ₗ[ℝ] ℝ where
  toFun f := manifoldDdc JJ f f.contMDiff x ![u, JJ x u]
  map_add' f g := by
    exact congrArg (fun B : DifferentialForm II M 2 => B x ![u, JJ x u])
      (manifoldDdc_add JJ f.contMDiff g.contMDiff (f + g).contMDiff)
  map_smul' c f := by
    exact congrArg (fun B : DifferentialForm II M 2 => B x ![u, JJ x u])
      (manifoldDdc_smul JJ c f.contMDiff (c • f).contMDiff)

private def trial_const (c : ℝ) : FN := ⟨fun _ => c, contMDiff_const⟩

omit [T2Space M] [SigmaCompactSpace M] in
private lemma trial_zero (x : M) (u : TangentSpace II x) (c : ℝ) :
    trial_levi x u (trial_const c) = 0 := by
  change manifoldDdc JJ (fun _ : M => c) contMDiff_const x ![u, JJ x u] = 0
  rw [manifoldDdc_const]
  rfl

private lemma affine_sum_order {ι : Type*} [Fintype ι] (a l s z : ι → ℝ)
    (A χ η L t r y : ℝ) (hw : (∑ i, a i * l i) = 1)
    (ho : (∑ i, a i * (A + s i * χ)) ≤ A + r * χ + η * L) :
    (∑ i, a i * (A + (s i + l i * t) * χ + z i)) - (A + (r + t) * χ + y) ≤
      (∑ i, a i * z i) + η * L - y - 0 := by
  have he (i) : a i * (A + (s i + l i * t) * χ + z i) =
      a i * (A + s i * χ) + a i * l i * (t * χ) + a i * z i := by ring
  simp_rw [he, Finset.sum_add_distrib, ← Finset.sum_mul, hw]
  linarith only [ho]

omit [T2Space M] [SigmaCompactSpace M] in
private lemma trial_diagonal (g : SmoothRiemannianMetric II M)
    (A χ : DifferentialForm II M 2) (f : FN) (t : ℝ)
    (hg : CanonicalKahler.Hermitian g ∧
      canonicalFundamentalForm g = A + t • χ + manifoldDdc JJ f f.contMDiff)
    (x : M) (u : TangentSpace II x) :
    g.inner x u u = A x ![u, JJ x u] + t * χ x ![u, JJ x u] + trial_levi x u f := by
  change _ = (A + t • χ + manifoldDdc JJ f f.contMDiff) x ![u, JJ x u]
  rw [← hg.2, canonicalFundamentalForm_apply g hg.1, hg.1]

/-- A single initial background inequality propagates
through all the affine clocks. No speed cap is used. -/
theorem native_disc_affine_trial (h : SmoothRiemannianMetric II M) :
    nativeDiscAffineTrialContract h := by
  intro ι _ f g R A χ L s a l T r b K η hf hR hd hg hu hc hn hη hb hr ht ha hl hw hs he hi ho D
  let W : ℝ → FN := fun t => (∑ i, a i • f (s i + l i * t)) + η • L - f (r + t) -
    trial_const (K + t * (D + η))
  let v := fun t x => 2 * Real.log (riemannianVolumeDensity h (g t) x / R x)
  have hval (t : ℝ) (x : M) : W t x =
      (∑ i, a i * f (s i + l i * t) x) + η * L x - f (r + t) x - (K + t * (D + η)) := by
    let e : FN →ₗ[ℝ] ℝ := ⟨⟨fun q => q x, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    change e (W t) = _
    simp only [W, map_sub, map_add, _root_.map_sum, map_smul, smul_eq_mul]
    rfl
  obtain ⟨hwc, ⟨B, hwB⟩, h₀, hder⟩ := native_disc_clock_trial (fun t x => f t x) v L
    s a l T r b K η (Module.finrank ℝ E) hf hd hu L.contMDiff.continuous hn hη hb hr ht
    ha hl hs he hi
  have hineq : ∀ t ∈ Icc 0 b, ∀ x, W t x ≤ 0 := by
    refine native_disc_clock_contact h a l R (fun t i => g (s i + l i * t))
      (fun t => g (r + t)) W L b B η ha hl hw hR hη hc ?_ ?_ ?_ ?_ ?_
    · simp_rw [hval]
      exact hwc
    · simp_rw [hval]
      exact hwB
    · simp_rw [hval]
      exact h₀
    · intro t htime x u
      have hrt : r + t ∈ Ioo 0 T :=
        ⟨add_pos hr htime.1, (add_le_add_right htime.2 r).trans_lt ht⟩
      have hdg (i) := trial_diagonal _ _ _ _ _
        (hg _ (clock_range (hs i) (hl i) (he i) (Ioc_subset_Icc_self htime))) x u
      let P := trial_levi x u
      change _ ≤ P (W t)
      simp_rw [hdg, trial_diagonal _ _ _ _ _ (hg _ hrt) x u]
      simp only [W, P, map_sub, map_add, _root_.map_sum, map_smul, smul_eq_mul, trial_zero]
      exact affine_sum_order a l s (fun i => P (f (s i + l i * t))) _ _ η (P L)
        t r (P (f (r + t))) hw (ho x u)
    · intro t htime x
      simp_rw [hval]
      exact hder t htime x
  intro x
  have hlast := hineq b ⟨hb, le_rfl⟩ x
  rw [hval] at hlast
  linarith only [hlast]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_affine_trial))

end DifferentialGeometry.PDE.RicciFlow
end
