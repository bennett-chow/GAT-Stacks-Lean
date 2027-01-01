/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscCurrentMetric

/-! # Same-class truncation by the original pole -/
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

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- Mix two potentials in one semipositive class, one bounded
and one tending to minus infinity. A translated convex cutoff
keeps the same class and removes the unbounded tail. -/
def nativeDiscCurrentCutContract (h : SmoothRiemannianMetric II M) : Prop :=
  CanonicalKahlerPotential.IsKahler h →
  ∀ (A : Form E M 2) (f L : C^∞⟮II, M; ℝ⟯) (B : ℝ),
    0 ≤ B → (∀ x, |f x| ≤ B) → (∀ x, L x ≤ 0) → (∀ z, IsCompact {x | z ≤ L x}) →
    (∀ x v, 0 ≤ A x ![v, J x v]) →
    (∀ x v, 0 ≤ (A + manifoldDdc J f f.contMDiff) x ![v, J x v]) →
    (∀ x v, 0 ≤ (A + manifoldDdc J L L.contMDiff) x ![v, J x v]) →
    ∃ (d : ℝ) (U : ℝ → C^∞⟮II, M; ℝ⟯), d ∈ Icc (B + 1) (B + 2) ∧
      (∀ a ∈ Ioc (0 : ℝ) 1, HasCompactSupport ⇑(U a) ∧
        (∀ x, |U a x - d| ≤ B + 2) ∧
        ∀ x v, 0 ≤ (A + manifoldDdc J (U a) (U a).contMDiff) x ![v, J x v]) ∧
      ∀ x, Tendsto (fun a => U a x - d) (𝓝[>] 0) (𝓝 (f x))

open DifferentialGeometry.Analysis.ConvexLogCutoff
open private rho_bounds from RicciFlow.Analysis.Calculus.ConvexLogCutoff
open private dd shift translate dd_shift convex_lower
  from RicciFlow.Geometry.Flow.RicciFlow.NativeLeviCutoffs
local notation "Sc" => C^∞⟮II, M; ℝ⟯

omit [SigmaCompactSpace M] in
private lemma cut_sign (h : SmoothRiemannianMetric II M)
    (hh : CanonicalKahlerPotential.IsKahler h) (A : Form E M 2)
    (f L : Sc) (ha : ∀ x v, 0 ≤ A x ![v, J x v])
    (hf : ∀ x v, 0 ≤ (A + dd f) x ![v, J x v])
    (hl : ∀ x v, 0 ≤ (A + dd L) x ![v, J x v])
    (a r : ℝ) (hp : a ∈ Ioc (0 : ℝ) 1) (x : M) (v : TangentSpace II x) :
    0 ≤ (A + dd (translate ((1 - a) • f + a • L) r)) x ![v, J x v] := by
  let u := (1 - a) • f + a • L
  let e := ![v, J x v]
  have he : dd u = (1 - a) • dd f + a • dd L := by
    have h₁ := manifoldDdc_add J ((1 - a) • f).contMDiff (a • L).contMDiff u.contMDiff
    erw [manifoldDdc_smul J (1 - a) f.contMDiff ((1 - a) • f).contMDiff,
      manifoldDdc_smul J a L.contMDiff (a • L).contMDiff] at h₁
    exact h₁
  have hs : 0 ≤ A x e + dd u x e := by
    rw [he]
    change 0 ≤ A x e + ((1 - a) * dd f x e + a * dd L x e)
    have h₁ : 0 ≤ A x e + dd f x e := hf x v
    have h₂ : 0 ≤ A x e + dd L x e := hl x v
    linarith only [mul_nonneg (sub_nonneg.mpr hp.2) h₁, mul_nonneg hp.1.le h₂]
  have hd := rho_spec.2.2.2.2.1 (shift u r x)
  change 0 ≤ A x e + dd (translate u r) x e
  apply le_trans _ (add_le_add_right (convex_lower h hh (shift u r) x v) (A x e))
  rw [dd_shift]
  change 0 ≤ A x e + deriv rho (shift u r x) * dd u x e
  have hb : 0 ≤ A x e := ha x v
  linarith only [mul_nonneg hd.1 hs, mul_le_mul_of_nonneg_right hd.2 hb]

omit [SigmaCompactSpace M] in
/-- Weight the pole by a positive fraction. Its superlevels
are compact, and the convex profile is exactly affine
at every limiting argument of the bounded potential. -/
theorem native_disc_current_cut (h : SmoothRiemannianMetric II M) :
    nativeDiscCurrentCutContract h := by
  intro hh A f L B hB hf hl hk ha hF hL
  obtain ⟨c, hc, ht⟩ := rho_spec.2.2.2.2.2.2
  let r := B + 2
  let u := fun a : ℝ => (1 - a) • f + a • L
  let U := fun a => translate (u a) r
  refine ⟨r - c, U, ⟨by dsimp [r]; linarith [hc.2], sub_le_self _ hc.1⟩, ?_, ?_⟩
  · intro a hp
    have h₁ (x : M) : (1 - a) * f x ≤ B :=
      (mul_le_mul_of_nonneg_left (abs_le.mp (hf x)).2 (sub_nonneg.mpr hp.2)).trans
        (mul_le_of_le_one_left hB (sub_le_self _ hp.1.le))
    refine ⟨?_, ?_, cut_sign h hh A f L ha hF hL a r hp⟩
    · refine (hk ((-r - B) / a)).of_isClosed_subset (isClosed_tsupport _) ?_
      apply closure_minimal _ (hk _).isClosed
      intro x hx
      by_contra hn
      change ¬ (-r - B) / a ≤ L x at hn
      have hu := (lt_div_iff₀ hp.1).mp (lt_of_not_ge hn)
      apply hx
      change rho ((1 - a) * f x + a * L x + r) = 0
      exact rho_spec.2.2.1 _ (by linarith only [hu, h₁ x])
    intro x
    let z := (1 - a) * f x + a * L x + r
    have hz : z ≤ B + r := by
      dsimp only [z]
      linarith only [h₁ x, mul_nonpos_of_nonneg_of_nonpos hp.1.le (hl x)]
    change |rho z - (r - c)| ≤ B + 2
    change |rho z - (r - c)| ≤ r
    have hr : r = B + 2 := rfl
    rcases le_total 0 z with hp' | hn
    · have hh' := rho_bounds hp'
      exact abs_le.mpr ⟨by linarith [hh'.1, hc.1], by linarith [hh'.2, hc.2]⟩
    rw [rho_spec.2.2.1 z hn]
    exact abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
  intro x
  have ht' : Continuous (fun a : ℝ => rho ((1 - a) * f x + a * L x + r) - (r - c)) :=
    (rho_spec.1.continuous.comp (by fun_prop)).sub continuous_const
  have hs : 1 ≤ f x + r := by dsimp only [r]; linarith [(abs_le.mp (hf x)).1]
  have ht₀ := (ht'.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simp only [sub_zero, one_mul, zero_mul, add_zero, ht _ hs, add_sub_assoc,
    sub_self] at ht₀
  exact ht₀

end DifferentialGeometry.PDE.RicciFlow
end
