/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePlaneBounds
import OriginalPlaneLiftSources

/-! # Four flux errors with a single physical small square -/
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

/-- Compact support is required only in the plane. The spatial cutoff
can be chosen after lifting the three tests. -/
def nativeProfileFluxesContract : Prop :=
  ∀ (f h : ℝ → ℝ), ContDiff ℝ ∞ f → ContDiff ℝ ∞ h →
    HasCompactSupport f → HasCompactSupport h → (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ h y) →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (g : Met), CanonicalKahler.Hermitian g →
    DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0 →
    ∀ (ρ u v : Sc) (q w : ℝ), 0 < q → (∀ x, normGradSqFun g u x ≤ 1) →
      let X := fun x => (u x - w) / Real.sqrt q
      let Y := fun x => v x / Real.sqrt q
      let V := gradG g u
      let H := nativeQuarterTurn V
      let D := nativePlaneDerivative
      let A := fun (L : Vec) => nativeScaledFlux g ρ L (Real.sqrt q)
      ∃ W P R : Sc, ∀ x,
        W x = f (X x) * h (Y x) ∧ P x = D f (X x) * h (Y x) ∧
        R x = f (X x) * D h (Y x) ∧
        0 ≤ W x ∧ |W x| ≤ C ∧ |P x| ≤ C ∧ |R x| ≤ C ∧
        (W x = 0 → A V W x = 0 ∧ P x = 0) ∧
        ∀ χ : Sc,
          let e := Real.sqrt (nativeProfileEnergy g ρ u v q w x + q * normGradSqFun g χ x)
          |A V W x - P x| ≤ C * e ∧ |A H W x - R x| ≤ C * e ∧
          |A V P x - D (D f) (X x) * h (Y x)| ≤ C * e ∧
          |A H R x - f (X x) * D (D h) (Y x)| ≤ C * e

private lemma at_profile_zero {f h : ℝ → ℝ} {x y : ℝ} (hf : ∀ t, 0 ≤ f t)
    (hh : ∀ t, 0 ≤ h t) (hz : f x * h y = 0) :
    deriv f x * h y = 0 ∧ f x * deriv h y = 0 ∧ nativePlaneDerivative f x * h y = 0 := by
  rcases mul_eq_zero.mp hz with hx | hy
  · have hm : IsLocalMin f x := Eventually.of_forall fun t => hx.trans_le (hf t)
    simp [nativePlaneDerivative, hx, hm.deriv_eq_zero]
  · have hm : IsLocalMin h y := Eventually.of_forall fun t => hy.trans_le (hh t)
    simp [hy, hm.deriv_eq_zero]

private lemma triple_bound {a b c r s t C e : ℝ}
    (ha : |a| ≤ C) (hb : |b| ≤ C) (hc : |c| ≤ C)
    (hr : |r| ≤ e) (hs : |s| ≤ e) (ht : |t| ≤ e) :
    |a * r + b * s + c * t| ≤ 3 * C * e := by
  have hh {x y : ℝ} (hu : |x| ≤ C) (hv : |y| ≤ e) : |x * y| ≤ C * e := by
    rw [abs_mul]
    exact mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add (hh ha hr) (hh hb hs))) (hh hc ht)).trans ?_)
  exact le_of_eq (by ring)

private lemma paired_bound {a b r s t C e : ℝ}
    (ha : |a| ≤ C) (hb : |b| ≤ C) (hr : |r| ≤ e) (hs : |s| ≤ e) (ht : |t| ≤ e) :
    |a * r + b * (s + t)| ≤ 3 * C * e := by
  rw [mul_add, ← add_assoc]
  exact triple_bound ha hb hb hr hs ht

omit [SigmaCompactSpace M] in
/-- Lift before fixing a cutoff. Only the original product must be nonnegative. -/
theorem native_profile_fluxes : nativeProfileFluxesContract (E := E) (M := M) := by
  intro f h hf hh hfc hhc hf0 hh0
  obtain ⟨hf', hh', C, hC, hf₁, hf₂, hf₃⟩ := native_plane_bounds f h hf hh hfc hhc
  refine ⟨3 * C, by linarith, ?_⟩
  intro g hg hc ρ u v q w hq hu X Y V H D A
  have hl := native_lifted_scores g hg hc ρ u v q w hq
  obtain ⟨W, hW, dW⟩ := hl f h hf hh
  obtain ⟨P, hP, dP⟩ := hl (D f) h hf' hh
  obtain ⟨R, hR, dR⟩ := hl f (D h) hf hh'
  refine ⟨W, P, R, ?_⟩
  intro x
  obtain ⟨hw, hw₁, hw₂⟩ := hf₁ (X x) (Y x)
  obtain ⟨hp, hp₁, hp₂⟩ := hf₂ (X x) (Y x)
  obtain ⟨hr, _, hr₂⟩ := hf₃ (X x) (Y x)
  have hw' : |W x| ≤ C := (congrArg abs (hW x)).trans_le hw
  have hp' : |P x| ≤ C := (congrArg abs (hP x)).trans_le hp
  have hr' : |R x| ≤ C := (congrArg abs (hR x)).trans_le hr
  have hcc : C ≤ 3 * C := by linarith only [hC]
  refine ⟨hW x, hP x, hR x, (mul_nonneg (hf0 _) (hh0 _)).trans_eq (hW x).symm,
    hw'.trans hcc, hp'.trans hcc, hr'.trans hcc, ?_, ?_⟩
  · intro hz
    obtain ⟨ha, hb, hd⟩ := at_profile_zero hf0 hh0 ((hW x).symm.trans hz)
    refine ⟨?_, (hP x).trans hd⟩
    have hs := (dW x).1
    change A V W x - D f (X x) * h (Y x) = W x * _ +
      deriv f (X x) * h (Y x) * _ + f (X x) * deriv h (Y x) * _ at hs
    rw [hd, hz, ha, hb] at hs
    simpa only [sub_zero, zero_mul, add_zero] using hs
  intro χ e
  obtain ⟨_, _, _, hdef, h₁, h₂, h₃, h₄, _⟩ :=
    (native_physical_factors g hg hc ρ u v q w hq x (hu x)).2 χ χ χ
  have hm : |g.inner x (V x) (V x) - 1| ≤ e := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (show g.inner x (V x) (V x) ≤ 1 from hu x))]
    exact hdef
  unfold A D
  rw [hP x, hR x, (dW x).1, (dW x).2, (dP x).1, (dR x).2]
  exact ⟨triple_bound hw' hw₁ hw₂ h₁ hm h₃, paired_bound hw' hw₂ h₂ hm h₄,
    triple_bound hp' hp₁ hp₂ h₁ hm h₃, paired_bound hr' hr₂ h₂ hm h₄⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_profile_fluxes))

end DifferentialGeometry.PDE.RicciFlow
end
