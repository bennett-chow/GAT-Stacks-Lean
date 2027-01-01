/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.MixedPowerTranspose
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.TopIntegralNonneg
import Mathlib.Analysis.Convex.Cone.Closure

/-!
# Native strong positivity of mixed factors

Actual elementary-positive decomposition maps the generating cone to the
next cone. Continuity then handles the original closed strongly positive cone.
-/
noncomputable section
open Bundle Set DifferentialGeometry
open DifferentialGeometry.DifferentialForm
open ComplexManifold.PotentialCurrent ComplexManifold.PotentialCurrent.PositivityStokes
open ComplexManifold.MixedPowerTranspose
open scoped Manifold ContDiff
namespace ComplexManifold.NativeMixedPositivity
universe uE uM uV

private theorem continuous_cast_covector {V : Type uV} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {a b : ℕ} (h : a = b) :
    Continuous (ContinuousAlternatingMap.domDomCongr (finCongr h) :
      (V [⋀^Fin a]→L[ℝ] ℝ) → V [⋀^Fin b]→L[ℝ] ℝ) := by
  subst b
  change Continuous (fun X : V [⋀^Fin a]→L[ℝ] ℝ =>
    ContinuousAlternatingMap.domDomCongr (finCongr (rfl : a = a)) X)
  simp only [finCongr_refl, ContinuousAlternatingMap.domDomCongr_refl]
  fun_prop

private theorem wedge_sum_mem_cone {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Jx : V →L[ℝ] V) {ι : Type*} [Fintype ι] (a : ι → V →L[ℝ] ℝ)
    {p : ℕ} {T : V [⋀^Fin (2 * p)]→L[ℝ] ℝ} (hT : T ∈ stronglyPositiveCone Jx p) :
    ContinuousAlternatingMap.domDomCongr (finCongr (by omega : 2 + 2 * p = 2 * (p + 1)))
      (ContinuousAlternatingMap.wedgeProduct (∑ i, elementaryPositive Jx (a i)) T
        (ContinuousLinearMap.mul ℝ ℝ)) ∈ stronglyPositiveCone Jx (p + 1) := by
  let L (X : V [⋀^Fin (2 * p)]→L[ℝ] ℝ) :=
    ContinuousAlternatingMap.domDomCongr (finCongr (by omega : 2 + 2 * p = 2 * (p + 1)))
      (ContinuousAlternatingMap.wedgeProduct (∑ i, elementaryPositive Jx (a i)) X
        (ContinuousLinearMap.mul ℝ ℝ))
  have hc : Continuous L := (continuous_cast_covector _).comp
    (ContinuousAlternatingMap.wedgeProductL (ContinuousLinearMap.mul ℝ ℝ)
      (∑ i, elementaryPositive Jx (a i))).continuous
  have hh : ∀ X ∈ PointedCone.hull ℝ (Set.range fun a' : Fin p → V →L[ℝ] ℝ =>
      wedgePow p (fun i => elementaryPositive Jx (a' i))),
      L X ∈ PointedCone.hull ℝ (Set.range fun a' : Fin (p + 1) → V →L[ℝ] ℝ =>
        wedgePow (p + 1) (fun i => elementaryPositive Jx (a' i))) := by
    intro X hX
    induction hX using Submodule.span_induction with
    | mem X hX =>
      obtain ⟨a', rfl⟩ := hX
      dsimp only [L]
      rw [PositiveCone.sum_wedge, ContinuousAlternatingMap.domDomCongr_sum]
      exact (PointedCone.hull ℝ _).sum_mem fun i _ =>
        PointedCone.subset_hull ⟨Fin.cons (a i) a',
          PositiveCone.wedgePow_elementary_cons Jx (a i) a'⟩
    | zero =>
      dsimp only [L]
      rw [PositiveCone.wedge_zero_of_right, PositiveCone.domDomCongr_zero']
      exact (PointedCone.hull ℝ _).zero_mem
    | add X Y _ _ hX hY =>
      dsimp only [L] at *
      rw [ContinuousAlternatingMap.wedge_add, ContinuousAlternatingMap.domDomCongr_add]
      exact (PointedCone.hull ℝ _).add_mem hX hY
    | smul c X _ hX =>
      dsimp only [L] at *
      rw [← Nonneg.coe_smul, ContinuousAlternatingMap.wedge_smul,
        ContinuousAlternatingMap.domDomCongr_smul, Nonneg.coe_smul]
      exact Submodule.smul_mem (PointedCone.hull ℝ _) c hX
  have hout := map_mem_closure hc hT hh
  exact hout

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

/-- A positive native two-form preserves the original closed strongly positive
cone under wedge; membership of the mixed product is a conclusion. -/
theorem isStronglyPositive_wedge {p : ℕ} (A : Form E M 2)
    (hA : ∀ x v w, A x ![J x v, J x w] = A x ![v, w])
    (hpos : ∀ x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < A x ![v, J x v])
    (T : Form E M (2 * p)) (hT : IsStronglyPositive T) :
    IsStronglyPositive (castForm (by omega : 2 + 2 * p = 2 * (p + 1)) (wedge A T)) := by
  intro x
  obtain ⟨a, ha⟩ := PositiveCone.exists_eq_sum_elementaryPositive A hA hpos x
  change ContinuousAlternatingMap.domDomCongr _
    (ContinuousAlternatingMap.wedgeProduct (A x) (T x) (ContinuousLinearMap.mul ℝ ℝ)) ∈ _
  rw [ha]
  exact wedge_sum_mem_cone (J x) a (hT x)

/-- The actual geometric mixed sum is strongly positive for positive inputs. -/
theorem isStronglyPositive_mixedPowerSum (S W : Form E M 2)
    (hS : ∀ x v w, S x ![J x v, J x w] = S x ![v, w])
    (hW : ∀ x v w, W x ![J x v, J x w] = W x ![v, w])
    (hSp : ∀ x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < S x ![v, J x v])
    (hWp : ∀ x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < W x ![v, J x v])
    (k : ℕ) : IsStronglyPositive (mixedPowerSum S W k) := by
  induction k with
  | zero => exact PositiveCone.isStronglyPositive_formWedgePow W hW hWp 0
  | succ k ih =>
    have h₁ := PositiveCone.isStronglyPositive_formWedgePow W hW hWp (k + 1)
    have h₂ := isStronglyPositive_wedge S hS hSp _ ih
    intro x
    change formWedgePow W (k + 1) x +
      (castForm _ (wedge S (mixedPowerSum S W k))) x ∈ _
    exact (PointedCone.hull ℝ (Set.range fun a : Fin (k + 1) →
      (TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) =>
        wedgePow (k + 1) (fun i => elementaryPositive (J x) (a i)))).closure.add_mem
      (h₁ x) (h₂ x)

variable [MeasurableSpace E] [BorelSpace E]

/-- A semipositive leading form paired with the actual positive mixed tail
has nonnegative original top integral in the complex orientation. -/
theorem topIntegral_two_wedge_nonneg {n p : ℕ} (hdeg : 2 + (2 + 2 * p) = n * 2)
    (b : Module.Basis (Fin (n * 2)) ℝ E) (hb : IsComplexOriented b)
    (τ A : Form E M 2) (hτ : IsSemipositive11 τ)
    (hA : ∀ x v w, A x ![J x v, J x w] = A x ![v, w])
    (hpos : ∀ x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < A x ![v, J x v])
    (T : Form E M (2 * p)) (hT : IsStronglyPositive T) :
    0 ≤ topIntegral b (castForm hdeg (wedge τ (wedge A T))) := by
  have hn : n = p + 2 := by omega
  subst n
  exact PositiveIntegral.topIntegral_wedge_nonneg_of_isSemipositive11
    (by omega : (2 + 2 * p) + 2 = (p + 2) * 2) b hb hτ (by omega)
    (isStronglyPositive_wedge A hA hpos T hT)

end ComplexManifold.NativeMixedPositivity
