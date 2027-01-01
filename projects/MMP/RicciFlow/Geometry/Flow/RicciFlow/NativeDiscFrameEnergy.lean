/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscNormalEnergy

/-! # Chart pullback of physical energy forms -/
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
open DifferentialGeometry.DifferentialForm
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

/-- Compare native top forms in any positive orientation
using one model frame. Keep the weighted pair normalization. -/
def nativeDiscFrameEnergyContract (L : Sc) : Prop :=
  ∀ B Θ : Form E M 2, IsClosedReal11 B → (∀ p v, v ≠ 0 → 0 < B p ![v, J p v]) →
  ∀ (n : ℕ) (Ω : TopologicalSpace.Opens (Model (n + 1))) (g : LocalMetric n Ω),
    Kahler.Hermitian g →
    ∀ (F : Semipositive.Field n) (f : Model (n + 1) → ℝ) (x : Model (n + 1)),
      x ∈ (Ω : Set (Model (n + 1))) →
      ∀ (p : M) (e : Model (n + 1) →L[ℝ] TangentSpace II p),
        (∀ v, e (complexJ (n + 1) v) = J p (e v)) →
        (B p).compContinuousLinearMap e = Kahler.fundamentalForm g x →
        (Θ p).compContinuousLinearMap e = fieldForm F x →
        (∀ v, mvfderiv II L p (e v) = fderiv ℝ f x v) →
        let Q := differentialWedge L (manifoldDc J L L.contMDiff)
        let R : Form E M ((n + 1) * 2) := castForm (by omega) (wedge (formWedgePow Θ n) Q)
        let P : Form E M ((n + 1) * 2) := castForm (by omega) (formWedgePow B (n + 1))
        ∀ b : Module.Basis (Fin ((n + 1) * 2)) ℝ E, IsComplexOriented b →
          let v := fun i => (b i : TangentSpace II p)
          And (0 ≤ P p v)
          (2 * ((n + 1).factorial : ℝ) * Kahler.density g x * R p v =
            weightedEnergy (fieldWeight F) f x * P p v)

open private pair_form_apply topCoeff_reindex
  from RicciFlow.Analysis.Complex.ClosedFormLogarithmicEnergy
open private cutoff_apply from RicciFlow.Analysis.Complex.NativePhysicalEnergyIntegral
open private even_comm from RicciFlow.Analysis.Complex.LocalPotentialVolumeConvergence
open private eval_nonneg weak_positive from RicciFlow.Geometry.Flow.RicciFlow.NativeOpenMass

omit [FiniteDimensional ℂ E] in
private lemma frame_power {d : ℕ} (A : Form E M 2) (p : M)
    (e : Model d →L[ℝ] TangentSpace II p) (k : ℕ) :
    ((formWedgePow A k) p).compContinuousLinearMap e =
      wedgePower ((A p).compContinuousLinearMap e) k := by
  induction k with
  | zero => ext v; rfl
  | succ k ih =>
    erw [formWedgePow, castForm_apply, DifferentialForm.domDomCongr_compContinuousLinearMap]
    change domDomCongr _ (((A p) ∧[ℝ] (formWedgePow A k p)).compContinuousLinearMap e) = _
    erw [DifferentialForm.wedge_product_compContinuousLinearMap, ih, wedgePower]
    rfl

private lemma frame_square {d : ℕ} (L : Sc) (p : M)
    (e : Model (d + 1) →L[ℝ] TangentSpace II p) (f : Model (d + 1) → ℝ) (x : Model (d + 1))
    (he : ∀ v, e (complexJ (d + 1) v) = J p (e v))
    (hf : ∀ v, mvfderiv II L p (e v) = fderiv ℝ f x v) :
    (differentialWedge L (manifoldDc J L L.contMDiff) p).compContinuousLinearMap e =
      realD f x ∧[ℝ] dCMap (d + 1) (fderiv ℝ f x) := by
  ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  have he' : e ∘ ![v 0, v 1] = ![e (v 0), e (v 1)] := by
    ext i
    fin_cases i <;> rfl
  rw [hv, compContinuousLinearMap_apply, he', cutoff_apply, realD, pair_form_apply,
    ← he, ← he, hf, hf, hf, hf]
  ring

private lemma frame_coeff {n : ℕ} (L : Sc) (Θ : Form E M 2) (p : M)
    (e : Model (n + 1) →L[ℝ] TangentSpace II p) (F : Semipositive.Field n)
    (f : Model (n + 1) → ℝ) (x : Model (n + 1))
    (he : ∀ v, e (complexJ (n + 1) v) = J p (e v))
    (hΘ : (Θ p).compContinuousLinearMap e = fieldForm F x)
    (hf : ∀ v, mvfderiv II L p (e v) = fderiv ℝ f x v) :
    let Q := differentialWedge L (manifoldDc J L L.contMDiff)
    let R : Form E M ((n + 1) * 2) := castForm (by omega) (wedge (formWedgePow Θ n) Q)
    2 * topCoeff (n := n) (by omega) ((R p).compContinuousLinearMap e) =
      weightedEnergy (fieldWeight F) f x := by
  intro Q R
  dsimp only [R]
  erw [even_comm (formWedgePow Θ n), castForm_castForm, castForm_apply,
    DifferentialForm.domDomCongr_compContinuousLinearMap, topCoeff_reindex]
  change 2 * topCoeff (n := n) (by omega)
    ((Q p ∧[ℝ] formWedgePow Θ n p).compContinuousLinearMap e) = _
  dsimp only [Q]
  erw [DifferentialForm.wedge_product_compContinuousLinearMap,
    frame_square L p e f x he hf, frame_power, hΘ]
  rfl

omit [FiniteDimensional ℂ E] in
private lemma frame_ratio {N : ℕ} (b : Module.Basis (Fin N) ℝ E)
    (P R : E [⋀^Fin N]→L[ℝ] ℝ) (v : Fin N → E) :
    P v * R b = R v * P b := by
  have h (A : E [⋀^Fin N]→L[ℝ] ℝ) : A v = A b * b.det v := by
    simpa using DFunLike.congr_fun (A.toAlternatingMap.eq_smul_basis_det b) v
  rw [h P, h R]
  ring

/-- Compute the two pulled-back coefficients in one and
the same frame. The determinant cancels algebraically,
so only the sign of the reference in the test basis is needed. -/
theorem native_disc_frame_energy (L : Sc) : nativeDiscFrameEnergyContract L := by
  intro B Θ hc hp n Ω g hg F f x hx p e he hB hΘ hf Q R P b hb v
  constructor
  · dsimp only [P]
    rw [formWedgePow, castForm_castForm]
    exact eval_nonneg _ b hb (weak_positive B hc hp)
      (PositiveCone.isStronglyPositive_formWedgePow B hc.2 hp n) p
  have hP : topCoeff (n := n) (by omega) ((P p).compContinuousLinearMap e) =
      ((n + 1).factorial : ℝ) * Kahler.density g x := by
    dsimp only [P]
    erw [castForm_apply, DifferentialForm.domDomCongr_compContinuousLinearMap,
      topCoeff_reindex, frame_power, hB]
    exact topCoeff_wedgePower hg hx
  have hR := frame_coeff L Θ p e F f x he hΘ hf
  dsimp only at hR
  rw [mul_assoc (2 : ℝ) _ (Kahler.density g x), ← hP, ← hR, mul_assoc, mul_assoc]
  exact congrArg (2 * ·)
    (frame_ratio b (P p) (R p) (e ∘ realFrame n _ (by omega)))

end DifferentialGeometry.PDE.RicciFlow
end
