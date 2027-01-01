/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLogProfile

/-! # Fixed endpoint comparison for moving affine powers -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.DifferentialForm DifferentialGeometry.ComplexDifferential
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
open MeasureTheory DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Analysis.ConvexLogCutoff
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
local notation "II" => 𝓘(ℝ, E)
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "Sc" => C^∞⟮𝓘(ℝ, E), M; ℝ⟯
variable [T2Space M] [SigmaCompactSpace M]

/-- The sum of the two affine endpoints dominates the energy
of the entire open affine segment. No positive lower bound
for the second endpoint or the clock fraction is used. -/
def nativeDiscAffineCeilingContract (B : Form E M 2) : Prop :=
  ∀ A Z : Form E M 2, IsClosedReal11 A → IsClosedReal11 Z →
    (∀ x v, v ≠ 0 → 0 < A x ![v, J x v]) → IsSemipositive11 Z →
    ∀ (H t : ℝ), IsSemipositive11 (H • B - (A + Z)) → t ∈ Ioo (0 : ℝ) 1 →
      let W := (1 - t) • A + t • Z
      IsClosedReal11 W ∧ (∀ x v, v ≠ 0 → 0 < W x ![v, J x v]) ∧
      IsSemipositive11 (H • B - W) ∧
        ∀ (L : Sc) (k : ℕ) (b : Module.Basis (Fin ((k + 2) * 2)) ℝ E), IsComplexOriented b →
          let Q := differentialWedge L (manifoldDc J L L.contMDiff)
          let R (F : Form E M 2) : Form E M ((k + 2) * 2) := castForm (by omega)
            (wedge (formWedgePow F (k + 1)) Q)
          ∀ x, R W x (fun i => (b i : TangentSpace II x)) ≤
            R (A + Z) x (fun i => (b i : TangentSpace II x))

open ComplexManifold.MixedPowerTranspose
open private closed_add closed_smul even_comm
  from RicciFlow.Analysis.Complex.LocalPotentialVolumeConvergence
open private log_square square_diagonal from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLogProfile
open private cutoff_invariant from RicciFlow.Analysis.Complex.NativePhysicalEnergyIntegral
open private two_wedge_nonneg from RicciFlow.Analysis.Complex.CompactMixedSquareBound

omit [T2Space M] [SigmaCompactSpace M] in
private lemma power_order (Θ W : Form E M 2) (ht : IsClosedReal11 Θ) (hw : IsClosedReal11 W)
    (hp : ∀ x v, v ≠ 0 → 0 < Θ x ![v, J x v])
    (hwp : ∀ x v, v ≠ 0 → 0 < W x ![v, J x v])
    (hd : IsClosedReal11 (Θ - W)) (hdp : ∀ x v, v ≠ 0 → 0 < (Θ - W) x ![v, J x v])
    (L : Sc) (k : ℕ) (b : Module.Basis (Fin ((k + 2) * 2)) ℝ E)
    (hb : IsComplexOriented b) (x : M) :
    let R (F : Form E M 2) : Form E M ((k + 2) * 2) := castForm (by omega)
      (wedge (formWedgePow F (k + 1)) (log_square L))
    R W x (fun i => (b i : TangentSpace II x)) ≤ R Θ x (fun i => (b i : TangentSpace II x)) := by
  let Q := log_square L
  let e := fun i => (b i : TangentSpace II x)
  have hQ : IsSemipositive11 Q := by
    refine ⟨cutoff_invariant L, fun y v => ?_⟩
    dsimp only [Q]
    rw [square_diagonal]
    positivity
  have hT := NativeMixedPositivity.isStronglyPositive_mixedPowerSum Θ W ht.2 hw.2 hp hwp k
  have h : 0 ≤ castForm (by omega : 2 * (k + 1) + 2 = (k + 2) * 2)
      (wedge (formWedgePow Θ (k + 1) - formWedgePow W (k + 1)) Q) x e := by
    rw [even_comm _ Q, castForm_castForm, formWedgePow_sub, castForm_wedge_right,
      castForm_castForm]
    exact two_wedge_nonneg _ b hb Q (Θ - W) hQ hd.2 hdp _ hT x
  rw [sub_eq_add_neg, ← neg_one_smul ℝ (formWedgePow W (k + 1)), add_wedge, smul_wedge,
    castForm_add, castForm_smul] at h
  intro R
  change 0 ≤ R Θ x e + (-1) * R W x e at h
  change R W x e ≤ R Θ x e
  linarith only [h]

omit [T2Space M] [SigmaCompactSpace M] in
/-- Both the affine form and the difference from the fixed
sum contain a strictly positive multiple of the first endpoint. -/
theorem native_disc_affine_ceiling (B : Form E M 2) : nativeDiscAffineCeilingContract B := by
  intro A Z ha hz hp hs H t hB ht W
  have hw : IsClosedReal11 W :=
    closed_add _ _ (closed_smul (1 - t) _ ha) (closed_smul t _ hz)
  have hd : A + Z - W = t • A + (1 - t) • Z := by
    dsimp only [W]
    module
  have hdc : IsClosedReal11 (A + Z - W) := by
    rw [hd]
    exact closed_add _ _ (closed_smul t _ ha) (closed_smul (1 - t) _ hz)
  have hwp (x v) (hv : v ≠ 0) : 0 < W x ![v, J x v] :=
    add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht.2) (hp x v hv))
      (mul_nonneg ht.1.le (hs.2 x v))
  have hdp (x v) (hv : v ≠ 0) : 0 < (A + Z - W) x ![v, J x v] := by
    rw [hd]
    exact add_pos_of_pos_of_nonneg (mul_pos ht.1 (hp x v hv))
      (mul_nonneg (sub_nonneg.mpr ht.2.le) (hs.2 x v))
  have htp (x v) (hv : v ≠ 0) : 0 < (A + Z) x ![v, J x v] :=
    add_pos_of_pos_of_nonneg (hp x v hv) (hs.2 x v)
  refine ⟨hw, hwp, ?_, fun L k b hb => power_order _ _ (closed_add _ _ ha hz)
    hw htp hwp hdc hdp L k b hb⟩
  rw [show H • B - W = (H • B - (A + Z)) + (A + Z - W) by abel]
  constructor
  · intro x v w
    let F := H • B - (A + Z)
    let D := A + Z - W
    change F x ![J x v, J x w] + D x ![J x v, J x w] = F x ![v, w] + D x ![v, w]
    exact congrArg₂ (· + ·) (hB.1 x v w) (hdc.2 x v w)
  intro x v
  by_cases hv : v = 0
  · subst v
    exact le_of_eq (((H • B - (A + Z) + (A + Z - W)) x).map_coord_zero 0 rfl).symm
  exact add_nonneg (hB.2 x v) (hdp x v hv).le

end DifferentialGeometry.PDE.RicciFlow
end
