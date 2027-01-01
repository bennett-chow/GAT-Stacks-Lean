/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointmodel
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Kaehler.Basic

/-! # The scalar equation in two local projective potentials -/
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

open CategoryTheory AlgebraicGeometry

open DifferentialGeometry.Integral.Measure
attribute [local instance] ComplexManifold.realIsManifold

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Riemannian UniformSpace

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped BoundedContinuousFunction

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.Geometry.VectorField

open FCapacityCanonicalApproximation

open HomogeneousLocalization

open FCapacityReferenceVolumeRicciProof

open DifferentialGeometry.Tensor.Coordinates

/-- The given solution in its original local potentials. The exponential
density identity involves neither division by the density nor an auxiliary metric. -/
def nativeDiscPointLeviFlow {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {V : Type*} [TopologicalSpace V] [ChartedSpace F V]
    [IsManifold 𝓘(ℂ, F) ∞ V] (T : ℝ) (H K : V → V → ℝ) (Φ : ℝ → V → ℝ)
    (D : V → ℝ) : Prop :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) ∞
    (fun p : ℝ × V => Φ p.1 p.2) (Ioo 0 T ×ˢ univ) ∧
  (∀ a b : ℝ, 0 < a → a ≤ b → b < T → ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x, |Φ t x| ≤ C) ∧
  ∀ t ∈ Ioo 0 T, ∀ x : V,
    let f := fun y => (1 - t / T) * H x y + t / T * K x y + Φ t y
    let G := fun u w : TangentSpace 𝓘(ℝ, F) x =>
      localDdc f x u (J x w)
    let e := fun i => chartBasisVecFiber (I := 𝓘(ℝ, F)) x i x
    let B := Matrix.of fun i j => G (e i) (e j)
    (∀ u, u ≠ 0 → 0 < G u u) ∧
      ∃ v : ℝ, HasDerivAt (fun s => Φ s x) v t ∧
        D x * Real.exp (v / 2) = ((Module.finrank ℂ F).factorial : ℝ) * Real.sqrt B.det

/-- In the prescribed gauge the positive density is determined at any
one proper clock. Recover the global scalar equation with its factor two. -/
def nativeDiscMarkingPointleviflowContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    (T t₀ : ℝ), t₀ ∈ Ioo 0 T →
    ∀ (H K : V → V → ℝ) (A B : Form F V 2),
    nativeDiscPointModel H A → nativeDiscPointModel K B →
    ∀ (Φ : ℝ → V → ℝ) (D : V → ℝ), nativeDiscPointLeviFlow (F := F) T H K Φ D →
    (∀ x, 0 < D x) ∧ (∀ D', nativeDiscPointLeviFlow (F := F) T H K Φ D' → D' = D) ∧
      nativeDiscPointScalar T A (T⁻¹ • (B - A)) Φ D

open ComplexManifold.LocalPotentialEnergyConvergence
open private closed_add closed_smul from RicciFlow.Analysis.Complex.LocalPotentialEnergyConvergence
open private scalar_slices from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointscalar

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]

local notation "II" => 𝓘(ℝ, F)

private lemma levi_pair (T t : ℝ) (H K : V → V → ℝ) (A B : Form F V 2)
    (ha : nativeDiscPointModel H A) (hb : nativeDiscPointModel K B)
    (φ : V → ℝ) (hs : ContMDiff II 𝓘(ℝ) ∞ φ) (x : V) (u w : TangentSpace II x) :
    localDdc (fun y => (1 - t / T) * H x y + t / T * K x y + φ y) x u w =
      A x ![u, w] + t * (T⁻¹ • (B - A)) x ![u, w] + localDdc φ x u w := by
  obtain ⟨U, hU, ho, hx⟩ := _root_.mem_nhds_iff.mp (((ha.2 x).1).and ((hb.2 x).1))
  have hh : ContMDiffOn II 𝓘(ℝ) ∞ (fun y => (1 - t / T) * H x y) U :=
    fun y hy => (contMDiffAt_const.mul (hU hy).1).contMDiffWithinAt
  have hk : ContMDiffOn II 𝓘(ℝ) ∞ (fun y => t / T * K x y) U :=
    fun y hy => (contMDiffAt_const.mul (hU hy).2).contMDiffWithinAt
  have hsum : ContMDiffOn II 𝓘(ℝ) ∞ (fun y => (1 - t / T) * H x y + t / T * K x y) U :=
    hh.add hk
  rw [localDdc_add ho hsum hs.contMDiffOn hx, localDdc_add ho hh hk hx,
    localDdc_const_mul, localDdc_const_mul, ← (ha.2 x).2, ← (hb.2 x).2]
  rw [sub_eq_add_neg B A, ← neg_one_smul ℝ A]
  change _ = A x ![u, w] + t * (T⁻¹ * (B x ![u, w] + -1 * A x ![u, w])) + _
  rw [div_eq_mul_inv]
  ring

private lemma levi_positive (A χ : Form F V 2) (ha : IsClosedReal11 A)
    (hχ : IsClosedReal11 χ) (t : ℝ) (f : C^∞⟮II, V; ℝ⟯)
    (G : ∀ x : V, TangentSpace II x → TangentSpace II x → ℝ)
    (he : ∀ x u w, G x u w = A x ![u, J x w] + t * χ x ![u, J x w] +
      localDdc f x u (J x w)) (hp : ∀ x u, u ≠ 0 → 0 < G x u u) (x : V) :
    let e := fun i => chartBasisVecFiber (I := II) x i x
    0 < Real.sqrt (Matrix.of fun i j => G x (e i) (e j)).det := by
  let B := A + t • χ + manifoldDdc J f f.contMDiff
  have hb : IsClosedReal11 B := closed_add _ _ (closed_add _ _ ha (closed_smul t χ hχ))
    ⟨by rw [exteriorDerivative_manifoldDdc], isReal11_manifoldDdc f.contMDiff⟩
  have he' (x : V) (u w : TangentSpace II x) : B x ![u, J x w] = G x u w := by
    change A x ![u, J x w] + t * χ x ![u, J x w] +
      manifoldDdc J f f.contMDiff x ![u, J x w] = _
    rw [he, manifoldDdc_eq_localDdc]
  have hpos : ∀ x, FCapacityCanonicalApproximation.PosAt B x := by
    intro y u hu
    rw [he']
    exact hp y u hu
  let g := formMetric B hb.2 hpos
  have hm := metricOfForm_formMetric B hb.2 hpos
  intro e
  have hmat : chartGramMatrix g x x = Matrix.of fun i j => G x (e i) (e j) := by
    ext i j
    exact (hm x (e i) (e j)).trans (he' x _ _)
  rw [← hmat]
  exact chartDensity_pos g x (by
    simpa only [TangentBundle.trivializationAt_baseSet] using mem_chart_source F x)

private lemma levi_log {v d a : ℝ} (ha : 0 < a) (he : d * Real.exp (v / 2) = a) :
    0 < d ∧ 2 * Real.log (a / d) = v := by
  have hd : 0 < d := pos_of_mul_pos_left (he.symm ▸ ha) (Real.exp_pos _).le
  rw [← he, mul_div_cancel_left₀ _ hd.ne', Real.log_exp, mul_div_cancel₀ _ two_ne_zero]
  exact ⟨hd, rfl⟩

/-- Compute the same Gram matrix before passing to logarithms.
The chosen clock is needed only for uniqueness and positivity of the density. -/
theorem native_disc_marking_pointleviflow : nativeDiscMarkingPointleviflowContract := by
  intro E _ _ _ Y _ _ _ T t₀ ht₀ H K A B ha hb Φ D h
  let χ := T⁻¹ • (B - A)
  have hχ : IsClosedReal11 χ := by
    apply closed_smul
    rw [sub_eq_add_neg, ← neg_one_smul ℝ A]
    exact closed_add _ _ hb.1 (closed_smul _ _ ha.1)
  obtain ⟨f, hf⟩ := scalar_slices Φ h.1
  let G := fun t (x : Y) (u w : TangentSpace 𝓘(ℝ, E) x) =>
    localDdc (fun y => (1 - t / T) * H x y + t / T * K x y + Φ t y) x u (J x w)
  have he (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Y) (u w : TangentSpace 𝓘(ℝ, E) x) :
      G t x u w = A x ![u, J x w] + t * χ x ![u, J x w] + localDdc (Φ t) x u (J x w) :=
    levi_pair T t H K A B ha hb _ (by rw [← hf t ht]; exact (f t).contMDiff) x u (J x w)
  have hpos (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Y) :
      let e := fun i => chartBasisVecFiber (I := 𝓘(ℝ, E)) x i x
      0 < ((Module.finrank ℂ E).factorial : ℝ) *
        Real.sqrt (Matrix.of fun i j => G t x (e i) (e j)).det := by
    apply mul_pos (by positivity)
    apply levi_positive A χ ha.1 hχ t (f t) (G t) _ (fun y => (h.2.2 t ht y).1)
    rw [hf t ht]
    exact he t ht
  refine ⟨?_, ?_, ha.1, hχ, h.1, h.2.1, ?_⟩
  · intro x
    obtain ⟨v, -, hv⟩ := (h.2.2 t₀ ht₀ x).2
    exact (levi_log (hpos t₀ ht₀ x) hv).1
  · intro D' h'
    funext x
    obtain ⟨v, hd, hv⟩ := (h.2.2 t₀ ht₀ x).2
    obtain ⟨w, hd', hw⟩ := (h'.2.2 t₀ ht₀ x).2
    rw [hd'.unique hd] at hw
    exact mul_right_cancel₀ (Real.exp_pos _).ne' (hw.trans hv.symm)
  intro t ht x
  obtain ⟨v, hd, hv⟩ := (h.2.2 t ht x).2
  have hp := (levi_log (hpos t ht x) hv).2
  intro G' e M
  have eq : G' = G t x := funext fun u => funext fun w => (he t ht x u w).symm
  constructor
  · rw [eq]
    exact (h.2.2 t ht x).1
  · dsimp only [M]
    rw [eq]
    exact hp.symm ▸ hd

end DifferentialGeometry.PDE.RicciFlow
end
