/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointorders
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Kaehler.Basic

/-! # The prescribed scalar equation on the regular carrier -/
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

/-- The prescribed scalar solution, with its equation in real coordinates.
The reference density is in the same centered chart as the determinant.
No velocity, evolving metric or solution on the resolution is supplied. -/
def nativeDiscPointScalar {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {V : Type*} [TopologicalSpace V] [ChartedSpace F V]
    [IsManifold 𝓘(ℂ, F) ∞ V] (T : ℝ) (A χ : Form F V 2) (Φ : ℝ → V → ℝ)
    (D : V → ℝ) : Prop :=
  IsClosedReal11 A ∧ IsClosedReal11 χ ∧
  ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) ∞
    (fun p : ℝ × V => Φ p.1 p.2) (Ioo 0 T ×ˢ univ) ∧
  (∀ a b : ℝ, 0 < a → a ≤ b → b < T → ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x, |Φ t x| ≤ C) ∧
  ∀ t ∈ Ioo 0 T, ∀ x : V,
    let G := fun u w : TangentSpace 𝓘(ℝ, F) x =>
      A x ![u, J x w] + t * χ x ![u, J x w] + localDdc (Φ t) x u (J x w)
    let e := fun i => chartBasisVecFiber (I := 𝓘(ℝ, F)) x i x
    let B := Matrix.of fun i j => G (e i) (e j)
    (∀ u, u ≠ 0 → 0 < G u u) ∧
      HasDerivAt (fun s => Φ s x)
        (2 * Real.log (((Module.finrank ℂ F).factorial : ℝ) * Real.sqrt B.det / D x)) t

/-- Recover the positive-time metric, smooth slices and velocity on the
original regular space. Uniqueness is asserted only at the physical clocks. -/
def nativeDiscMarkingPointscalarContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    (T t₀ : ℝ), t₀ ∈ Ioo 0 T → ∀ (A χ : Form F V 2) (Φ : ℝ → V → ℝ) (D : V → ℝ),
    (∀ x, 0 < D x) → nativeDiscPointScalar T A χ Φ D →
    ∃ (h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) V) (f ν : ℝ → C^∞⟮𝓘(ℝ, F), V; ℝ⟯),
      (∀ t ∈ Ioo 0 T, ⇑(f t) = Φ t) ∧ nativeDiscPointPath T A χ h f ν ∧
      (∀ t ∈ Ioo 0 T, ∀ x, ν t x = 2 * Real.log
        (((Module.finrank ℂ F).factorial : ℝ) * chartDensity (h t) x x / D x)) ∧
      ∀ h' ν', nativeDiscPointPath T A χ h' f ν' →
        ∀ t ∈ Ioo 0 T, h' t = h t ∧ ν' t = ν t

open ComplexManifold.LocalPotentialEnergyConvergence
open private closed_add closed_smul from RicciFlow.Analysis.Complex.LocalPotentialEnergyConvergence

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]

local notation "II" => 𝓘(ℝ, F)

omit [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ, F) ∞ V] in
private lemma scalar_slices {T : ℝ} (Φ : ℝ → V → ℝ)
    (h : ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × V => Φ p.1 p.2) (Ioo 0 T ×ˢ univ)) :
    ∃ f : ℝ → C^∞⟮II, V; ℝ⟯, ∀ t ∈ Ioo 0 T, ⇑(f t) = Φ t := by
  classical
  have hs (t : ℝ) (ht : t ∈ Ioo 0 T) : ContMDiff II 𝓘(ℝ) ∞ (Φ t) := by
    intro x
    exact (h.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      (show (t, x) ∈ Ioo 0 T ×ˢ (univ : Set V) from ⟨ht, trivial⟩))).comp x
      (contMDiffAt_const.prodMk contMDiffAt_id)
  let f (t : ℝ) (ht : t ∈ Ioo 0 T) : C^∞⟮II, V; ℝ⟯ := ⟨Φ t, hs t ht⟩
  let g (t : ℝ) : C^∞⟮II, V; ℝ⟯ := if ht : t ∈ Ioo 0 T then f t ht else 0
  refine ⟨g, ?_⟩
  intro t ht
  have he : g t = f t ht := dite_eq_left ht
  rw [he]
  rfl

private lemma scalar_metric {T : ℝ} {A χ : Form F V 2} {Φ : ℝ → V → ℝ} {D : V → ℝ}
    (h : nativeDiscPointScalar T A χ Φ D) (t : ℝ) (ht : t ∈ Ioo 0 T)
    (f : C^∞⟮II, V; ℝ⟯) (hf : ⇑f = Φ t) :
    ∃ g : SmoothRiemannianMetric II V, CanonicalKahlerPotential.IsKahler g ∧
      canonicalFundamentalForm g = A + t • χ + manifoldDdc J f f.contMDiff ∧
      ∀ x : V, HasDerivAt (fun s => Φ s x)
        (2 * Real.log (((Module.finrank ℂ F).factorial : ℝ) * chartDensity g x x / D x)) t := by
  let B := A + t • χ + manifoldDdc J f f.contMDiff
  have hb : IsClosedReal11 B := closed_add _ _ (closed_add _ _ h.1 (closed_smul t χ h.2.1))
    ⟨by rw [exteriorDerivative_manifoldDdc], isReal11_manifoldDdc f.contMDiff⟩
  have he (x : V) (u w : TangentSpace II x) :
      B x ![u, J x w] = A x ![u, J x w] + t * χ x ![u, J x w] +
        localDdc (Φ t) x u (J x w) := by
    change A x ![u, J x w] + t * χ x ![u, J x w] +
      manifoldDdc J f f.contMDiff x ![u, J x w] = _
    rw [manifoldDdc_eq_localDdc, hf]
  have hp : ∀ x, FCapacityCanonicalApproximation.PosAt B x := by
    intro x u hu
    rw [he]
    exact (h.2.2.2.2 t ht x).1 u hu
  have hm := metricOfForm_formMetric B hb.2 hp
  have hc := metricOfForm_canonicalFundamentalForm hm
  refine ⟨formMetric B hb.2 hp, ⟨metricOfForm_hermitian hm, ?_⟩, hc, ?_⟩
  · rw [hc]
    exact hb.1
  intro x
  let e := fun i => chartBasisVecFiber (I := II) x i x
  have hd : chartGramMatrix (formMetric B hb.2 hp) x x = Matrix.of fun i j =>
      A x ![e i, J x (e j)] + t * χ x ![e i, J x (e j)] +
        localDdc (Φ t) x (e i) (J x (e j)) := by
    ext i j
    exact (hm x (e i) (e j)).trans (he x _ _)
  rw [chartDensity, hd]
  exact (h.2.2.2.2 t ht x).2

/-- Both the differentiable paths and their normalization are recovered from
the given scalar. Use an interior slice only to totalize the metric outside
the time interval in which the equation is asserted. -/
theorem native_disc_marking_pointscalar : nativeDiscMarkingPointscalarContract := by
  classical
  intro F _ _ _ V _ _ _ T t₀ ht₀ A χ Φ D _ h
  have hΦ := h.2.2.1
  obtain ⟨f, hf⟩ := scalar_slices Φ hΦ
  let I := Ioo 0 T
  let Ψ := fun t x => derivWithin (fun r => Φ r x) I t
  obtain ⟨ν, hν⟩ := scalar_slices Ψ (contMDiffOn_derivWithin_fst isOpen_Ioo.uniqueDiffOn hΦ)
  choose k hk he hd using fun t ht => scalar_metric h t ht (f t) (hf t ht)
  let g := fun t => if ht : t ∈ I then k t ht else k t₀ ht₀
  have hg (t) (ht : t ∈ Ioo 0 T) : g t = k t ht := by
    exact dite_eq_left ht
  have hv (t) (ht : t ∈ Ioo 0 T) (x : V) :
      ν t x = 2 * Real.log
        (((Module.finrank ℂ F).factorial : ℝ) * chartDensity (g t) x x / D x) := by
    rw [hν t ht, hg t ht]
    exact (hd t ht x).hasDerivWithinAt.derivWithin (isOpen_Ioo.uniqueDiffOn _ ht)
  have hp : nativeDiscPointPath T A χ g f ν := by
    refine ⟨hΦ.congr ?_, ?_, ?_, ?_⟩
    · intro q hq
      exact congrFun (hf q.1 hq.1) q.2
    · intro t ht x
      rw [hv t ht x, hg t ht]
      apply (hd t ht x).congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.eventually_mem ht] with r hr
      exact congrFun (hf r hr) x
    · intro a b ha hab hb
      obtain ⟨C, hC⟩ := h.2.2.2.1 a b ha hab hb
      refine ⟨C, fun t ht x => ?_⟩
      rw [hf t ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩]
      exact hC t ht x
    intro t ht
    rw [hg t ht]
    exact ⟨hk t ht, he t ht⟩
  refine ⟨g, f, ν, hf, hp, hv, ?_⟩
  intro g' ν' hp' t ht
  obtain ⟨hk₁, he₁⟩ := hp'.2.2.2 t ht
  obtain ⟨hk₂, he₂⟩ := hp.2.2.2 t ht
  refine ⟨native_disc_marking_common _ _ hk₁.1 hk₂.1 (he₁.trans he₂.symm), ?_⟩
  ext x
  exact (hp'.2.1 t ht x).unique (hp.2.1 t ht x)

end DifferentialGeometry.PDE.RicciFlow
end
