/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted adaptation of the comparison map in NativeDiscMarkingPointpropermove.
-/
import TraceCap
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointpropermove

open Set Filter MeasureTheory Manifold
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.VectorField
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Integral.Measure
open scoped BoundedContinuousFunction Manifold ContDiff Topology
open private proper_clock from OriginalScalarPathsSources

namespace MMPCheck

noncomputable section
attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {V : Type*} [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
local notation "II" => 𝓘(ℝ, E)

/-- At a given proper source time one constant bounds all probability rows.
A single compactly supported smooth approximation works for all their labels.
The time is fixed before the approximation and the energy slack are chosen. -/
def SmoothSources [MeasurableSpace V] (g : SmoothRiemannianMetric II V) (ν : Measure V)
    {N : Type*} (k : N → Lp ℝ 2 ν) : Prop :=
  (∃ K : ℝ, ∀ y, IsProbabilityMeasure (nativeRowMeasure ν (k y)) ∧
    nativeRowMeasure ν (k y) ≤ ENNReal.ofReal K • ν) ∧
  ∀ f : V →ᵇ ℝ, (∀ x y, edist (f x) (f y) ≤ riemannianEDistOf g x y) →
    ∀ η : ℝ, 0 < η → ∃ u : C^∞⟮II, V; ℝ⟯, HasCompactSupport u ∧
      ∀ y, let ρ := nativeRowMeasure ν (k y)
           |(∫ x, f x ∂ρ) - ∫ x, u x ∂ρ| ≤ η / 4 ∧
           ∀ δ : ℝ, δ ≤ η / 2 → (∫ x, normGradSqFun g u x + δ ∂ρ) ≤ 1 + η

variable {U : Type*} [TopologicalSpace U] [ChartedSpace E U] [IsManifold 𝓘(ℂ, E) ∞ U]
    [T2Space U] [SigmaCompactSpace U] [ConnectedSpace U]
    [T2Space V] [SigmaCompactSpace V] [ConnectedSpace V]
private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

/-- Recover the two estimates from the same open immersion and terminal trace. -/
theorem smooth_sources {D : RealTimeInterval} (S : SolutionOn (I := II) (M := U) D)
    (A : SolutionOn (I := II) (M := V) D) (T s : ℝ) (hs : s ∈ Ioo 0 T)
    (hS : IsSolutionOn S) (hv : nativeVarianceGeometry S 0 T)
    (hsm : ∃ a K, nativeScalarSmoothing S s T a K)
    (i : U → V) (hi : nativeDiscPointForward E i) (hp : nativeDiscPrincipalRange E (range i))
    (hg : nativeDiscPointTransport i A.family.metric S.family.metric)
    {W N : Type*} [TopologicalSpace N] (q : W → N) (j : W → U) (hd : DenseRange q)
    (Q : ℝ → ℝ → (V →ᵇ ℝ) → V →ᵇ ℝ) (hQ : nativeDiscHeatEvolution A T Q) :
    let ν := riemannianVolumeMeasure II V (A.family.metric s)
    ∀ k : N → Lp ℝ 2 ν, nativeDiscRowTrace ν q (i ∘ j) T (Q s) k →
      SmoothSources (A.family.metric s) ν k := by
  intro ν k htr
  obtain ⟨a, K, hscalar⟩ := hsm
  obtain ⟨_, O, e, _, he⟩ := hi
  let b : U ≃ₘ⟮II, II⟯ O :=
    ⟨e.toEquiv, SchwarzPotential.contMDiff_real_of_complex e.contMDiff,
      SchwarzPotential.contMDiff_real_of_complex e.symm.contMDiff⟩
  have heq : i = (Subtype.val : O → V) ∘ b := (funext he).symm
  have hl : IsLocalDiffeomorph II II ∞ i := by
    rw [heq]
    intro x
    exact (b.isLocalDiffeomorph x).comp II V (isLocalDiffeomorph_subtype_val O (b x))
  have hj : Function.Injective i := heq.symm ▸ (Subtype.val_injective.comp b.injective)
  obtain ⟨hm, χ, hc, ht, hcost⟩ :=
    physical_cutoffs S T s hs hv (A.family.metric s) i hl hj hp (hg s)
  have hcap := cap_of_scalar_smoothing S A T s hs hS hv a K hscalar i hl
    (fun t _ => hg t) q j hd Q hQ hm k htr
  refine ⟨⟨K s, hcap⟩, ?_⟩
  intro f hf η hη
  obtain ⟨_, _, _, hfin, _⟩ := proper_clock S hv hs.1 hs.2
  have hν : IsFiniteMeasure ν := by
    unfold ν
    rw [← hm.map_eq]
    infer_instance
  have hcore := core_from_cutoffs (A.family.metric s) f hf hν χ hc ht hcost
  obtain ⟨u, hu, htest⟩ := core_test (A.family.metric s) f hcore (K s) η hη hν
  exact ⟨u, hu, fun y => htest _ (hcap y).1 (hcap y).2⟩

end
end MMPCheck
