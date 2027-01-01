/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeScalarPrefix
import OriginalLogHeatTrialSources

/-! # All starting clocks against one conjugate heat path -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The same reverse evolution acts at each lag, paired against the
unique positive forward operator in the actual endpoint measures. -/
def nativePrefixPairingContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (c T : ℝ) (hT : 0 < T), Icc (c - T) c ⊆ D.regular →
    ∀ (F : NativeSlabEvolution (c := c) S hT) (a : ℝ) (ha : 0 < a) (ht : a ≤ T),
      let μ := fun t => riemannianVolumeMeasure I M (S.family.metric t)
      let L := Lp ℝ 2 (μ c)
      ∃ P : L →L[ℝ] L,
        (∀ f h : L, Integrable (fun x => P f x * h x) (μ c) ∧
          Integrable (fun x => f x * F.scalarL2 h ⟨a, ha.le, ht⟩ x) (μ (c - a)) ∧
          (∫ x, P f x * h x ∂μ c) =
            ∫ x, f x * F.scalarL2 h ⟨a, ha.le, ht⟩ x ∂μ (c - a)) ∧
        (∀ f h : L, (∀ᵐ x ∂μ c, f x ≤ h x) → ∀ᵐ x ∂μ c, P f x ≤ P h x) ∧
        Nonempty (NativeSlabEvolution (c := c) S ha) ∧
        ∀ G : NativeSlabEvolution (c := c) S ha,
          nativeForwardEndpointPairing S ha G P ∧
          ∀ Q : L →L[ℝ] L, nativeForwardEndpointPairing S ha G Q → Q = P

/-- The forward test may start at any proper earlier time without
changing the chosen conjugate field on the long slab. -/
theorem native_prefix_pairing {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativePrefixPairingContract S := by
  intro hS c T hT hreg F a ha ht μ L
  obtain ⟨⟨G⟩, he⟩ := native_scalar_prefix S hS c T hT hreg F a ha ht
  have hr : Icc (c - a) c ⊆ D.regular :=
    (Icc_subset_Icc (sub_le_sub_left ht c) le_rfl).trans hreg
  obtain ⟨P, hp, _, ho, hu, _⟩ := exists_native_positive_forward_operator S hS ha hr G
  let z : Icc (0 : ℝ) a := ⟨a, ha.le, le_rfl⟩
  refine ⟨P, ?_, ho, ⟨G⟩, ?_⟩
  · intro f h
    have hm := hp f h
    rw [(he G h).1 z] at hm
    exact hm
  intro G'
  have hv (h : L) : G'.scalarL2 h z = G.scalarL2 h z :=
    ((he G' h).1 z).trans ((he G h).1 z).symm
  constructor
  · intro f h
    rw [hv h]
    exact hp f h
  intro Q hQ
  apply hu
  intro f h
  rw [← hv h]
  exact hQ f h

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_prefix_pairing))

end DifferentialGeometry.PDE.RicciFlow
end
