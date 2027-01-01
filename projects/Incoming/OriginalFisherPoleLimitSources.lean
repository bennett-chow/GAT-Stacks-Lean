/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeFisherPoleLimit
import OriginalLogFisherTestSources

/-! # All proper source times and completed poles -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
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

/-- The density family and every row are fixed before the proper
stop. The cap may diverge at the pole time. -/
def nativeSharpRowFisherContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (a T B : ℝ), 0 ≤ B →
    (∀ t ∈ Ico a T, ∀ x, -B ≤ S.scalar t x) →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure II M (g t)
    ∀ {X : Type*} [MetricSpace X] (G : Set X) (j : G → M)
      (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ) (k : ∀ t, X → Lp ℝ 2 (μ t))
      (ρ : X → ℝ → C^∞⟮II, M; ℝ⟯),
    (∀ t ∈ Ico a T, nativeRegularClock S G j t T (k t) ∧
      CanonicalKahlerPotential.IsKahler (g t) ∧
      ∀ b ∈ Ioo t T, nativeForcingSlab S t b T ∧ nativeForcingHeat S t b T P) →
    (∀ s ∈ Ioo a T, ∀ b ∈ Ioo s T, nativeSublevelGeometry S s b) →
    (∀ z, nativeFixedPoleHeat a T (fun r => nativeRowMeasure (μ r) (k r z)) P) →
    (∀ z, ∀ r ∈ Ioo a T, ⇑(ρ z r) =ᵐ[μ r] k r z) →
    (∀ s b : ℝ, a < s → s < b → b < T → ∃ K : ℝ, 0 ≤ K ∧
      ∀ r ∈ Icc s b, ∀ z x, 0 < ρ z r x ∧ ρ z r x ≤ K) →
    ∀ z, ∀ s ∈ Ioo a T,
      let ν := nativeRowMeasure (μ s) (k s z)
      let F := normGradSqFun (g s) (fun x => Real.log (ρ z s x))
      let m : ℝ := Module.finrank ℝ E
      Integrable F ν ∧
        (∫ x, F x ∂ν) + (∫ x, S.scalar s x ∂ν) ≤ m / (2 * (T - s)) ∧
        (∫ x, F x ∂ν) ≤ m / (2 * (T - s)) + B ∧
        (T - s) * (∫ x, F x ∂ν) ≤ m / 2 + B * (T - s)

/-- The same heat, rows and densities work for all s and b.
Only the auxiliary open core and cap need depend on b. -/
theorem native_sharp_row_fisher {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeSharpRowFisherContract S := by
  intro hS a T B hB hl g μ X _ G j P k ρ hclock hsub hrow hver hcap z s hs ν F m
  have hs' : s ∈ Ico a T := ⟨hs.1.le, hs.2⟩
  have ha : a ∈ Ico a T := left_mem_Ico.mpr (hs.1.trans hs.2)
  let N := fun r => nativeRowMeasure (μ r) (k r z)
  have hp (t) (ht : t ∈ Ico a T) := (hclock t ht).2.2
  have : IsProbabilityMeasure ν := (hrow z).1 s hs'
  obtain ⟨c, hsc, hct⟩ := exists_between hs.2
  have hi := ((native_row_ricci_action S hS a T B N P (hrow z) hB hl hp).1
    s c hs.1.le hsc hct).1
  refine native_fisher_pole_limit ν s T m B F (S.scalar s) hs.2 hi (hl s hs') ?_
  obtain ⟨u, hu⟩ := native_compact_entropy_square S hS a s T B hs.1 hB
    (hclock a ha).1.2.2.1 hl G j (k s) (hclock s hs').1 P hp
  intro b hb
  have hb' : b ∈ Ico a T := ⟨(hs.1.trans hb.1).le, hb.2⟩
  obtain ⟨U, hU, hfull, htrial⟩ := hu b hb (hsub s hs b hb)
    (hclock s hs').2.1 (hclock b hb').2.1
  obtain ⟨K, hK, hr⟩ := hcap s b hs.1 hb.1 hb.2
  have h0 := hr s (left_mem_Icc.mpr hb.1.le) z
  refine native_stopped_log_fisher S s b hb.1 N (k s z) (ρ z s) K U hU
    (hfull s) rfl (hver z s hs) (fun x => (h0 x).1) (fun x => (h0 x).2) ?_
  intro v hv hsup
  let f : M →ᵇ ℝ := ⟨⟨v, v.contMDiff.continuous⟩,
    Metric.isBounded_range_iff.mp (hv.isCompact_range v.contMDiff.continuous).isBounded⟩
  obtain ⟨_, hstart, _, _, hsq⟩ := htrial f hv v.contMDiff hsup
  refine ⟨u f, ?_, hsq (fun t => k t z) (ρ z) K hK ?_ (hrow z)⟩
  · ext x
    exact hstart x
  intro t ht
  have ht' : t ∈ Ioo a T := ⟨hs.1.trans_le ht.1, ht.2.trans_lt hb.2⟩
  have he := hver z t ht'
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hfamily⟩ :=
    (hclock t ⟨ht'.1.le, ht'.2⟩).1.2.2.2.2.2
  have hm := (hfamily.1 z).2.1
  refine ⟨?_, hm, ?_, he⟩
  · by_contra hn
    exact zero_ne_one ((integral_undef hn).symm.trans hm)
  filter_upwards [he] with x hx
  rw [← hx]
  exact ⟨(hr t ht z x).1.le, (hr t ht z x).2⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_sharp_row_fisher))

end DifferentialGeometry.PDE.RicciFlow
end
