/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointpeak

/-! # Terminal representation and all-clock coherence on the compact carrier -/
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

/-- One family of physical classes before all tests and time windows.
The density cap depends on the positive source clock. -/
def nativeDiscPointRows {Y N : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [TopologicalSpace N] (m : ℝ → Measure Y) (q : Y → N) (T : ℝ)
    (P : ℝ → ℝ → (Y →ᵇ ℝ) → Y →ᵇ ℝ) (k : ∀ s, N → Lp ℝ 2 (m s)) : Prop :=
  (∀ s ∈ Ioo 0 T, nativeDiscRowTrace (m s) q id T (P s) (k s) ∧
    (∀ u, nativeDiscRowTrace (m s) q id T (P s) u → u = k s) ∧
    ∃ K : ℝ, 0 < K ∧ ∀ z, (∀ᵐ x ∂m s, k s z x ≤ K) ∧ ‖k s z‖ ^ 2 ≤ K) ∧
  ∀ a ∈ Ioo 0 T, ∀ z, nativeFixedPoleHeat a T (fun s => nativeRowMeasure (m s) (k s z)) P

/-- A homeomorphic marking and the same scalar evolution suffice for
simultaneous representation. No terminal kernel is prescribed. -/
def nativeDiscMarkingPointrowsContract : Prop :=
  ∀ {Y N : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace.MetrizableSpace Y] [TopologicalSpace N]
    (m : ℝ → Measure Y) (e : Y ≃ₜ N) (T : ℝ) (n : ℕ) (d : ℝ → Y → Y → ℝ)
    (P : ℝ → ℝ → (Y →ᵇ ℝ) → Y →ᵇ ℝ),
    (∀ s ∈ Ioo 0 T, IsFiniteMeasure (m s)) →
    nativeDiscPointPeak m n T P → nativeDiscPointCaloric d T P →
    (∀ s ∈ Ioo 0 T, ∀ r ∈ Ioo s T, ∀ f, ∀ t ∈ Ico r T, P r t (P s r f) = P s t f) →
    (∀ s ∈ Ioo 0 T, ∀ t ∈ Ico s T, ∀ x, ∃ L : (Y →ᵇ ℝ) →ₗ[ℝ] ℝ,
      (∀ f, L f = P s t f x) ∧ L 1 = 1 ∧ ∀ f : Y →ᵇ ℝ, (∀ y, 0 ≤ f y) → 0 ≤ L f) →
    ∃ k, nativeDiscPointRows m e T P k

private lemma peak_integral {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (m : Measure Y) (K : ℝ) (L : (Y →ᵇ ℝ) →ₗ[ℝ] ℝ) (k : Lp ℝ 2 m)
    (hk : nativePhysicalProbability m K L k) (f : Y →ᵇ ℝ) :
    (∫ x, f x ∂nativeRowMeasure m k) = L f := by
  rw [← hk.2.2.2 f, nativeRowMeasure, integral_withDensity_eq_integral_toReal_smul₀
    (Lp.aestronglyMeasurable _).aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hk.1] with x hx
  rw [ENNReal.toReal_ofReal hx.1, smul_eq_mul]

/-- Choose the smoothing constant for one source before the pole.
The terminal map on each test is continuous. Physical uniqueness then
identifies every class selected in the composition argument. -/
theorem native_disc_marking_pointrows : nativeDiscMarkingPointrowsContract := by
  classical
  intro Y N _ _ _ _ _ m e T n d P hm hb hc hsem hlin
  have one (s) (hs : s ∈ Ioo 0 T) :
      ∃ k : N → Lp ℝ 2 (m s), nativeDiscRowTrace (m s) e id T (P s) k ∧
        ∃ K : ℝ, 0 < K ∧ ∀ z, (∀ᵐ x ∂m s, k z x ≤ K) ∧ ‖k z‖ ^ 2 ≤ K := by
    have : IsFiniteMeasure (m s) := hm s hs
    obtain ⟨b, hsb, _, K, _, hK, hbound⟩ := hb s hs
    choose H hH hval using fun f => (hc s hs f).2
    choose! L he h1 hp using hlin s hs
    have hlate : ∀ᶠ t in 𝓝[<] T, t ∈ Ico b T :=
      (eventually_mem_set.mpr (Ioo_mem_nhdsLT hsb.2)).mono fun _ h => ⟨h.1.le, h.2⟩
    have htime : Ico b T ⊆ Ico s T := Ico_subset_Ico_left hsb.1.le
    have hterm (z : N) : ∃ R : (Y →ᵇ ℝ) →ₗ[ℝ] ℝ, nativeHeatFunctional (m s) K R ∧
        ∀ f, R f = H f (e.symm z) := by
      refine native_heat_limit (m s) T (fun _ => K) K tendsto_const_nhds
        (fun t => L t (e.symm z)) ?_ _ ?_
      · filter_upwards [hlate] with t ht
        refine ⟨h1 t (htime ht) _, fun f hf => ⟨hp t (htime ht) _ f hf, ?_⟩⟩
        rw [he t (htime ht)]
        exact (hbound f hf).2 t ht _
      intro f
      apply ((hval f).tendsto_at (e.symm z)).congr'
      filter_upwards [hlate] with t ht
      exact (he t (htime ht) _ f).symm
    choose R hR heval using hterm
    choose k hk using fun z => (native_physical_row (m s) K hK.le (R z) (hR z)).exists
    refine ⟨k, ⟨fun z => ⟨(hk z).1.mono fun _ h => h.1, (hk z).2.1⟩, ?_⟩,
      K, hK, fun z => ⟨(hk z).1.mono fun _ h => h.2, (hk z).2.2.1⟩⟩
    intro f F
    have hF : F = (H f) ∘ e.symm := funext fun z =>
      (peak_integral _ K (R z) (k z) (hk z) f).trans (heval z f)
    rw [hF]
    refine ⟨(hH f).comp e.symm.continuous, fun x => ?_⟩
    rw [Function.comp_apply, e.symm_apply_apply]
    exact (hval f).tendsto_at x
  obtain ⟨k, hk, hfix⟩ := native_disc_marking_rowglue m e id T P e.surjective.denseRange
    hsem (fun s hs => (one s hs).imp fun _ h => h.1)
  refine ⟨k, fun s hs => ⟨(hk s hs).1, (hk s hs).2, ?_⟩, hfix⟩
  obtain ⟨l, hl, hcap⟩ := one s hs
  rwa [← (hk s hs).2 l hl]

end DifferentialGeometry.PDE.RicciFlow
end
