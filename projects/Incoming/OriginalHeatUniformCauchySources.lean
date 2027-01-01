/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeHeatUniformCauchy
import OriginalOpenHeatPairSources

/-! # Uniform Cauchy property on the original open carrier -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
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
local notation "II" => 𝓘(ℝ, E)

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- One sequence on the actual carrier, compared in its moving physical volumes.
The initial trace and interior equation hold on every eventually included open. -/
def nativeHeatUniformCauchyContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (α s c T B : ℝ) (f : M → ℝ), α < s → s < c → c < T →
    nativeVarianceGeometry S α T → Continuous f → 0 ≤ B → (∀ x, |f x| ≤ B) →
    let μ := fun t => riemannianVolumeMeasure II M (S.family.metric t)
    ∃ (W : ℕ → TopologicalSpace.Opens M) (U : ℕ → ℝ → M → ℝ),
      Monotone W ∧ (∀ n, IsCompact (closure (W n : Set M))) ∧
      (∀ C : Set M, IsCompact C → ∀ᶠ n in atTop, C ⊆ (W n : Set M)) ∧
      (∀ n, (∀ x ∈ (W n : Set M), U n s x = f x) ∧
        (∀ x ∉ (W n : Set M), ∀ r, U n r x = 0) ∧
        (∀ r ∈ Ico s c, Measurable (U n r) ∧ ∀ x, |U n r x| ≤ B) ∧
        ∀ V : TopologicalSpace.Opens M, V ≤ W n →
          let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
            (Geometry.isSigmaCompact_of_isOpen II V.isOpen)
          nativeContinuousHeat (solutionOnRestrictOpen S V) s c (fun r y => U n r y)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ t ∈ Ico s c,
        (∫ x, (U n t x - U m t x) ^ 2 ∂μ t) < ε

open private slice_cont from RicciFlow.Geometry.Flow.RicciFlow.NativeHessianAction

private lemma zero_extension_measurable {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] (W : TopologicalSpace.Opens X)
    (v : X → ℝ) (hc : Continuous ((W : Set X).domRestrict v)) (hz : ∀ x ∉ (W : Set X), v x = 0) :
    Measurable v := by
  refine measurable_of_restrict_of_restrict_compl W.isOpen.measurableSet hc.measurable ?_
  rw [show (W : Set X)ᶜ.domRestrict v = (fun _ => 0) from funext fun x => hz x x.property]
  exact measurable_const

/-- All clocks share the same cofinal sequence and the same Cauchy threshold. -/
theorem native_heat_uniform_cauchy {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeHeatUniformCauchyContract S := by
  intro hS α s c T B f hα h hc hg hf hB hb μ
  obtain ⟨hlog, hl, _, K, hk, hK⟩ := hg.2 s c hα h hc
  obtain ⟨_, _, _, _, _, _, hV, _⟩ := hlog.2.2
  have hμ := (hV s (left_mem_Icc.mpr h.le)).1
  have hr : Icc s c ⊆ D.regular := fun _ ht => hg.1 ⟨hα.trans_le ht.1, ht.2.trans_lt hc⟩
  obtain ⟨u, hu, hpair⟩ := native_open_heat_family S hS s c B K f h hr hf hB hb hk hK
  let : LocallyCompactSpace E := (𝓘(ℝ, E)).locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  let L := CompactExhaustion.choice M
  let W : ℕ → TopologicalSpace.Opens M := fun n => ⟨interior (L n), isOpen_interior⟩
  have hw (n : ℕ) : IsCompact (closure (W n : Set M)) :=
    (L.isCompact n).of_isClosed_subset isClosed_closure
      (closure_minimal interior_subset (L.isCompact n).isClosed)
  have hmono : Monotone W := fun _ _ hij => interior_mono (L.subset hij)
  have hcov : (⋃ n, (W n : Set M)) = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro x
    obtain ⟨n, hn⟩ := L.exists_mem x
    exact ⟨n + 1, L.subset_interior_succ n hn⟩
  have hcof (C : Set M) (hC : IsCompact C) : ∀ᶠ n in atTop, C ⊆ (W n : Set M) := by
    obtain ⟨N, hN⟩ := hC.elim_directed_cover (fun m => (W m : Set M))
      (fun m => (W m).isOpen) (by rw [hcov]; exact subset_univ _)
      (Monotone.directed_le (fun i j hij => hmono hij))
    exact eventually_atTop.2 ⟨N, fun _ hn => hN.trans (hmono hn)⟩
  let U := fun n => u (W n)
  have hU (n : ℕ) := hu (W n) (hw n)
  have hm (n : ℕ) (r : ℝ) (hrc : r ∈ Ico s c) : Measurable (U n r) := by
    let : SigmaCompactSpace (W n) := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen II (W n).isOpen)
    have hh := (hU n).2.2.2 (W n) le_rfl
    exact zero_extension_measurable (W n) _ (slice_cont hh.1 hrc)
      (fun x hx => (hU n).2.1 x hx r)
  refine ⟨W, U, hmono, hw, hcof, fun n => ⟨(hU n).1, (hU n).2.1,
    fun r ht => ⟨hm n r ht, (hU n).2.2.1 r ht⟩, (hU n).2.2.2⟩, ?_⟩
  intro ε hε
  obtain ⟨χ, A, ha, hs, hp, hA, he⟩ := native_uniform_heat_test S hS s c K B h
    (Ico_subset_Icc_self.trans hr) hk hK hl hμ ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hcof _ hs)
  refine ⟨N, fun n hn m hm' t ht => he t ht (fun x => U n t x - U m t x)
    ((hm n t ht).sub (hm m t ht)) ?_ ?_⟩
  · intro x
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add ((hU n).2.2.1 t ht x) ((hU m).2.2.1 t ht x))
  rcases ht.1.eq_or_lt with e | e
  · subst t
    have hz (x : M) : χ x * (U n s x - U m s x) ^ 2 = 0 := by
      by_cases hx : x ∈ tsupport (χ : M → ℝ)
      · unfold U
        rw [(hU n).1 x (hN n hn hx), (hU m).1 x (hN m hm' hx), sub_self]
        simp
      rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
    simp only [hz, integral_zero, mul_zero, sub_self, zero_mul, le_refl]
  exact hpair (W n) (W m) (hw n) (hw m) χ A ha hs
    (subset_inter (hN n hn) (hN m hm')) hp hA t ⟨e, ht.2⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_heat_uniform_cauchy))

end DifferentialGeometry.PDE.RicciFlow
end
