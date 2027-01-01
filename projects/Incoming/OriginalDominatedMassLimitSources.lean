/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDominatedMassLimit
import OriginalLiftedCutTestSources

/-! # Convergence of the actual reverse lifts on the divisor complement -/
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

/-- Choose the row and its terminal datum before the sequence of
domains. Any evolutions on these domains work for all earlier times. -/
def nativeOpenReverseLimitContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (a c b K B : ℝ) (ha : a < c), c < b → Ico a b ⊆ D.regular →
    let T := c - a
    let hT := sub_pos.mpr ha
    let g := S.family.metric
    let μ := fun r => riemannianVolumeMeasure II M (g r)
    let m := fun t => μ (a + t)
    let pt := projIcc 0 T hT.le
    0 ≤ K → 0 ≤ B → (∀ r ∈ Ioo a b, ∀ x, -K ≤ metricScalarAt (g r) x) →
    slabLogLaplacian S a T → IsFiniteMeasure (μ a) →
    ∀ (U : TopologicalSpace.Opens M) (k : ∀ r, Lp ℝ 2 (μ r)) (f : ℝ → M → ℝ),
      nativeOpenLogSlab S U c T → (∀ᵐ x ∂μ c, x ∈ (U : Set M)) →
      (∀ r ∈ Icc a c, Integrable (k r : M → ℝ) (μ r) ∧ (∫ x, k r x ∂μ r) = 1 ∧
        (∀ᵐ x ∂μ r, 0 ≤ k r x ∧ k r x ≤ B) ∧ f r =ᵐ[μ r] k r) →
      (∀ r ∈ Ico a c, ∀ h : M →ᵇ ℝ, ‖h‖ ≤ 1 →
        ∃ V, nativeContinuousHeat S r b V ∧ V r = h ∧ (∀ u ∈ Icc r c, ∀ x, |V u x| ≤ 1) ∧
          (∫ x, k r x * h x ∂μ r) = ∫ x, V c x * k c x ∂μ c) →
      ∀ O : ℕ → TopologicalSpace.Opens M, (∀ j, IsCompact (closure (O j : Set M))) →
        (∀ C : Set M, IsCompact C → C ⊆ (U : Set M) → ∀ᶠ j in atTop, C ⊆ (O j : Set M)) →
        let _σ (j : ℕ) : SigmaCompactSpace (O j) := isSigmaCompact_iff_sigmaCompactSpace.mp
          (Geometry.isSigmaCompact_of_isOpen II (O j).isOpen)
        let SW := fun j => solutionOnRestrictOpen S (O j)
        let R := fun j => (exists_unique_scalar_open_L2_restriction (g c) (O j)).choose
        ∀ F : ∀ j, NativeSlabEvolution (c := c) (SW j) hT,
          let Z := fun j t => nativeSublevelLift (O j) ((F j).scalarL2 (R j (k c)) (pt (T - t)))
          (∀ j t, ∀ x ∉ (O j : Set M), Z j t x = 0) ∧
          (∀ t ∈ Ico 0 T,
            (∀ j, AEStronglyMeasurable (Z j t) (m t) ∧ (∀ᵐ x ∂m t, |Z j t x| ≤ B)) ∧
            (∀ᵐ x ∂m t, |f (a + t) x| ≤ B) ∧
            TendstoInMeasure (m t) (fun j => Z j t) atTop (f (a + t))) ∧
          ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Ico 0 T,
            (∫ x, |Z j t x - k (a + t) x| ∂m t) < ε ∧
            (∫ x, (Z j t x - k (a + t) x) ^ 2 ∂m t) ≤ B * ε

/-- Comparison and the cutoff use the identical terminal restriction.
The compact support is chosen before the observation clock. -/
theorem native_open_reverse_limit {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeOpenReverseLimitContract S := by
  intro hS a c b K B ha hc hr T hT g μ m pt hK hB hsc hl hμ U k f hu hfull hk hrow
    O hO hco _σ SW R F Z
  have hreg : Icc (c - T) c ⊆ D.regular := by
    rw [show c - T = a from sub_sub_cancel _ _]
    exact fun r h => hr ⟨h.1, h.2.trans_lt hc⟩
  have time (t : ℝ) (ht : t ∈ Ico 0 T) : a + t ∈ Ico a c :=
    ⟨le_add_of_nonneg_right ht.1, by unfold T at ht; linarith [ht.2]⟩
  have hend := hk c (right_mem_Icc.mpr ha.le)
  have order (t : ℝ) (ht : t ∈ Ico 0 T) (j : ℕ) :
      Integrable (Z j t) (m t) ∧ ∀ᵐ x ∂m t, 0 ≤ Z j t x ∧ Z j t x ≤ k (a + t) x := by
    have h := time t ht
    let τ : Icc (0 : ℝ) T := ⟨c - (a + t), sub_nonneg.mpr h.2.le, sub_le_sub_left h.1 c⟩
    have hτ : pt (T - t) = τ := by
      have hmem : T - t ∈ Icc 0 T := ⟨sub_nonneg.mpr ht.2.le, sub_le_self _ ht.1⟩
      rw [show pt (T - t) = ⟨T - t, hmem⟩ from projIcc_of_mem _ hmem]
      exact Subtype.ext (show c - a - t = c - (a + t) by ring)
    have ho := (native_conjugate_order S hS a c b K ha hc hr hK hsc hl hμ (O j) (hO j)
      (F j) (k c) (a + t) h (k (a + t)) (hend.2.2.1.mono fun _ hx => hx.1)
      (hrow (a + t) h)).1
    let v := (F j).scalarL2 (R j (k c)) τ
    let l := scalarOpenL2Isometry (g c) (O j) v
    have hlift : (l : M → ℝ) =ᵐ[m t] Z j t := by
      unfold Z
      rw [hτ]
      exact (native_lifted_cut_test (g (a + t)) (O j)).1 (g c) v
    have hz : ∀ᵐ x ∂m t, 0 ≤ Z j t x ∧ Z j t x ≤ k (a + t) x := by
      filter_upwards [hlift, ho] with x hx hx'
      rwa [← hx]
    refine ⟨(hk _ (Ico_subset_Icc_self h)).1.mono'
      ((Lp.stronglyMeasurable l).aestronglyMeasurable.congr hlift) ?_, hz⟩
    filter_upwards [hz] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2
  have cap (j t) (ht : t ∈ Ico 0 T) :
      Integrable (Z j t) (m t) ∧ (∀ᵐ x ∂m t, 0 ≤ Z j t x ∧ Z j t x ≤ B) := by
    refine ⟨(order t ht j).1, ?_⟩
    filter_upwards [(order t ht j).2, (hk _ (Ico_subset_Icc_self (time t ht))).2.2.1]
      with x hx hx'
    exact ⟨hx.1, hx.2.trans hx'.2⟩
  have mass (ε : ℝ) (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ t ∈ Ico 0 T,
      1 - ε < ∫ x, Z j t x ∂m t := by
    obtain ⟨C, hC, hi, hcapture⟩ := native_open_reverse_capture S hS c T hT hreg U (k c)
      B hu hfull hend.1 hend.2.1 hB ε hε
    filter_upwards [hco C hC hi] with j hj
    have hh := hcapture (O j) hj (F j)
    dsimp only at hh
    rw [show c - T = a from sub_sub_cancel _ _] at hh
    exact hh (cap j)
  have limits (t) (ht : t ∈ Ico 0 T) :=
    native_dominated_mass_limit (m t) B (fun j => Z j t) (k (a + t))
      (hk _ (Ico_subset_Icc_self (time t ht))).1
      (hk _ (Ico_subset_Icc_self (time t ht))).2.1
      ((hk _ (Ico_subset_Icc_self (time t ht))).2.2.1.mono fun _ hx => hx.2)
      (order t ht)
  refine ⟨fun _ _ _ hx => dite_eq_right hx, ?_, ?_⟩
  · intro t ht
    obtain ⟨_, _, hp, he⟩ := hk _ (Ico_subset_Icc_self (time t ht))
    refine ⟨fun j => ⟨(cap j t ht).1.1, ?_⟩, ?_, (limits t ht).2
      (fun ε hε => (mass ε hε).mono fun _ h => h t ht) _ he⟩
    · filter_upwards [(cap j t ht).2] with x hx
      rw [abs_of_nonneg hx.1]
      exact hx.2
    filter_upwards [hp, he] with x hx hx'
    rw [hx', abs_of_nonneg hx.1]
    exact hx.2
  intro ε hε
  filter_upwards [mass ε hε] with j hj
  intro t ht
  have he : 1 - (∫ x, Z j t x ∂m t) < ε := by linarith only [hj t ht]
  obtain ⟨h₁, _, h₂⟩ := (limits t ht).1 j
  exact ⟨h₁.trans_lt he, h₂.trans (mul_le_mul_of_nonneg_left he.le hB)⟩

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_open_reverse_limit))

end DifferentialGeometry.PDE.RicciFlow
end
