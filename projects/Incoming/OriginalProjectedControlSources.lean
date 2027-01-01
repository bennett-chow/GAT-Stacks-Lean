/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeProjectedControl
import OriginalWeightedPairingLimitSources

/-! # The two mixed slice estimates on the physical open sets -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The approximating contractions and energies are taken on the open
sets and only then extended by zero. The auxiliary test index is local
to the slice and uses the same limiting density in both cases. -/
def nativeGeometricWeightedSliceContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  IsKahler g → ∀ (O Ω : ℕ → Set M) (u : ℕ → M → ℝ)
      (v k : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (K : ℕ → M → ℝ) (B : ℝ),
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
    (∀ j, IsOpen (O j) ∧ IsCompact (Ω j) ∧ O j ⊆ Ω j ∧ Ω j ⊆ O (j + 1)) →
    (∀ᵐ x ∂μ, ∀ᶠ j in atTop, x ∈ Ω j) →
    (∀ j, ∀ x ∈ O j, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (u j) x) →
    nativeScalarTestLimit g O u v →
    (∀ j, AEStronglyMeasurable (K j) μ ∧ (∀ᵐ x ∂μ, |K j x| ≤ B)) →
    (∀ᵐ x ∂μ, |k x| ≤ B) → TendstoInMeasure μ K atTop k →
    let L := laplacian (LeviCivita g) g
    let R := fun z x => 2 * tensorPair g (ricciBilinear g) (hessFun g z) x
    let H := fun z => tensorSq g (hermitianHessian g z)
    let A := fun j => (O j).indicator (H (u j))
    nativeWeightedSlice μ B (fun _ => (Module.finrank ℝ E : ℝ)) A (H v)
      (fun j => (O j).indicator (L (u j))) (L v) K k ∧
    nativeWeightedSlice μ B (fun x => 4 * tensorSq g (ricciBilinear g) x) A (H v)
      (fun j => (O j).indicator (R (u j))) (R v) K k

/-- Choose compact cutoffs once for both contractions. Multiplying by
the limiting density preserves their supports and the density cap. -/
theorem native_geometric_weighted_slice (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    nativeGeometricWeightedSliceContract g := by
  intro hg O Ω u v k K B μ hs hΩ hu hv hk hb ht L R H A
  have he (n : ℕ) := DifferentialGeometry.Topology.exists_contMDiff_cutoff_of_isCompact
    (I := 𝓘(ℝ, E)) (hs n).2.1 (hs (n + 1)).1 (hs n).2.2.2
  choose χ hχ hc hz hp ho using he
  let P : ℕ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯ :=
    fun n => ⟨fun x => χ n x * k x, (hχ n).mul k.contMDiff⟩
  have hm : Monotone O := monotone_nat_of_le_succ fun j =>
    (hs j).2.2.1.trans (hs j).2.2.2
  have hsp (n) : ∀ᶠ j in atTop, tsupport (P n : M → ℝ) ⊆ O j := by
    have h : tsupport (P n : M → ℝ) ⊆ tsupport (χ n) :=
      tsupport_mul_subset_left (g := (k : M → ℝ))
    filter_upwards [eventually_ge_atTop (n + 1)] with j hj
    exact h.trans ((hz n).trans (hm hj))
  have hP (n) := native_mixed_test_limit g hg O u v (fun j => (hs j).1) hu hv (P n)
    (show HasCompactSupport (P n) from (hc n).mul_right (f' := (k : M → ℝ))) (hsp n)
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => P n x) atTop (𝓝 (k x)) := by
    filter_upwards [hΩ] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hx] with n hn
    have h1 : χ n x = 1 := ((eventually_nhdsSet_iff_forall.mp (ho n)) x hn).self_of_nhds
    change k x = χ n x * k x
    rw [h1, one_mul]
  have hcap (n) : ∀ᵐ x ∂μ, |P n x| ≤ B := by
    filter_upwards [hb] with x hx
    change |χ n x * k x| ≤ B
    rw [abs_mul, abs_of_nonneg (hp n x).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hp n x).2).trans hx
  have aux (G : (M → ℝ) → M → ℝ) (C : M → ℝ)
      (h₁ : ∀ j, ContinuousOn (G (u j)) (O j) ∧
        ∀ x ∈ O j, G (u j) x ^ 2 ≤ C x * H (u j) x)
      (h₂ : ContinuousOn (G v) univ ∧ ∀ x, G v x ^ 2 ≤ C x * H v x)
      (h₃ : ∀ n, Tendsto (fun j => ∫ x, P n x * G (u j) x ∂μ) atTop
        (𝓝 (∫ x, P n x * G v x ∂μ))) :
      nativeWeightedSlice μ B C A (H v) (fun j => (O j).indicator (G (u j))) (G v) K k := by
    refine ⟨fun j => ?_, (continuousOn_univ.mp h₂.1).aestronglyMeasurable,
      ae_of_all _ h₂.2, hk, k.contMDiff.continuous.aestronglyMeasurable, hb, ht,
      fun n => (P n : M → ℝ),
      fun n => ⟨(P n).contMDiff.continuous.aestronglyMeasurable, hcap n⟩, hlim, ?_⟩
    · have hme := (hs j).1.measurableSet
      refine ⟨(aestronglyMeasurable_indicator_iff hme).mpr
        ((h₁ j).1.aestronglyMeasurable hme), ae_of_all _ fun x => ?_⟩
      by_cases hx : x ∈ O j
      · simpa only [A, indicator_of_mem hx] using (h₁ j).2 x hx
      simp [A, indicator_of_notMem hx]
    intro n
    refine (h₃ n).congr' ?_
    filter_upwards [hsp n] with j hj
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    change P n x * G (u j) x = P n x * (O j).indicator (G (u j)) x
    by_cases hx : x ∈ O j
    · rw [indicator_of_mem hx]
    have h0 : P n x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hj h)
    rw [h0, zero_mul, zero_mul]
  have hj (j) := native_projected_control g hg (O j) (hs j).1 (u j) (hu j)
  have hf := native_projected_control g hg univ isOpen_univ v (fun x _ => v.contMDiff x)
  exact ⟨aux L _ (fun j => ⟨(hj j).1, fun x hx => ((hj j).2.2 x hx).1⟩)
    ⟨hf.1, fun x => (hf.2.2 x (mem_univ _)).1⟩ (fun n => (hP n).1),
    aux R _ (fun j => ⟨(hj j).2.1, fun x hx => ((hj j).2.2 x hx).2⟩)
      ⟨hf.2.1, fun x => (hf.2.2 x (mem_univ _)).2⟩ (fun n => (hP n).2)⟩

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_geometric_weighted_slice))

end DifferentialGeometry.PDE.RicciFlow
end
