/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalScalarRowLimit

/-! # Compatible local limits of native killed scalar rows -/
noncomputable section
open DifferentialGeometry.Geometry.Operator
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- A coherent local L2 scalar row on all original proper observation opens,
with universal exhaustion convergence and canonical restriction compatibility. -/
def nativeCompatibleScalarRowLimitContract
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T) : Prop :=
  let q := S.family.metric c
  let O := {A : TopologicalSpace.Opens M // IsCompact (closure (A : Set M))}
  let : ∀ A : O, SigmaCompactSpace A.val := fun A => isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I A.val.isOpen)
  ∃ w : ∀ A : O, Icc (0 : ℝ) T → Lp ℝ 2
      (riemannianVolumeMeasure I A.val (q.restrictOpen A.val)),
    (∀ A : O,
      let μA := riemannianVolumeMeasure I A.val (q.restrictOpen A.val)
      let R := (exists_unique_scalar_open_L2_restriction q A.val).choose
      (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂μA,
        0 ≤ w A t x ∧ w A t x ≤ k (c - t) (x : M)) ∧
      ∀ (U : ℕ → TopologicalSpace.Opens M)
        (_hU : ∀ n, IsCompact (closure (U n : Set M)))
        (_hmono : Monotone U) (_hcover : (⋃ n, (U n : Set M)) = univ),
      let : ∀ n, SigmaCompactSpace (U n) := fun n => isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I (U n).isOpen)
      ∀ (F : ∀ n, NativeSlabEvolution (c := c) (solutionOnRestrictOpen S (U n)) hT)
        (b : ∀ n, Lp ℝ 2 (riemannianVolumeMeasure I (U n) (q.restrictOpen (U n))))
        (_hb : ∀ n, b n =ᵐ[riemannianVolumeMeasure I (U n) (q.restrictOpen (U n))]
          (fun x : U n => k c (x : M))),
      let v := fun (n : ℕ) (t : Icc (0 : ℝ) T) =>
        R (scalarOpenL2Isometry q (U n) ((F n).scalarL2 (b n) t))
      ∀ t : Icc (0 : ℝ) T,
        Tendsto (fun n => v n t) atTop (𝓝 (w A t)) ∧
        (∀ᵐ x ∂μA, Tendsto (fun n => v n t x) atTop (𝓝 (w A t x))) ∧
        (∀ n, ∀ᵐ x ∂μA, 0 ≤ v n t x ∧ v n t x ≤ w A t x)) ∧
    (∀ (A B : O) (hAB : A.val ≤ B.val),
      let W := nestedOpen (U := B.val) (V := A.val)
      let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
      let Js := (exists_unique_native_nested_scalar_transport q hAB).2.2.2.choose
      let R := (exists_unique_scalar_open_L2_restriction (q.restrictOpen B.val) W).choose
      ∀ t : Icc (0 : ℝ) T, Js (R (w B t)) = w A t)

/-- Construct compatible local killed scalar rows on all original proper observation opens. -/
theorem exists_native_compatible_scalar_row_limit
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun s => k s x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {c T : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular) :
    nativeCompatibleScalarRowLimitContract (c := c) S k hT := by
  classical
  unfold nativeCompatibleScalarRowLimitContract
  intro q O _σO
  let w := fun A : O =>
    (exists_native_canonical_scalar_row_limit S hS k hk hpos hheat hT hKD A.val A.property).choose
  have hw (A : O) :=
    (exists_native_canonical_scalar_row_limit S hS k hk hpos hheat hT hKD A.val
      A.property).choose_spec
  refine ⟨w, hw, ?_⟩
  intro A B hAB W _σW Js R t
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let K := CompactExhaustion.choice M
  let U : ℕ → TopologicalSpace.Opens M := fun n => ⟨interior (K n), isOpen_interior⟩
  have hU (n : ℕ) : IsCompact (closure (U n : Set M)) :=
    (K.isCompact n).of_isClosed_subset isClosed_closure
      (closure_minimal interior_subset (K.isCompact n).isClosed)
  have hmU : Monotone U := fun _ _ h => interior_mono (K.subset h)
  have hcU : (⋃ n, (U n : Set M)) = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro x
    obtain ⟨n, hn⟩ := K.exists_mem x
    exact ⟨n + 1, K.subset_interior_succ n hn⟩
  let : ∀ n, SigmaCompactSpace (U n) := fun n => isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I (U n).isOpen)
  obtain ⟨F0, b0, hb0, _hcmp⟩ := exists_native_coherent_row_family S hS k hk hpos hheat hT hKD
  let FU := fun n => F0 ⟨U n, hU n⟩
  let bU := fun n => b0 ⟨U n, hU n⟩
  have hbU (n) : bU n =ᵐ[riemannianVolumeMeasure I (U n) (q.restrictOpen (U n))]
      (fun x : U n => k c (x : M)) := (hb0 ⟨U n, hU n⟩).1
  have hA := ((hw A).2 U hU hmU hcU FU bU hbU t).1
  have hB := ((hw B).2 U hU hmU hcU FU bU hbU t).1
  have hlim := (Js.continuous.comp R.continuous).continuousAt.tendsto.comp hB
  have he (n : ℕ) := (native_nested_source_order q hAB).1
    (scalarOpenL2Isometry q (U n) ((FU n).scalarL2 (bU n) t))
  exact tendsto_nhds_unique (hlim.congr' (Eventually.of_forall he)) hA

end DifferentialGeometry.PDE.RicciFlow
end
