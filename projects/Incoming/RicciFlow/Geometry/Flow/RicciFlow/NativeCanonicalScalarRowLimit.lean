/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeLocalScalarRowLimit
import RicciFlow.Analysis.Sobolev.ScalarWeakEvolutionLocalDual

/-! # Canonical local limits of native killed scalar rows -/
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

/-- One local scalar limit works for every original proper-domain exhaustion and
all actual native evolution choices with the same original row data. -/
def nativeCanonicalScalarRowLimitContract
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T) (A : TopologicalSpace.Opens M)
    [SigmaCompactSpace A] : Prop :=
  let q := S.family.metric c
  let μA := riemannianVolumeMeasure I A (q.restrictOpen A)
  let R := (exists_unique_scalar_open_L2_restriction q A).choose
  ∃ w : Icc (0 : ℝ) T → Lp ℝ 2 μA,
    (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂μA,
      0 ≤ w t x ∧ w t x ≤ k (c - t) (x : M)) ∧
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
      Tendsto (fun n => v n t) atTop (𝓝 (w t)) ∧
      (∀ᵐ x ∂μA, Tendsto (fun n => v n t x) atTop (𝓝 (w t x))) ∧
      (∀ n, ∀ᵐ x ∂μA, 0 ≤ v n t x ∧ v n t x ≤ w t x)


private lemma proper_exhaustions_cofinal {Y : Type*} [TopologicalSpace Y]
    (U V : ℕ → TopologicalSpace.Opens Y)
    (hU : ∀ n, IsCompact (closure (U n : Set Y)))
    (hV : Monotone V) (hcover : (⋃ n, (V n : Set Y)) = univ) :
    ∀ n, ∃ m, U n ≤ V m := by
  intro n
  obtain ⟨m, hm⟩ := (hU n).elim_directed_cover (fun m => (V m : Set Y))
    (fun m => (V m).isOpen) (by rw [hcover]; exact subset_univ _)
    (Monotone.directed_le (fun i j hij => hV hij))
  exact ⟨m, subset_closure.trans hm⟩

open private actual_row_restriction from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCoherentRowFamily in
open private extended_backward_order restriction_order from
  RicciFlow.Geometry.Flow.RicciFlow.NativeLocalScalarRowLimit in
private lemma local_limit_comparison
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : M → ℝ) (hk : ∀ x, 0 ≤ k x)
    {c T : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular)
    (U V : ℕ → TopologicalSpace.Opens M)
    [∀ n, SigmaCompactSpace (U n)] [∀ n, SigmaCompactSpace (V n)]
    (hcofinal : ∀ n, ∃ m, U n ≤ V m)
    (FU : ∀ n, NativeSlabEvolution (c := c) (solutionOnRestrictOpen S (U n)) hT)
    (FV : ∀ n, NativeSlabEvolution (c := c) (solutionOnRestrictOpen S (V n)) hT)
    (bU : ∀ n, Lp ℝ 2 (riemannianVolumeMeasure I (U n)
      ((S.family.metric c).restrictOpen (U n))))
    (bV : ∀ n, Lp ℝ 2 (riemannianVolumeMeasure I (V n)
      ((S.family.metric c).restrictOpen (V n))))
    (hbU : ∀ n, bU n =ᵐ[riemannianVolumeMeasure I (U n)
      ((S.family.metric c).restrictOpen (U n))] (fun x : U n => k (x : M)))
    (hbV : ∀ n, bV n =ᵐ[riemannianVolumeMeasure I (V n)
      ((S.family.metric c).restrictOpen (V n))] (fun x : V n => k (x : M)))
    (A : TopologicalSpace.Opens M) [SigmaCompactSpace A] :
    let q := S.family.metric c
    let μA := riemannianVolumeMeasure I A (q.restrictOpen A)
    let R := (exists_unique_scalar_open_L2_restriction q A).choose
    let us := fun (n : ℕ) (t : Icc (0 : ℝ) T) =>
      R (scalarOpenL2Isometry q (U n) ((FU n).scalarL2 (bU n) t))
    let vs := fun (n : ℕ) (t : Icc (0 : ℝ) T) =>
      R (scalarOpenL2Isometry q (V n) ((FV n).scalarL2 (bV n) t))
    ∀ (u v : Lp ℝ 2 μA) (t : Icc (0 : ℝ) T),
      (∀ᵐ x ∂μA, Tendsto (fun n => us n t x) atTop (𝓝 (u x))) →
      (∀ m, ∀ᵐ x ∂μA, vs m t x ≤ v x) → ∀ᵐ x ∂μA, u x ≤ v x := by
  intro q μA R us vs u v t hu hv
  have hn (n : ℕ) : ∀ᵐ x ∂μA, us n t x ≤ v x := by
    obtain ⟨m, hnm⟩ := hcofinal n
    have hpos : ∀ᵐ x ∂riemannianVolumeMeasure I (V m) (q.restrictOpen (V m)),
        0 ≤ bV m x := by
      filter_upwards [hbV m] with x hx
      rw [hx]
      exact hk x
    have hc := actual_row_restriction q k hnm (bV m) (bU n) (hbV m) (hbU n)
    have he := extended_backward_order S hS hT hKD hnm (FV m) (FU n)
      (bV m) (bU n) hc hpos t
    filter_upwards [restriction_order q A _ _ he, hv m] with x h1 h2
    exact h1.trans h2
  filter_upwards [hu, ae_all_iff.mpr hn] with x hx hy
  exact le_of_tendsto' hx hy

/-- Produce a local killed scalar limit before every exhaustion and native solver choice. -/
theorem exists_native_canonical_scalar_row_limit
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun s => k s x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {c T : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular)
    (A : TopologicalSpace.Opens M) [SigmaCompactSpace A]
    (hA : IsCompact (closure (A : Set M))) :
    nativeCanonicalScalarRowLimitContract (c := c) S k hT A := by
  classical
  unfold nativeCanonicalScalarRowLimitContract
  intro q μA R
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
  obtain ⟨w, hw⟩ := exists_native_local_scalar_row_limit S hS k hk hpos hheat hT hKD
    U hU hmU FU bU hbU A hA
  refine ⟨w, fun t => (hw t).2.2.1, ?_⟩
  intro V hV hmV hcV _σV FV bV hbV vs t
  obtain ⟨z, hz⟩ := exists_native_local_scalar_row_limit S hS k hk hpos hheat hT hKD
    V hV hmV FV bV hbV A hA
  have hkc (x : M) : 0 ≤ k c x :=
    (hpos c (hKD ⟨sub_le_self c hT.le, le_rfl⟩) x).le
  have hle := local_limit_comparison S hS (k c) hkc hT hKD U V
    (proper_exhaustions_cofinal U V hU hmV hcV) FU FV bU bV hbU hbV A
    (w t) (z t) t (hw t).2.1 (fun m => ((hz t).2.2.2.1 m).mono fun _ hx => hx.2)
  have hge := local_limit_comparison S hS (k c) hkc hT hKD V U
    (proper_exhaustions_cofinal V U hV hmU hcU) FV FU bV bU hbV hbU A
    (z t) (w t) t (hz t).2.1 (fun m => ((hw t).2.2.2.1 m).mono fun _ hx => hx.2)
  have he : z t = w t := by
    apply Lp.ext
    filter_upwards [hle, hge] with x h1 h2
    exact le_antisymm h2 h1
  exact ⟨he ▸ (hz t).1, he ▸ (hz t).2.1, he ▸ (hz t).2.2.2.1⟩

end DifferentialGeometry.PDE.RicciFlow
end
