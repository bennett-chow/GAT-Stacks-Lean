/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSublevelCost

/-! # Zero trace on the ambient sublevel -/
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

/-- First-order zero trace and interior Laplacian control in the ambient measure.
No second-order convergence of the compactly supported trials is required. -/
def nativeSublevelTrace (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (l : ℝ) (u : M → ℝ) : Prop :=
  let W := nativeStrictSublevel ρ l
  let μ := (riemannianVolumeMeasure 𝓘(ℝ, E) M g).restrict (domain ρ l)
  let T := fun (v : M → ℝ) x => v x ^ 2 + normGradSqFun g v x
  (∀ x ∈ (W : Set M), ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ u x) ∧
    (∀ x ∉ (W : Set M), u x = 0) ∧
    Integrable (T u) μ ∧ Integrable (fun x => laplacian (LeviCivita g) g u x ^ 2) μ ∧
    ∃ v : ℕ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
      (∀ j, HasCompactSupport (v j : M → ℝ) ∧ tsupport (v j : M → ℝ) ⊆ (W : Set M)) ∧
      (∀ j, Integrable (T (fun x => u x - v j x)) μ) ∧
      Tendsto (fun j => ∫ x, T (fun y => u y - v j y) x ∂μ) atTop (𝓝 0)

/-- Start with the minimal energy lift and the actual smooth open representative. -/
def nativeSublevelTraceContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  ∀ (ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (l : ℝ), RegularLevel (E := E) ρ l →
    let W := nativeStrictSublevel ρ l
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) W.isOpen)
    let h := g.restrictOpen W
    let ν := riemannianVolumeMeasure 𝓘(ℝ, E) W h
    ∀ (f : W → ℝ) (a : TensorH1Compl h 0 0), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f →
      f =ᵐ[ν] scalarH1ToL2 h a →
      Integrable (fun x => laplacian (LeviCivita h) h f x ^ 2) ν →
      nativeSublevelTrace g ρ l (nativeSublevelLift W f)

open private spatial_energy from RicciFlow.Geometry.Flow.RicciFlow.NativeForwardPhysicalEnergy
open private scalar_core_rep from RicciFlow.Analysis.Sobolev.ScalarWeakLaplacian

private lemma trace_energy (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (l : ℝ) (hr : RegularLevel (E := E) ρ l) :
    let W := nativeStrictSublevel ρ l
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) W.isOpen)
    let h := g.restrictOpen W
    let ν := riemannianVolumeMeasure 𝓘(ℝ, E) W h
    let μ := (riemannianVolumeMeasure 𝓘(ℝ, E) M g).restrict (domain ρ l)
    ∀ (f : W → ℝ) (a : TensorH1Compl h 0 0), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f →
      f =ᵐ[ν] scalarH1ToL2 h a →
      let F := nativeSublevelLift W f
      let T := fun x => F x ^ 2 + normGradSqFun g F x
      Integrable T μ ∧ (∫ x, T x ∂μ) = ‖a‖ ^ 2 := by
  intro W _σW h ν μ f a hf he F T
  have hj := (native_sublevel_jets g ρ l hr f hf).2.2 (fun _ y e _ _ _ => y ^ 2 + e)
  obtain ⟨_, hi, hv⟩ := spatial_energy h a f hf he
  have hm : MemLp f 2 ν := (Lp.memLp (scalarH1ToL2 h a)).ae_eq he.symm
  have hy := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm
  have hu : (∫ x, f x ^ 2 ∂ν) = ‖scalarH1ToL2 h a‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  refine ⟨hj.2.1.mpr (hy.add hi), hj.2.2.trans ?_⟩
  exact (integral_add hy hi).trans ((congrArg₂ (· + ·) hu hv).trans
    (norm_scalarH1ToL2_sq_add_scalarMinimalEnergy h a))

omit [SigmaCompactSpace M] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
private lemma compact_lift (W : TopologicalSpace.Opens M) (f : W → ℝ)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) (hc : HasCompactSupport f) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (nativeSublevelLift W f) ∧
    HasCompactSupport (nativeSublevelLift W f) ∧
    tsupport (nativeSublevelLift W f) ⊆ (W : Set M) := by
  let K := (Subtype.val : W → M) '' tsupport f
  have hk : IsCompact K := hc.image continuous_subtype_val
  have hs : tsupport (nativeSublevelLift W f) ⊆ K := by
    refine closure_minimal ?_ hk.isClosed
    intro x hx
    change nativeSublevelLift W f x ≠ 0 at hx
    by_cases hw : x ∈ W
    · rw [nativeSublevelLift, dite_eq_left hw] at hx
      exact ⟨⟨x, hw⟩, subset_tsupport f hx, rfl⟩
    exact False.elim (hx (dite_eq_right hw))
  have hi : tsupport (nativeSublevelLift W f) ⊆ (W : Set M) := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := hs hx
    exact y.property
  refine ⟨?_, hk.of_isClosed_subset (isClosed_tsupport _) hs, hi⟩
  intro x
  by_cases hw : x ∈ W
  · apply (contMDiffAt_subtype_iff (U := W) (x := ⟨x, hw⟩)).mp
    have h : (fun y : W => nativeSublevelLift W f y) = f := by
      funext y
      simp only [nativeSublevelLift, dite_eq_left y.property]
    rw [h]
    exact hf _
  exact contMDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp
    (fun h => hw (hi h)))

/-- Approximate in the physical first-order norm, retaining the open Laplacian in L². -/
theorem native_sublevel_trace (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    nativeSublevelTraceContract g := by
  intro ρ l hr W _σW h ν f a hf he hd
  unfold nativeSublevelTrace
  intro _W μ T
  have hj := native_sublevel_jets g ρ l hr f hf
  refine ⟨fun x hx => (hj.1 ⟨x, hx⟩).2, hj.2.1, (trace_energy g ρ l hr f a hf he).1,
    (hj.2.2 (fun _ _ _ _ _ z => z ^ 2)).2.1.mpr hd, ?_⟩
  obtain ⟨b, hb, ha⟩ := mem_closure_iff_seq_limit.mp (dense_scalar_lifts_tensorH1Compl h a)
  choose v hv hc hv' using hb
  let p : ℕ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := fun n =>
    ⟨nativeSublevelLift W (v n), (compact_lift W _ (hv n) (hc n)).1⟩
  refine ⟨p, fun n => (compact_lift W _ (hv n) (hc n)).2, ?_⟩
  let e := fun n x => nativeSublevelLift W f x - p n x
  have herr (n : ℕ) : Integrable (T (e n)) μ ∧
      (∫ x, T (e n) x ∂μ) = ‖a - b n‖ ^ 2 := by
    have hvn : v n =ᵐ[ν] scalarH1ToL2 h (b n) := by
      rw [hv' n]
      exact scalar_core_rep h _ (hv n) (hc n)
    have hrn : (fun x => f x - v n x) =ᵐ[ν] scalarH1ToL2 h (a - b n) := by
      rw [map_sub]
      exact (he.sub hvn).trans (Lp.coeFn_sub _ _).symm
    have hu : e n = nativeSublevelLift W (fun x => f x - v n x) := by
      funext x
      by_cases hx : x ∈ W <;> simp [e, p, nativeSublevelLift, hx]
    rw [hu]
    exact trace_energy g ρ l hr _ _ (hf.sub (hv n)) hrn
  refine ⟨fun n => (herr n).1, ?_⟩
  have ht : Tendsto (fun n => ‖a - b n‖ ^ 2) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      using ((tendsto_const_nhds (x := a)).sub ha).norm.pow 2
  exact ht.congr' (Eventually.of_forall fun n => (herr n).2.symm)

end DifferentialGeometry.PDE.RicciFlow
end
