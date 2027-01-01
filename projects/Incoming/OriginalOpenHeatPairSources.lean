/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeOpenHeatPair
import OriginalDirichletHeatTraceSources

/-! # One consistent choice of local heat paths and their pair costs -/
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

/-- All domains are chosen before any pair or test is specified.
The equation on any smaller open set uses the ambient restricted metric. -/
def nativeOpenHeatFamilyContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (s c B K : ℝ) (f : M → ℝ), s < c → Icc s c ⊆ D.regular →
    Continuous f → 0 ≤ B → (∀ x, |f x| ≤ B) → 0 ≤ K →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure II M (g t)
    (∀ r ∈ Ioo s c, ∀ x, -K ≤ metricScalarAt (g r) x) →
    ∃ U : TopologicalSpace.Opens M → ℝ → M → ℝ,
      (∀ W : TopologicalSpace.Opens M, IsCompact (closure (W : Set M)) →
        (∀ x ∈ (W : Set M), U W s x = f x) ∧
        (∀ x ∉ (W : Set M), ∀ r, U W r x = 0) ∧
        (∀ r ∈ Ico s c, ∀ x, |U W r x| ≤ B) ∧
        ∀ V : TopologicalSpace.Opens M, V ≤ W →
          let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
            (Geometry.isSigmaCompact_of_isOpen II V.isOpen)
          nativeContinuousHeat (solutionOnRestrictOpen S V) s c (fun r y => U W r y)) ∧
      ∀ W Z : TopologicalSpace.Opens M,
        IsCompact (closure (W : Set M)) → IsCompact (closure (Z : Set M)) →
        ∀ (χ : C^∞⟮II, M; ℝ⟯) (A : ℝ), 0 ≤ A → HasCompactSupport χ →
        tsupport (χ : M → ℝ) ⊆ (W : Set M) ∩ (Z : Set M) → (∀ x, χ x ∈ Icc 0 1) →
        (∀ r ∈ Ioo s c, (∫ x, |ΔG (g r) χ x| ∂μ r) ≤ A) →
        ∀ t ∈ Ioo s c, Real.exp (-K * (t - s)) *
          (∫ x, χ x * (U W t x - U Z t x) ^ 2 ∂μ t) ≤ (t - s) * ((2 * B) ^ 2 * A)

open DifferentialGeometry.Integral.DivergenceTheorem
open private local_cost from OriginalKilledCutCostSources

omit [SigmaCompactSpace M] in
private lemma pair_laplacian (g : SmoothRiemannianMetric II M)
    {V W : TopologicalSpace.Opens M} (h : V ≤ W) (u : C^∞⟮II, W; ℝ⟯) (x : V) :
    let i : V → W := TopologicalSpace.Opens.inclusion h
    let v : C^∞⟮II, V; ℝ⟯ := ⟨fun y => u (i y), u.contMDiff.comp (contMDiff_inclusion h)⟩
    ΔG (g.restrictOpen V) v x = ΔG (g.restrictOpen W) u (i x) := by
  intro i v
  let H := nativeSublevelLift W u
  have e : (fun y : W => H y) = ⇑u := by
    funext y
    simp only [H, nativeSublevelLift, dite_eq_left y.property]
  have hc : ContMDiffAt II 𝓘(ℝ) ∞ H (i x : M) := by
    apply (contMDiffAt_subtype_iff (U := W) (x := i x)).mp
    rw [e]
    exact u.contMDiff (i x)
  have h₁ := laplacian_restrictOpen_of_contMDiffAt g V (f := H) (x := x) (hc.of_le (by simp))
  have h₂ := laplacian_restrictOpen_of_contMDiffAt g W (x := i x) (hc.of_le (by simp))
  rw [show (fun z : V => H z) = ⇑v from funext fun z => congrFun e (i z)] at h₁
  rw [e] at h₂
  exact (laplacian_levi_eq (g.restrictOpen V) v.contMDiff x).symm.trans
    (h₁.trans (h₂.symm.trans (laplacian_levi_eq (g.restrictOpen W) u.contMDiff (i x))))

omit [SigmaCompactSpace M] in
private lemma restrict_pair_heat {D : RealTimeInterval} (S : SolutionOn (I := II) (M := M) D)
    {s c : ℝ} {V W : TopologicalSpace.Opens M} [SigmaCompactSpace V] [SigmaCompactSpace W]
    (h : V ≤ W) {w : ℝ → W → ℝ} (hw : nativeContinuousHeat (solutionOnRestrictOpen S W) s c w) :
    nativeContinuousHeat (solutionOnRestrictOpen S V) s c
      (fun r x => nativeSublevelLift W (w r) x) := by
  let i : V → W := TopologicalSpace.Opens.inclusion h
  have hi : ContMDiff II II ∞ i := contMDiff_inclusion h
  have he (r : ℝ) (x : V) : nativeSublevelLift W (w r) (x : M) = w r (i x) := by
    simp only [nativeSublevelLift, dite_eq_left (show (x : M) ∈ W from h x.property)]
    rfl
  rw [show (fun r (x : V) => nativeSublevelLift W (w r) x) = (fun r x => w r (i x))
    from funext fun r => funext (he r)]
  have hm : ContMDiff (𝓘(ℝ, ℝ).prod II) (𝓘(ℝ, ℝ).prod II) ∞
      (fun p : ℝ × V => (p.1, i p.2)) :=
    contMDiff_fst.prodMk (hi.comp contMDiff_snd)
  obtain ⟨u, hu, hue⟩ := hw.2.1
  let v (r : ℝ) : C^∞⟮II, V; ℝ⟯ := ⟨fun x => u r (i x), (u r).contMDiff.comp hi⟩
  refine ⟨hw.1.comp hm.continuous.continuousOn (fun _ a => ⟨a.1, mem_univ _⟩),
    ⟨v, ⟨hu.1.comp hm.contMDiffOn (fun _ a => ⟨a.1, mem_univ _⟩), ?_⟩,
      fun r hr x => hue r hr (i x)⟩, ?_⟩
  · intro r hr x
    have hl : ΔG ((S.family.metric r).restrictOpen V) (v r) x =
        ΔG ((S.family.metric r).restrictOpen W) (u r) (i x) :=
      pair_laplacian (S.family.metric r) h (u r) x
    change HasDerivAt (fun t => v t x) (ΔG ((S.family.metric r).restrictOpen V) (v r) x) r
    rw [hl]
    exact hu.2 r hr (i x)
  intro b hb
  obtain ⟨C, hC⟩ := hw.2.2 b hb
  exact ⟨C, fun r hr x => hC r hr (i x)⟩

/-- The same local bounded heat family works for every pair and every test. -/
theorem native_open_heat_family {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeOpenHeatFamilyContract S := by
  intro hS s c B K f h hr hf hB hb hk g μ hK
  have hpath : ∀ W : TopologicalSpace.Opens M, IsCompact (closure (W : Set M)) →
      ∃ v : ℝ → M → ℝ, (∀ x ∈ (W : Set M), v s x = f x) ∧
        (∀ x ∉ (W : Set M), ∀ r, v r x = 0) ∧
        (∀ r ∈ Ico s c, ∀ x, |v r x| ≤ B) ∧
        ∀ V : TopologicalSpace.Opens M, V ≤ W →
          let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
            (Geometry.isSigmaCompact_of_isOpen II V.isOpen)
          nativeContinuousHeat (solutionOnRestrictOpen S V) s c (fun r y => v r y) := by
    intro W hW
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen II W.isOpen)
    obtain ⟨w, hw, he, hwB, _⟩ := native_dirichlet_heat_trace S hS s c h hr W hW
      (fun y => f y) B (hf.comp continuous_subtype_val) hB (fun y => hb y)
    refine ⟨fun r => nativeSublevelLift W (w r), ?_, ?_, ?_, ?_⟩
    · intro x hx
      change x ∈ W at hx
      simp only [nativeSublevelLift, dite_eq_left hx, he]
    · intro x hx r
      exact dite_eq_right hx
    · intro r hrc x
      by_cases hx : x ∈ W
      · simp only [nativeSublevelLift, dite_eq_left hx]
        exact hwB r hrc ⟨x, hx⟩
      simp only [nativeSublevelLift, dite_eq_right hx, abs_zero, hB]
    intro V hV _σ
    exact restrict_pair_heat S hV hw
  choose! U hU using hpath
  refine ⟨U, hU, ?_⟩
  intro W Z hW hZ χ A ha hs hχ hp hA t ht
  let V := W ⊓ Z
  let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen II V.isOpen)
  let SW := solutionOnRestrictOpen S V
  let η : C^∞⟮II, V; ℝ⟯ := ⟨fun x => χ x, χ.contMDiff.comp contMDiff_subtype_val⟩
  have hη : HasCompactSupport η := by
    have hcompact := Topology.IsInducing.subtypeVal.isCompact_preimage' hs
      (show tsupport (χ : M → ℝ) ⊆ range (Subtype.val : V → M) by
        rw [Subtype.range_coe]; exact hχ)
    apply hcompact.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal ?_ ((isClosed_tsupport χ).preimage continuous_subtype_val)
    exact fun x hx => subset_tsupport χ hx
  have h₁ := hU W hW
  have h₂ := hU Z hZ
  have hc := native_continuous_heat_pair SW (isSolutionOn_restrictOpen S hS V)
    s c B K A (fun r x => U W r x) (fun r x => U Z r x) η (Ico_subset_Icc_self.trans hr)
    hk ha (h₁.2.2.2 V inf_le_left) (h₂.2.2.2 V inf_le_right)
    (funext fun x => (h₁.1 x x.property.1).trans (h₂.1 x x.property.2).symm)
    hη (fun x => hp x) (fun r hrc x =>
      ⟨h₁.2.2.1 r (Ioo_subset_Ico_self hrc) x, h₂.2.2.1 r (Ioo_subset_Ico_self hrc) x,
        (hK r hrc x).trans_eq (metricScalarAt_restrictOpen (g r) V x).symm⟩)
    (fun r hrc => (local_cost (g r) V χ hs).trans (hA r hrc)) t ht
  refine le_trans (le_of_eq (congrArg (Real.exp (-K * (t - s)) * ·) ?_)) hc
  have h0 (x : M) (hx : x ∉ (V : Set M)) : χ x * (U W t x - U Z t x) ^ 2 = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (mt (@hχ x) hx), zero_mul]
  unfold μ
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0,
    ← map_riemannianVolumeMeasure_restrictOpen (g t) V,
    V.isOpenEmbedding'.measurableEmbedding.integral_map]
  rfl

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_open_heat_family))

end DifferentialGeometry.PDE.RicciFlow
end
