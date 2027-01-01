/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeVectorGreen
import RicciFlow.Geometry.Flow.RicciFlow.NativeScalarAction

/-! # Moving volume formula for a spatial differential on a moving vector -/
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

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Geometry.Connection

/-- No heat equation or growth assumptions enter this compact time integral. -/
def nativeMovingDifferentialContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S →
  ∀ U : Set ℝ, IsOpen U → U ⊆ D.regular →
    ∀ (u : ℝ → C^∞⟮I, M; ℝ⟯) (Y : ℝ → ∀ x : M, TangentSpace I x),
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (U ×ˢ (univ : Set M)) →
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (⟨p.2, Y p.1 p.2⟩ : TangentBundle I M)) (U ×ˢ univ) →
    ∀ a b : ℝ, 0 < b → (∀ r ∈ Icc 0 b, a + r ∈ U) →
    ∀ χ : C^∞⟮I, M; ℝ⟯, HasCompactSupport χ →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure I M (g t)
    let P : ℝ → M → ℝ := fun t x => mfderiv I 𝓘(ℝ) (u t) x (Y t x)
    let R := fun t x => χ x * (deriv (fun s => P s x) t - metricScalarAt (g t) x * P t x)
    let F := fun t => ∫ x, χ x * P t x ∂μ t
    let A := fun r => ∫ x, R (a + r) x ∂μ (a + r)
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => P p.1 p.2) (U ×ˢ (univ : Set M)) ∧
    (∀ t ∈ U, Integrable (R t) (μ t)) ∧
    Integrable A (timeMeasure b) ∧ (∫ r, A r ∂timeMeasure b) = F (a + b) - F a

open DifferentialGeometry.Analysis
open private energy_ftc from RicciFlow.Geometry.Flow.RicciFlow.NativeScalarAction
open private cutRate from RicciFlow.Geometry.Flow.RicciFlow.NativeSlabComparison
open private slice_cont from RicciFlow.Geometry.Flow.RicciFlow.NativeHessianAction

-- In the variable-section version of contMDiffAt_partial_mvfderiv_apply,
-- the vector in the tangent chart also depends on the first parameter.
omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ E] in
private lemma pair_smooth_at {F : ℝ × M → ℝ} {Y : ℝ → ∀ x : M, TangentSpace I x}
    {p : ℝ × M}
    (hf : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ F p)
    (hy : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (⟨q.2, Y q.1 q.2⟩ : TangentBundle I M)) p) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M =>
      mfderiv I 𝓘(ℝ) (fun x => F (q.1, x)) q.2 (Y q.1 q.2)) p := by
  let e := trivializationAt E (TangentSpace I : M → Type _) p.2
  let v := fun q : ℝ × M => e.continuousLinearMapAt ℝ q.2 (Y q.1 q.2)
  have hn : {q : ℝ × M | q.2 ∈ e.baseSet} ∈ 𝓝 p :=
    (continuous_snd.tendsto p).eventually (e.open_baseSet.mem_nhds (by simp [e]))
  have hv : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) ∞ v p := by
    have hs : (⟨p.2, Y p.1 p.2⟩ : TangentBundle I M) ∈ e.source :=
      e.mem_source.mpr (mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) p.2)
    refine ((e.contMDiffAt_iff (f := fun q : ℝ × M =>
      (⟨q.2, Y q.1 q.2⟩ : TangentBundle I M)) (x₀ := p) hs).mp hy).2.congr_of_eventuallyEq ?_
    filter_upwards [hn] with q hq
    have he : ⇑(e.linearMapAt ℝ q.2) = fun z => (e ⟨q.2, z⟩).2 :=
      e.coe_linearMapAt_of_mem (R := ℝ) hq
    simp [v, Bundle.Trivialization.continuousLinearMapAt_apply, he]
  have hh : ContMDiffAt ((𝓘(ℝ, ℝ).prod I).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : (ℝ × M) × M => F (q.1.1, q.2)) (p, p.2) :=
    hf.comp (p, p.2) (contMDiffAt_fst.fst.prodMk contMDiffAt_snd)
  have hd := ContMDiffAt.mfderiv_apply (I := I) (I' := 𝓘(ℝ, ℝ))
    (f := fun (q : ℝ × M) (x : M) => F (q.1, x)) (g := fun q : ℝ × M => q.2)
    (g₁ := fun q : ℝ × M => q) (g₂ := v) (x₀ := p) (m := ∞)
    hh contMDiffAt_snd contMDiffAt_id hv (by simp)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hn] with q hq
  have hx : q.2 ∈ (chartAt H p.2).source := by
    simpa [e, TangentBundle.trivializationAt_baseSet] using hq
  have ht : F (q.1, q.2) ∈ (chartAt ℝ (F p)).source := by simp
  rw [inTangentCoordinates_eq (I := I) (I' := 𝓘(ℝ, ℝ))
    (f := fun r : ℝ × M => r.2) (g := fun r : ℝ × M => F (r.1, r.2))
    (ϕ := fun r : ℝ × M => mfderiv I 𝓘(ℝ) (fun x => F (r.1, x)) r.2) hx ht]
  have hid : (tangentBundleCore 𝓘(ℝ, ℝ) ℝ).coordChange
      (achart ℝ (F (q.1, q.2))) (achart ℝ (F p)) (F (q.1, q.2)) =
      (1 : ℝ →L[ℝ] ℝ) := by simp
  rw [hid]
  erw [← TangentBundle.symmL_trivializationAt_eq_core (𝕜 := ℝ) (I := I)
    (b₀ := p.2) (b := q.2) hx]
  change _ = mfderiv I 𝓘(ℝ) (fun x => F (q.1, x)) q.2 (e.symmL ℝ q.2 (v q))
  rw [show e.symmL ℝ q.2 (v q) = Y q.1 q.2 from
    e.symmL_continuousLinearMapAt (R := ℝ) hq (Y q.1 q.2)]

private lemma pair_rate_integrable {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {U : Set ℝ} (ho : IsOpen U) (hj : U ⊆ D.regular)
    (P : ℝ → M → ℝ)
    (hp : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => P p.1 p.2) (U ×ˢ (univ : Set M)))
    (χ : C^∞⟮I, M; ℝ⟯) (hs : HasCompactSupport χ) (t : ℝ) (ht : t ∈ U) :
    let g := S.family.metric t
    Integrable (fun x => χ x * (deriv (fun s => P s x) t - metricScalarAt g x * P t x))
      (riemannianVolumeMeasure I M g) := by
  intro g
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  have hd : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => deriv (fun s => P s p.2) p.1) (U ×ˢ (univ : Set M)) := by
    intro p h
    exact (timeDeriv_smoothAt ((hp p h).contMDiffAt
      ((ho.prod isOpen_univ).mem_nhds h)) (by simp)).contMDiffWithinAt
  have hsc : Continuous (metricScalarAt g) :=
    slice_cont hS.smoothMetric.metricScalar_continuousOn (hj ht)
  exact Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
    (χ.contMDiff.continuous.mul ((slice_cont hd.continuousOn ht).sub
      (hsc.mul (slice_cont hp.continuousOn ht)))) hs.mul_right

omit [I.Boundaryless] in
private lemma pair_ftc {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {U : Set ℝ} (ho : IsOpen U) (hj : U ⊆ D.regular)
    (P : ℝ → M → ℝ)
    (hp : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => P p.1 p.2) (U ×ˢ (univ : Set M)))
    (a b : ℝ) (hb : 0 < b) (ha : ∀ r ∈ Icc 0 b, a + r ∈ U)
    (χ : C^∞⟮I, M; ℝ⟯) (hs : HasCompactSupport χ) :
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure I M (g t)
    let R := fun t x => χ x * (deriv (fun s => P s x) t - metricScalarAt (g t) x * P t x)
    let F := fun t => ∫ x, χ x * P t x ∂μ t
    let A := fun r => ∫ x, R (a + r) x ∂μ (a + r)
    Integrable A (timeMeasure b) ∧ (∫ r, A r ∂timeMeasure b) = F (a + b) - F a := by
  classical
  intro g μ R F A
  have ht (t : ℝ) (h : t ∈ U) : ContMDiff I 𝓘(ℝ) ∞ (P t) :=
    contMDiffOn_univ.mp (hp.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun y _ => ⟨h, mem_univ y⟩))
  let V : ℝ → C^∞⟮I, M; ℝ⟯ := fun t => if h : t ∈ U then ⟨P t, ht t h⟩ else 0
  have he (t : ℝ) (h : t ∈ U) : (V t : M → ℝ) = P t := by simp [V, h]
  have hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => V p.1 p.2) (U ×ˢ (univ : Set M)) :=
    hp.congr (fun p h => congrFun (he p.1 h.1) p.2)
  have h := energy_ftc S hS ho hj V hv 0 hb ha χ hs
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, add_zero] at h
  have hA : A =ᵐ[timeMeasure b] fun r =>
      ∫ x, cutRate (g (a + r)) V χ 0 (a + r) x ∂μ (a + r) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := b))]
      with r hr
    apply integral_congr_ae
    filter_upwards with x
    have hd : (fun s => V s x) =ᶠ[𝓝 (a + r)] fun s => P s x := by
      filter_upwards [ho.mem_nhds (ha r hr)] with s h'
      exact congrFun (he s h') x
    dsimp only [cutRate, R]
    rw [hd.deriv_eq, zero_add, he _ (ha r hr)]
  have h₀ : a ∈ U := by simpa using ha 0 ⟨le_rfl, hb.le⟩
  rw [integral_congr_ae hA]
  refine ⟨h.1.congr hA.symm, h.2.trans ?_⟩
  dsimp only [F]
  rw [he _ (ha b ⟨hb.le, le_rfl⟩), he a h₀]

/-- Smooth joint evaluation and integration against the moving volume. -/
theorem native_moving_differential {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeMovingDifferentialContract S := by
  intro hS U ho hj u Y hu hy a b hb ha χ hs g μ P R F A
  have hp : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => P p.1 p.2) (U ×ˢ (univ : Set M)) := by
    intro p h
    have hn := (ho.prod isOpen_univ).mem_nhds h
    exact (pair_smooth_at (Y := Y) (hu.contMDiffAt hn)
      (hy.contMDiffAt hn)).contMDiffWithinAt
  exact ⟨hp, pair_rate_integrable S hS ho hj P hp χ hs,
    pair_ftc S hS ho hj P hp a b hb ha χ hs⟩

end DifferentialGeometry.PDE.RicciFlow
end
