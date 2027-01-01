import Continuation.DiracChartTransport.CurveCoefficient
import Continuation.DiracLinearODE.FundamentalSolution
import Continuation.DiracAlongCurve.AlongCurve

/-! # Smooth parallel fields in an actual bundle chart

The negative original connection coefficient produces a fundamental operator. Its
coordinates are lifted through the original chart, and the original covariant derivative
of the resulting field is proved to vanish.
-/

noncomputable section
open Bundle Set Function
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

omit [IsManifold I ∞ M] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] in
private theorem contMDiffOn_chart_lift
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [MemTrivializationAtlas e] {Ω : Set Q} {γ : Q → M} {z : Q → F}
    (hγ : ContMDiffOn 𝓘(ℝ, Q) I ∞ γ Ω) (hz : ContDiffOn ℝ ∞ z Ω)
    (he : MapsTo γ Ω e.baseSet) :
    ContMDiffOn 𝓘(ℝ, Q) (I.prod 𝓘(ℝ, F)) ∞
      (fun q => (⟨γ q, e.symmL ℝ (γ q) (z q)⟩ : TotalSpace F V)) Ω := by
  apply (e.contMDiffOn_iff (fun q hq => e.mem_source.mpr (he hq))).mpr
  refine ⟨hγ, hz.contMDiffOn.congr ?_⟩
  intro q hq
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ (he hq),
    e.continuousLinearMapAt_symmL (he hq)]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space M]

/-- A smooth curve family contained in a genuine bundle chart has one smooth fundamental
operator with smooth inverse. Its original chart lifts are jointly smooth parallel fields
for the given connection, with the identity initial operator. -/
theorem exists_contDiffOn_chart_parallel_fundamental
    (cov : CovariantDerivative I F V) (hcov : cov.ContMDiffCovariantDerivative ∞)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [MemTrivializationAtlas e] {U : Set P} (hU : IsOpen U) {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo a b) {γ : P → ℝ → M}
    (hγ : ContMDiffOn 𝓘(ℝ, P × ℝ) I ∞ (uncurry γ) (U ×ˢ Ioo a b))
    (he : MapsTo (uncurry γ) (U ×ˢ Ioo a b) e.baseSet) :
    ∃ Φ : P → ℝ → F →L[ℝ] F,
      ContDiffOn ℝ ∞ (uncurry Φ) (U ×ˢ Ioo a b) ∧
      (∀ p ∈ U, Φ p t₀ = ContinuousLinearMap.id ℝ F) ∧
      (∀ p ∈ U, ∀ t ∈ Ioo a b, (Φ p t).IsInvertible) ∧
      ContDiffOn ℝ ∞ (fun q : P × ℝ => (Φ q.1 q.2).inverse) (U ×ˢ Ioo a b) ∧
      ContMDiffOn 𝓘(ℝ, (P × ℝ) × F) (I.prod 𝓘(ℝ, F)) ∞
        (fun q => (⟨γ q.1.1 q.1.2,
          e.symmL ℝ (γ q.1.1 q.1.2) (Φ q.1.1 q.1.2 q.2)⟩ : TotalSpace F V))
        ((U ×ˢ Ioo a b) ×ˢ univ) ∧
      ∀ p ∈ U, ∀ v : F, ∀ t ∈ Ioo a b,
        cov.derivAlongWithin (γ p)
          (fun r => e.symmL ℝ (γ p r) (Φ p r v)) (Ioo a b) t = 0 := by
  let C : P → ℝ → F →L[ℝ] F := fun p t => cov.connectionForm e (γ p t)
    (mfderiv 𝓘(ℝ, ℝ) I (γ p) t ((NormedSpace.fromTangentSpace t).symm 1))
  have hC : ContDiffOn ℝ ∞ (uncurry C) (U ×ˢ Ioo a b) :=
    cov.contDiffOn_connectionForm_along hcov e hU isOpen_Ioo hγ he
  obtain ⟨Φ, hΦ, hΦ₀, hΦode, hinv, hinvs⟩ :=
    ODE.exists_contDiffOn_linearODE_fundamental (A := fun p t => -C p t) hU ht₀ hC.neg
  have hbase : ContMDiffOn 𝓘(ℝ, (P × ℝ) × F) I ∞
      (fun q => γ q.1.1 q.1.2) ((U ×ˢ Ioo a b) ×ˢ univ) :=
    hγ.comp contDiff_fst.contMDiff.contMDiffOn (fun _ hq => hq.1)
  have hΦpull : ContDiffOn ℝ ∞
      (fun q : (P × ℝ) × F => Φ q.1.1 q.1.2) ((U ×ˢ Ioo a b) ×ˢ univ) :=
    hΦ.comp contDiff_fst.contDiffOn (fun _ hq => hq.1)
  have hmodel : ContDiffOn ℝ ∞ (fun q : (P × ℝ) × F => Φ q.1.1 q.1.2 q.2)
      ((U ×ˢ Ioo a b) ×ˢ univ) :=
    hΦpull.clm_apply contDiff_snd.contDiffOn
  have hlift := contMDiffOn_chart_lift e hbase hmodel (fun _ hq => he hq.1)
  refine ⟨Φ, hΦ, hΦ₀, hinv, hinvs, hlift, ?_⟩
  intro p hp v t ht
  let Z : ∀ r : ℝ, V (γ p r) := fun r => e.symmL ℝ (γ p r) (Φ p r v)
  have hpath : ContDiff ℝ ∞ (fun r : ℝ => ((p, r), v)) :=
    (contDiff_const.prodMk contDiff_id).prodMk contDiff_const
  have hZ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun r => (⟨γ p r, Z r⟩ : TotalSpace F V)) (Ioo a b) t :=
    ((hlift.comp hpath.contMDiff.contMDiffOn
      (fun r hr => ⟨⟨hp, hr⟩, mem_univ v⟩)) t ht).mdifferentiableWithinAt (by simp)
  have hcoord (r : ℝ) (hr : r ∈ Ioo a b) :
      e.continuousLinearMapAt ℝ (γ p r) (Z r) = Φ p r v :=
    e.continuousLinearMapAt_symmL
      (he (show (p, r) ∈ U ×ˢ Ioo a b from ⟨hp, hr⟩)) (Φ p r v)
  have hval : HasDerivAt (fun r => Φ p r v) (-(C p t (Φ p t v))) t := by
    simpa only [ContinuousLinearMap.comp_apply, neg_apply,
      map_zero, add_zero] using (hΦode p hp t ht).clm_apply (hasDerivAt_const t v)
  have hd : HasDerivWithinAt
      (fun r => e.continuousLinearMapAt ℝ (γ p r) (Z r)) (-(C p t (Φ p t v)))
      (Ioo a b) t := hval.hasDerivWithinAt.congr hcoord (hcoord t ht)
  change cov.derivAlongWithin (γ p) Z (Ioo a b) t = 0
  have het : γ p t ∈ e.baseSet := he (show (p, t) ∈ U ×ˢ Ioo a b from ⟨hp, ht⟩)
  rw [cov.derivAlongWithin_eq e het hZ,
    hd.derivWithin (isOpen_Ioo.uniqueDiffWithinAt ht), hcoord t ht,
    mfderivWithin_of_isOpen isOpen_Ioo ht]
  change e.symmL ℝ (γ p t) (-(C p t (Φ p t v)) + C p t (Φ p t v)) = 0
  simp only [neg_add_cancel, map_zero]

end CovariantDerivative
