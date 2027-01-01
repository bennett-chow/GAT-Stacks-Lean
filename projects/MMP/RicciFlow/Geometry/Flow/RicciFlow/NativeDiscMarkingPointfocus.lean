/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointspread

/-! # Uniform concentration of actual compact heat traces -/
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

/-- The same physical measure for every bump. The rate for a fixed bump is
independent of the observation point and of the source time. -/
def nativeDiscPointFocus {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ, F) ∞ Y] {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, F)) (M := Y) D)
    {N : Type*} (q : Y → N) (T : ℝ)
    (ν : ℝ → N → @Measure Y (borel Y)) : Prop :=
  ∀ s ∈ Ioo 0 T, ∀ x, nativeBumpBound S s T x (ν s (q x))

/-- Recover the uniform moving first moment from smooth compact trials.
No regularity of the trace in its source clock is required. -/
def nativeDiscMarkingPointfocusContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y]
    [CompactSpace Y] [T2Space Y] [PreconnectedSpace Y] {N : Type*} [TopologicalSpace N]
    (q : Y → N) {D : RealTimeInterval} (S : SolutionOn (I := 𝓘(ℝ, F)) (M := Y) D)
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) (T : ℝ),
    0 < T → Ioo 0 T ⊆ D.regular → IsSolutionOn S → nativeBumpGeometry S T univ →
    letI : MeasurableSpace Y := borel Y
    letI : BorelSpace Y := ⟨rfl⟩
    let g := S.family.metric
    let d := fun t x y => (riemannianEDistOf (g t) x y).toReal
    let μ := fun t => riemannianVolumeMeasure 𝓘(ℝ, F) Y (g t)
    TendstoUniformly (fun s (p : Y × Y) => d s p.1 p.2)
      (fun p => (riemannianEDistOf h p.1 p.2).toReal) (𝓝[<] T) →
    (∀ s ∈ Ioo 0 T, ∀ b ∈ Ioo s T, nativeForcingSlab S s b T) ∧
    ∀ (P : ℝ → ℝ → (Y →ᵇ ℝ) → Y →ᵇ ℝ) (k : ∀ s, N → Lp ℝ 2 (μ s)),
      nativeDiscHeatEvolution S T P →
      (∀ s ∈ Ioo 0 T, nativeDiscRowTrace (μ s) q id T (P s) (k s)) →
      let ν := fun s y => nativeRowMeasure (μ s) (k s y)
      (∀ s ∈ Ioo 0 T, ∀ y, IsProbabilityMeasure (ν s y)) ∧
      nativeDiscPointFocus S q T ν ∧ nativeDiscPointSpread q d ν T

open private trace_probability from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingRowglue

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y]
  [CompactSpace Y] [T2Space Y] {D : RealTimeInterval}

local notation "II" => 𝓘(ℝ, F)
private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩

private lemma focus_slab (S : SolutionOn (I := II) (M := Y) D)
    (hS : IsSolutionOn S) (T : ℝ) (hr : Ioo 0 T ⊆ D.regular)
    (s : ℝ) (hs : s ∈ Ioo 0 T) (b : ℝ) (hb : b ∈ Ioo s T) :
    nativeForcingSlab S s b T := by
  have hreg : Ico s T ⊆ D.regular :=
    fun _ h => hr ⟨hs.1.trans_le h.1, h.2⟩
  have hc := hS.smoothMetric.metricScalar_continuousOn.mono
    (Set.prod_mono_left (show Icc s b ⊆ D.regular from fun t ht =>
      hreg ⟨ht.1, ht.2.trans_lt hb.2⟩))
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hc
  refine ⟨hreg, ?_⟩
  intro v hv
  constructor
  · let L : C^∞⟮II, Y; ℝ⟯ := ⟨fun _ => 1, contMDiff_const⟩
    refine ⟨L, 0, fun _ => le_rfl, fun z =>
      (isClosed_le L.2.continuous continuous_const).isCompact, ?_⟩
    intro r _ g μ
    refine ⟨fun _ => 0, integrable_zero _ _ _, le_of_eq (integral_zero _ _), ?_⟩
    intro x
    refine ⟨le_rfl, ?_⟩
    rw [neg_zero]
    exact le_of_eq (Δ_g_const g (-1) x).symm
  · refine ⟨|C|, abs_nonneg _, ?_⟩
    intro t ht x
    have h := hC (t, x) ⟨⟨hv.1.trans ht.1.le, ht.2⟩, mem_univ x⟩
    rw [Real.norm_eq_abs] at h
    exact (abs_le.mp (h.trans (le_abs_self _))).1

private lemma focus_bump (S : SolutionOn (I := II) (M := Y) D)
    (hS : IsSolutionOn S) (s T : ℝ) (hs : s < T)
    (hsl : ∀ b ∈ Ioo s T, nativeForcingSlab S s b T)
    (P : ℝ → (Y →ᵇ ℝ) → Y →ᵇ ℝ)
    (hp : ∀ f, nativeContinuousHeat S s T (fun t y => P t f y) ∧ P s f = f)
    (p : Y) (ν : Measure Y) (hn : IsProbabilityMeasure ν)
    (hlim : ∀ f : Y →ᵇ ℝ, Tendsto (fun t => P t f p) (𝓝[<] T) (𝓝 (∫ z, f z ∂ν))) :
    nativeBumpBound S s T p ν := by
  refine ⟨hn, ?_⟩
  intro h hc hh C hC hΔ
  let f := BoundedContinuousFunction.mkOfCompact (⟨h, h.contMDiff.continuous⟩ : C(Y, ℝ))
  obtain ⟨hu, he⟩ := hp f
  obtain ⟨u, hheat, hu'⟩ := ((native_continuous_heat_trace S hS s T hsl).2 _ hu).2.1 h
    (fun x => by rw [he]; rfl)
  obtain ⟨b, hb⟩ := exists_between hs
  have hreg := (hsl b hb).1
  refine native_bump_rate S hS s T hs (hreg ⟨le_rfl, hs⟩)
    (fun _ ht => hreg ⟨ht.1.le, ht.2⟩)
    (fun r hr => (hsl r hr).2 s ⟨le_rfl, hr.1⟩) h u ?_ hh C hC hΔ p _ ?_
  · intro r hr
    have hm : Icc s r ⊆ Ico s T := fun _ ht => ⟨ht.1, ht.2.trans_lt hr.2⟩
    refine ⟨hc, hheat, ?_, fun x => (hu' s ⟨le_rfl, hs⟩ x).trans ?_, ?_⟩
    · exact (hu.1.mono (prod_mono_left hm)).congr fun z hz => hu' z.1 (hm hz.1) z.2
    · rw [he]
      rfl
    · obtain ⟨B, hB⟩ := hu.2.2 r hr
      refine ⟨B, fun t ht x => ?_⟩
      rw [hu' t (hm ⟨ht.1.le, ht.2⟩)]
      exact hB t ht x
  · apply (hlim f).congr'
    filter_upwards [Ioo_mem_nhdsLT hs] with t ht
    exact (hu' t ⟨ht.1.le, ht.2⟩ p).symm

private lemma focus_uniform [PreconnectedSpace Y]
    (S : SolutionOn (I := II) (M := Y) D) (h : SmoothRiemannianMetric II Y)
    (T : ℝ) (hT : 0 < T) (hg : nativeBumpGeometry S T univ)
    {N : Type*} (q : Y → N) (ν : ℝ → N → Measure Y) (hb : nativeDiscPointFocus S q T ν)
    (d : ℝ → Y → Y → ℝ) (hc : ∀ t x, Continuous (fun z => d t z x))
    (hd : TendstoUniformly (fun s (p : Y × Y) => d s p.1 p.2)
      (fun p => (riemannianEDistOf h p.1 p.2).toReal) (𝓝[<] T)) :
    nativeDiscPointSpread q d ν T := by
  let : PseudoMetricSpace Y := h.toPseudoMetricSpace
  intro ε hε
  have h4 : 0 < ε / 4 := by positivity
  let L := Metric.diam (univ : Set Y)
  have hl : 0 ≤ L := Metric.diam_nonneg
  have hu : ∀ᶠ r : ℝ × Y in 𝓝[<] T ×ˢ 𝓝ˢ (univ : Set Y),
      (∫ z, d r.1 z r.2 ∂ν r.1 (q r.2)) ≤ ε := by
    apply isCompact_univ.mem_prod_nhdsSet_of_forall
    intro p _
    obtain ⟨χ, hχ, hs, ht, hh, heq⟩ :=
      DifferentialGeometry.Topology.exists_contMDiff_cutoff_of_isCompact (I := II)
        isCompact_singleton (Metric.isOpen_ball (x := p) (ε := ε / 4))
        (singleton_subset_iff.mpr (Metric.mem_ball_self h4))
    let b : C^∞⟮II, Y; ℝ⟯ := ⟨χ, hχ⟩
    obtain ⟨C, a, hC, ha, hΔ⟩ := hg b hs (subset_univ _)
    have htend : Tendsto (fun t => L * (C * (T - t))) (𝓝[<] T) (𝓝 0) := by
      have h := (tendsto_const_nhds (x := T)).sub
        (show Tendsto id (𝓝[<] T) (𝓝 T) from nhdsWithin_le_nhds)
      simpa using ((h.const_mul C).const_mul L)
    have h₀ : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo 0 T := Ioo_mem_nhdsLT hT
    have h₁ : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo a T := Ioo_mem_nhdsLT ha
    have hclock := ((h₀.and h₁).and (Metric.tendstoUniformly_iff.mp hd _ h4)).and
      (htend.eventually (gt_mem_nhds h4))
    have hball : ∀ᶠ x in 𝓝 p, dist x p < ε / 4 := Metric.ball_mem_nhds p h4
    have hnear := ((eventually_nhdsSet_iff_forall.mp heq) p (mem_singleton p)).and hball
    apply (hclock.prod_mk hnear).mono
    rintro ⟨s, x⟩ ⟨⟨⟨⟨hsT, has⟩, hdist⟩, hsmall⟩, hx, hxp⟩
    obtain ⟨hprob, hrate⟩ := hb s hsT x
    have hr := hrate b hs hh C hC (fun r hr => hΔ r ⟨has.1.trans hr.1, hr.2⟩)
    rw [show b x = 1 from hx] at hr
    let μ := ν s (q x)
    have : IsProbabilityMeasure μ := hprob
    have hχi : Integrable χ μ := hχ.continuous.integrable_of_hasCompactSupport hs
    have hi := (hc s x).integrable_of_hasCompactSupport (μ := μ)
      (HasCompactSupport.of_compactSpace _)
    have hdom (z : Y) : d s z x ≤ 3 * ε / 4 + L - L * χ z := by
      have ht' : dist (dist z x) (d s z x) < ε / 4 := hdist (z, x)
      rw [Real.dist_eq] at ht'
      have hd' := (abs_lt.mp ht').1
      by_cases hz : χ z = 0
      · rw [hz, mul_zero]
        have hbound : dist z x ≤ L :=
          Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)
        linarith
      have hzp : dist z p < ε / 4 := ht (subset_tsupport χ hz)
      have hpx : dist p x < ε / 4 := (dist_comm _ _).trans_lt hxp
      have hle := mul_le_of_le_one_right hl (hh z).2
      linarith only [hd', hzp, hpx, hle, dist_triangle z p x]
    change (∫ z, d s z x ∂μ) ≤ ε
    refine (integral_mono hi ((integrable_const _).sub (hχi.const_mul L)) hdom).trans ?_
    change (∫ z, 3 * ε / 4 + L - L * χ z ∂μ) ≤ ε
    rw [integral_sub (integrable_const _) (hχi.const_mul L), integral_const,
      integral_const_mul, probReal_univ, one_smul]
    change 1 - C * (T - s) ≤ ∫ z, χ z ∂μ at hr
    linarith only [mul_le_mul_of_nonneg_left hr hl, hsmall]
  exact hu.curry.mono fun _ h' x => h'.self_of_nhdsSet x (mem_univ _)

/-- One fixed cutoff around each terminal point controls every nearby pole.
Compactness then gives a common lag, without a cap on the shrinking densities. -/
theorem native_disc_marking_pointfocus : nativeDiscMarkingPointfocusContract := by
  intro E _ _ _ M _ _ _ _ _ _ N _ q D S h T hT hreg hS hg g d μ hd
  have hsl := focus_slab S hS T hreg
  refine ⟨hsl, ?_⟩
  intro P k hP hk ν
  have hp (s) (hs : s ∈ Ioo 0 T) (y) : IsProbabilityMeasure (ν s y) :=
    trace_probability (μ s) (k s y) ((hk s hs).1 y).1 ((hk s hs).1 y).2
  have hb : nativeDiscPointFocus S q T ν := by
    intro s hs x
    exact focus_bump S hS s T hs.2 (hsl s hs) (P s) (hP s hs) x (ν s (q x)) (hp s hs _)
      fun f => ((hk s hs).2 f).2 x
  refine ⟨hp, hb, focus_uniform S h T hT hg q ν hb d ?_ hd⟩
  intro t x
  let : PseudoMetricSpace M := (g t).toPseudoMetricSpace
  exact continuous_id.dist continuous_const

end DifferentialGeometry.PDE.RicciFlow
end
