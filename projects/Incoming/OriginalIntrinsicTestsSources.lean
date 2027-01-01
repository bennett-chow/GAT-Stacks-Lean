/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeIntrinsicTests
import OriginalKahlerBumpsSources

/-! # Finite comparison and separation of projected points -/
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

/-- The trace is the actual mixed trace on W and is integrated against
the very same family as the distance tests. The projected limit uses
proper source distances between regular vertices only. -/
def nativeFiniteGeometryContract {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D)
    {X Q : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Q]
    (G : Set X) (j : G → M) (p : X → Q) : Prop :=
  IsSolutionOn S → Dense G → Function.Surjective p → LipschitzWith 1 p →
  (∀ x y : Q, ∃ γ : ℝ → Q, LipschitzWith 1 γ ∧ γ 0 = x ∧ γ (dist x y) = y) →
  ∀ (T R B : ℝ) (W : TopologicalSpace.Opens M)
      (h : SmoothRiemannianMetric 𝓘(ℝ, E) W) (ι : W → X),
    0 < R → R ≤ 1 →
    (∀ z : G, ∃ y : W, y.val = j z ∧ ι y = z) →
    (∀ x y : W, edist (ι x) (ι y) ≤ riemannianEDistOf h x y) →
    CanonicalKahler.Hermitian h → nativeTerminalMetricLimit S T W h →
    (∀ x y : G, Tendsto (fun r => riemannianEDistOf (S.family.metric r) (j x) (j y))
      (𝓝[<] T) (𝓝 (edist (p x) (p y)))) →
    let n : ℝ := Module.finrank ℂ E
    let μ := fun r => riemannianVolumeMeasure 𝓘(ℝ, E) M (S.family.metric r)
    ∀ (k : ∀ r, X → Lp ℝ 2 (μ r)) (τ : ℝ → M → ℝ),
      let ν := fun z r => nativeRowMeasure (μ r) (k r z)
      (∀ q ∈ Ioo 0 R, let s := T - q
        let g := S.family.metric s
        nativeRegularClock S G j s T (k s) ∧
        CanonicalKahlerPotential.IsKahler g ∧
        (∃ b ∈ Ioo s T, nativeOpenLogSlab S W b (b - s)) ∧
        (∀ᵐ y ∂μ s, y ∈ (W : Set M)) ∧ Integrable (τ s) (μ s) ∧
        ∀ x : W, τ s x =
          MixedTrace.complexTrace (g.restrictOpen W)
            (ComplexManifold.canonicalFundamentalForm h) x) →
      (∀ z ∈ G, ∀ q ∈ Ioo 0 R, ∃ E₀, nativeJointTraceBound (T - q) T n B (ν z) E₀ τ) →
      Function.Injective p ∧ ∀ x y, dist (p x) (p y) ≤ dist x y ∧
        dist x y ≤ Real.sqrt n * dist (p x) (p y)

local notation "II" => 𝓘(ℝ, E)

omit [SigmaCompactSpace M] in
private lemma openHermitian (g : SmoothRiemannianMetric II M) (W : TopologicalSpace.Opens M)
    (hg : CanonicalKahler.Hermitian g) : CanonicalKahler.Hermitian (g.restrictOpen W) := by
  intro x v w
  have he (a : TangentSpace II x) :
      ComplexManifold.canonicalRealTangentJ x a =
        ComplexManifold.canonicalRealTangentJ x.val a :=
    (MixedTrace.canonicalJ_apply (E := E) (M := ↥W) x a).trans
      (MixedTrace.canonicalJ_apply (E := E) (M := M) x.val a).symm
  rw [he v, he w]
  exact hg x.val v w

/-- The finite comparison separates the projected points. No inverse
estimate enters either the distance tests or the row hypotheses. -/
theorem native_finite_geometry {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D)
    {X Q : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Q]
    (G : Set X) (j : G → M) (p : X → Q) :
    nativeFiniteGeometryContract S G j p := by
  intro hS hG hp hl hgeo T R B W h ι hR hR' hj hi hh hm hd n μ k τ ν hc hjoint
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace II M
  have he (q : ℝ) (hq : q ∈ Ioo 0 R) : nativeProjectedEdge (μ (T - q)) p q (k (T - q)) := by
    obtain ⟨hs, _, hv, _, hμ, A, L, u, hL, hu, he, _, F, K, ht, hk⟩ := (hc q hq).1
    have ha := native_completed_edge (μ (T - q)) (Subtype.val : G → X) p
      hG.denseRange_val hl.continuous K (T - (T - q)) F (k (T - q)) (sub_pos.mpr hs) hk
    suffices nativeProjectedEdge (μ (T - q)) p (T - (T - q)) (k (T - q)) by
      rwa [sub_sub_cancel] at this
    apply ha
    intro x y
    let d (r : ℝ) := riemannianEDistOf (S.family.metric r) (j x) (j y)
    have ht' : Tendsto (fun r => (d r).toReal) (𝓝[<] T) (𝓝 (dist (p x) (p y))) := by
      rw [dist_edist]
      exact (ENNReal.tendsto_toReal (edist_ne_top _ _)).comp (hd x y)
    refine native_regular_edge S j hS (T - q) T hs hv hμ A L u hL hu he F ht x y _ _ ht' ?_
    filter_upwards [(hd x y).eventually (gt_mem_nhds (edist_lt_top _ _))] with r hr
    exact ⟨ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hr.ne).symm.le⟩
  obtain ⟨C, f, hC, hf⟩ := native_intrinsic_tests W h ι hi
  have hw (q : ℝ) (hq : q ∈ Ioo 0 R) : ∀ᵐ y ∂μ (T - q), y ∈ (W : Set M) :=
    (hc q hq).2.2.2.1
  have hb (x : X) (_ : x ∈ G) (q : ℝ) (hq : q ∈ Ioo 0 R) :
      AEStronglyMeasurable (f x) (μ (T - q)) ∧ ∀ᵐ y ∂μ (T - q), |f x y| ≤ C :=
    ⟨(hf x).2.2.2.2 _ (hw q hq), Eventually.of_forall (hf x).1⟩
  have hk : ∀ᶠ r in 𝓝[<] T, CanonicalKahlerPotential.IsKahler (S.family.metric r) := by
    filter_upwards [Ioo_mem_nhdsLT (show T - R < T by linarith)] with r hr
    have hs : T - r ∈ Ioo 0 R := ⟨sub_pos.mpr hr.2, sub_lt_comm.mp hr.1⟩
    simpa only [sub_sub_cancel] using (hc (T - r) hs).2.1
  have ht := native_kahler_concentration S G j hS T R C W h k f hR hC
    (fun z => by obtain ⟨y, hy, _⟩ := hj z; exact hy ▸ y.property) hk hm
    (fun q hq => (hc q hq).1) (fun x _ z => by
      obtain ⟨y, hy, hι⟩ := hj z
      rw [← hy, (hf x).2.1 y, hι]
      exact ⟨(hf x).2.2.1 y, rfl⟩) hb
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hpos (q : ℝ) (hq : q ∈ Ioo 0 R) : ∀ᵐ y ∂μ (T - q), 0 ≤ τ (T - q) y := by
    obtain ⟨_, hg, _, hW, _, hτ⟩ := hc q hq
    filter_upwards [hW] with y hy
    rw [hτ ⟨y, hy⟩]
    exact (native_hermitian_trace _ h (openHermitian _ W hg.1) hh ⟨y, hy⟩).1
  have ha (z : X) (_ : z ∈ G) (q : ℝ) (hq : q ∈ Ioo 0 R) :
      0 ≤ ∫ y, τ (T - q) y ∂ν z (T - q) := by
    have hac : ν z (T - q) ≪ μ (T - q) := withDensity_absolutelyContinuous _ _
    exact integral_nonneg_of_ae (hac.ae_le (hpos q hq))
  have hu := native_finite_comparison G p μ k hG hp hl hgeo T n B C R τ f hn hC hR hR'
    he hjoint ha hb ht
  suffices hm' : ∀ x y, dist x y ≤ Real.sqrt n * dist (p x) (p y) by
    refine ⟨fun {x y} hxy => dist_le_zero.mp ?_, fun x y => ⟨?_, hm' x y⟩⟩
    · simpa only [hxy, dist_self, mul_zero] using hm' x y
    simpa using hl.dist_le_mul x y
  refine (hu ?_).2
  intro x hx z hz q hq
  obtain ⟨hclock, hg, ⟨b, hbr, hsl⟩, hW, hτ, heq⟩ := hc q hq
  obtain ⟨hs, hs', hv, hl', hμ, A, L, u, hL, hu', hf', h0, F, K, ht', hk'⟩ := hclock
  have hvar := native_pointed_hermitian S j (Subtype.val : G → X) hS hG.denseRange_val
    (T - q) T hs hs' hv hl' hμ A L u hL hu' hf' h0 F K (k (T - q)) ht' hk'
    W b hbr.1 hbr.2 hsl hW (f x) (τ (T - q)) C hC (fun y _ => (hf x).1 y) hτ (hpos q hq)
    h (openHermitian _ W hg.1) hh heq (hf x).2.2.2.1 z
  rw [sub_sub_cancel] at hvar
  exact hvar

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_finite_geometry))

end DifferentialGeometry.PDE.RicciFlow
end
